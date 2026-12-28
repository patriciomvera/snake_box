import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1816fb2a8)) (leaf 0x1762bc5582b)) (.fork (leaf 0xde17c2784b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d439865) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2bc5588f)) (.fork (leaf 0xe214426811) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16e2cc53837)) (.fork (leaf 0x1021842f859) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b3)) (leaf 0x1da2b44682d)) (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1622bc568a9)) (.fork (leaf 0xaa14c22815) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822e45b839)) (.fork (leaf 0x1c619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 33, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x17a2c4568a5)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762d459833)) (.fork (leaf 0xf21642a819) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ca38c52865)) (.fork (leaf 0x15626c45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de2fc5782f)) (.fork (leaf 0xba1642a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21a433829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc5388f)) (.fork (leaf 0xe214427811) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee19c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ba1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1642a845) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca354668c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5602c)) (.fork (leaf 0x17e2844f897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xbe13c2380f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15e29c4782f)) (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422744a88d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12e25449883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233448851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2bb)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xe214427849) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x10e1d9)) (.fork (leaf 0xf21dc39837) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x16a2cc52835)) (.fork (leaf 0xba1542681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744680d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc35867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1622bc56831)) (.fork (leaf 0xba1642a845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x2022043c871) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f22e45b839)) (.fork (leaf 0xe619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39853) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1578fe)) (leaf 0x17a2b45282d)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d893) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1762dc59893)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1642a853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c631461883)) (.fork (leaf 0xf21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61dc39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de2fc588af)) (.fork (leaf 0xe214426849) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfe17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x15a29451825) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622b454831)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846e8d1)) (.fork (leaf 0x18624c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61ac3184b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x6b056)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15587a)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xde13c2580f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1a214426811) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842e851) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437851) (leaf 0x130830))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b452825) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1a21442784d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1d42a853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f879) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238460881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x17a2c45682d)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642a819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea1642a853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622bc5382f)) (.fork (leaf 0x1a214427811) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x107131) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x10315d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822c4568a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5d03a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xea1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xde17c2780f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca19422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762d459893)) (.fork (leaf 0xf21642a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e63ac71863)) (.fork (leaf 0x19623445883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19e3346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de2fc5788f)) (.fork (leaf 0x103153) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625c49883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10e1d1)) (.fork (leaf 0xee1d439853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2bf)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xc214427811) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce18c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61b43582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x87)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61cc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18c7112ae)) (leaf 0x17a2b44682d)) (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762dc59833)) (.fork (leaf 0x109159) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39462865)) (.fork (leaf 0x13a2344580d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1da1c43684d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1722dc5a839)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3746a895)) (.fork (leaf 0xee1cc31853) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de2c45788f)) (.fork (leaf 0xc214426811) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434859) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744d81d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc59897)) (.fork (leaf 0x10aa13) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822c456831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10d1c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x181efc2a8)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x19e17c2784b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d439855) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219422825) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d639471863)) (.fork (leaf 0x15226444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c43786d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b5)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xa213c26811) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa15429845) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c460881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1962ac45883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb215429845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x104a07) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2644a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61d439853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1a21c42884f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x5b036)) (.fork (leaf 0x1be2844f88f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219431825) (leaf 0x124818))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x19e17c27847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c855) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de2bc5382f)) (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10218428821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104139) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2bd)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a214427849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21dc33837) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x15e2444788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629451883) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1622bc54831)) (.fork (leaf 0xba1642a815) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c861) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822e45a839)) (.fork (leaf 0xe619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18bf102ae)) (leaf 0x15a2944682d)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x108159) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba15429815) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d877) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19631c61883)) (.fork (leaf 0x1d21e434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2c45782f)) (.fork (leaf 0x1a214426849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be17c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d638c6586b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6384f)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x13e26c4781f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2bc5382f)) (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c434851) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2b9)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc214427849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa15429815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043e879) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x1da2c45688d)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1762dc598a3)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215429815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x19631461883)) (.fork (leaf 0xf21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2c45788f)) (.fork (leaf 0xc214426849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea2d452835)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa15422815) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x14624c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x17a2b45582d)) (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4782f)) (.fork (leaf 0x108153) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16626c49883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1d439833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x63e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1a21842884f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e22c457891)) (.fork (leaf 0xb215422815) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x20220430841) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(finish h)⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18ff1862e)) (leaf 0x1da2f45682d)) (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee1bc34867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e62dc598a3)) (.fork (leaf 0x10c159) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2744681d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc6b877)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1021842f85d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 107, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa4565415d82ba068a197cb3916822e1a195cb7b047a0caa180c91506010b7616e8b768657183c2fd431d91421c6c368431594c628ea189c93f12010c3620c8bef08290c2e44d8b7a860b074432140a981522dcc37d8b78860717dc5bd4301949e1c843b242ff87620eb40ce42fd8a22146405a85450341065e5008197140d0bee5b98b43118d0bce0c6853285db2dec44982e7964e2c32172cb7303020a7a171c6310be50b8652e8a65170d0b7e3198b4916e50b5650882d485bb06644f482d5942a068a169cb730c62029c14a42d1826604d40d042cf96e60a7c5e4829a859b029c5b98b4316f106665bb89e5033227a2165c449088e0672164c4bb146d0ade20e842303410ad680f902e8447088c73c42b1844639da156c2231ce90a4e1118e72851f088c73841d983b2363a146c1d91b190a2e0ec8d8a851307646c4428583b2361a0f0c1e11b010a0e0f08d7e850307846be427f83c235ea13ec1e11af1079e0f38d6284df079c6b0426d83ce357a135c1e71ab9099e0f38d5a84cb002c6a94263841233f2130c20919f5097e1048cf884bb082467b425383ca336a0f6c1ed1995091e0f68cc883df07bc65e421583de32ea0efccad042a077c64f4235842a326a119ca33189e28da118ca63146108be0d386dd0da108a60948b6e844739b40008e6e84432dbc0298419009a04a2016cb6f024a00b4095421b811a020a105ca891516067a023c3e1008e0fa20f8ccd319aa026e372809b16ed07a637c8b7883cf355c0dd8d5883c335d46bb818f8f9e063c5b941db9aca2f046b341d99b06072c6c241d59a8635045dc8d16820f34ac0838d2c8017002c69e8d2b1a5a075c00581f9041234f40ea8ced19fa343c005820903ca34f40ea8d3f1a46349468b8d0b19f6086c67541d79a022edc68141d59a5a34ac6718bad19c9002e11081d9041233fc0fc8cf103e233840f68cd103d2075c0ed81e103ce0754005902d20563182005c00b18dd07560ea8c7c83cf079c64341e183c232520edc1db1949075e0eb8cb483d307a466141d9841207e40f281ed03de344c68a8d011a0633f46768cef19c6339466e8ccb197a082c0ef81d9193a327c64c8c8d0246322a105ccad194e32a4087820a844308240fc81e51a4e34a468b82191a1e33f4677821b99b6334c5d38cd48433345c6808bb31a05085610a8c89034a322a10ac1d91919082e3bb8b6e841333cc0e38cf483f307940f88cde83cb07e410481e503be07646578cb11952327464f8c99191a0484645420983de32fa0fcc1ed199907c60f881ef03d233020f8c1ed199d07be65b8003197107b666281a7198d07a60eb81e51965075e0ed81d71945076e0f081db192507860f381e11909079e0f381e9205640a462f41e9801631b20f3c1d518f507960eb81df1941075e0ed81d71921076e0f081db190507860f081e52052409c62e41e5801631aa0f0c1d518f1077e0eb81d9191d075e0ed81d71901076e0ed81df204e409462d41df801631a20edc1d518ed07660eb8c7f03b2076c811902118ad076e0058c6483b3075463941d783ae0764812902318b107660058c6683af31d40eacb6b18e1002e5b38c6280130024606800a83a70024605800a83a30024604800a839f0024603800a839b00245fd800a800f00245f3800a800b00145cb8006839700145ca8006838f00145c98006800700145c88006800300045c78002837700045c68002834f00045c58002834b00045c4800283472db45b48b8283432dac5b38b80833f2da45b68b7e833b2d9c5b58b7c83372d3c0054199930a001a0cbc981000d06564ae80028327255c001419192a6002a0bdc7d3000d05863d5800282bf1ea4001415d8e12001a0adc703000d056637f800682af1bf400341558d8a001a0a9c6c3000d05463608006829f1af4003414d8d76001a09fc693000504ee347800282631a3400141238d16000a090c6890005047e00386850009047600386830009046e003868100090466003867f0009045e003867d00090456001867b0001044e00186790001043600186770001042e0018675000103f60018673000103e60018671000103de32a800881eb190400440f38c7e0022078c4c3001103be1d4800481db0e9c00240eb874a0012074c3a3000903961d0800481c30e7c00240df873a001206ec39b0009036e1cc800481ab0e5c00240c586ea0002061c373000103061b78000817f0dac00040bd86ca002205dc1a7000902e60d28004816f068c00240b583420012059c19f000902c60ce8004815f066c00240ad83320012055c1970009028e0ca8004813f0584000409d82be0002044c15900010206062800480ff030c002407d8182001203dc0bf000901e605e800480ef02ec002407381720012038c0b7000901be05a800480db02cc002406b80fe0002034c07d0001019e03d800080cb01e4000406380ee0002030c073000901360388004809701bc002404780da001201bc06b000900ce03480048063019c002402f80ca0012016c063000900ae0188000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11121e9cb7303020f4a1bbc00106fa134c1bb4429837606fc0c48162801300245ae43c38e320f0a1aac1a706a90c760d3831c86b30d645b741cf8b5a073c2a584290b9115b639a888d045d159e5198c29147506a60e585470306083c0b981a8840307fc5de8200838f2dec2fe8bdf0bed04a6094812c832f065c5bc40c7838e031a2b2c5fb16f5158e2f98b7a8abf233c5b9455d919a2dca2adc8c916e511ee23d8b768ab300044af41d183a22d4a0e9c1d30cb1155e4f58b768aab279c5bb455380020dda2a8c9e916ed13360dd816288f311e45bb447d88fa2dda23fc47f16ed120e2418b76839b0734266454f834e020a2a6c1a500690eae00283aa8a93072c0d44535839e172203ac00300e914b60dd87ae85330a645b9429b85362dca14bc29716e50da60038368853b0a745b9452b83a62d62294ca0716f1141e5008b788a0700245ae44fd96162dea27dcb1316f513e65878b7a89ef2c345bd4127824e2dba092c12516dd13d62fa8b7a89831e1c5b7426d834e1b4212fc78b16dd07be3c08b6e83af002433140cf84da033c6a581d51a82350c6a687971a5a34c468d81ef1a021c8c68140cf8982097c6968d2b03ae097c69584c1019e07bc68e8d0504ba113c0f88247042a11a411a8c97173632620ebcd171a36075c0f740cf9a02033c68144f3846e13c61a0830689df23fc61b890289c324541df44db94921c8411944cb876e0ee40ce44c99462312c51b44c79b8a21a46e344c589b60672095c12b16dd11a62348caa84bf097c69a434986923fca261c3491fe1130612f8d3683e307c466b444f889e339a25fc04300c20f8a25ecfcd0b7a3f3a25ac277178609ea259c5b90b5a2e12258c175017609e2212cedd084a3b7a256ce1511ba385a251cf2f142e3cc2250ce1511c2385a24fc77f024d127652783b3146626540cf449b9466064c1eb449987c203841f14497934e28ca248c871045a068c00281a0891f394c4a18e50891b388c7128e151c2e38245f18e008913231c5b94487927e23f2242c72f11f912061f48b9907c911d61c38b7688e72dcc14e82950a7601c41f54471831611b649c8b7285c70e1c310851084cb284c5078b8684c30b8c5bd425b8706151428a4259870e183428842538b6e06c42c2421984b609640ce42098dee1e020fcc48f142e2dda0f3c6b70d72105a0f2c8071012067a0f0c4d70b1a14420edc1a50d29076640187fb033d041e56a8a830861002e0ed846d03b207840f68d7303ce0984129800b03ca07e41048d531a8235546808219020e340c6a1873919a9041e66d8cef020e340c6808d431a82338c67281030ede2dba083ccfd19d633ec6888d23020e34e2129c2531a1609940ea8d1e84c309940ea82611a4634ec0058d5488db11546ce41db9b6236bc23681db1b4111b60f68d6f05060a34137c4551b3507b6137846d04be34ec0f682611a4911b66a8825f1a6a34ac6968d4f1a862eec6a0425f83da348468f821903df077c68341ed83be094c68641df84be11b423881ed03de11a40ef447183e23362236c44f19d111a62348b6f19521ae46534469994e017c65444679cbe001c73044659d32001474d44639d4e269c75443a39ec20e8c7af445f9f86168c7e2434986923fbc3088fec86930d245bd4459a01e074c8084263a02e002480c426184a63444131844f03f233b2129c26108b207c41294459889e33aa22acd911016364a229ce8d072a3a2a228c2a704ee02545248b76852b0a545b942c79c2a0b1c70b444f99c602a4672444d9a82350c3d187a10345112e5638c511585111638886990d29110e36d86d0887f27ac5bb443b96e606141e9443596162dea14fc29f16e510ce036807104e910c65618c39159110be2fc8b7a885b2dbc397893f0f0110ae15b81a1084f014c186440d94fe2a040cf415996de1e140ac840b8f22068a204c23904760672203cba904f10ff6152817104f50fee16881a1008204021f9c18b05290fc611d808287df163c26c851087db134c28983eb8a8a151c0d040d181a2034c0ce43dd882e106c5cf836116dd03ce00280f501e60eaa1edcb7713d2311c4f5415996de1e140ac878087b30adc1f143d793ca2dda1e9c2a505390f4614a829b015a0f3e15381a0879b09d45d182788797151c0b98516878b2dcc2f885e105290f0e36d8764878302ac0d043bf8fda228c47f436586ca24521dec899112e0eee4c7819e8767263c51943a98e2a28f21d3c71b14650d267f68fef06922ca45bb43a591c6237c5c343a394d22de21d0c99115122b0a1cfc62108f50e765028b788737372c6f043999c2a0aac70b412d825a2dba1cbc9ed16ed04be5b78347025d0e4e7eb81cf1fb10e364c48a3886f30d3c0974375825e2dba0f4c947129608a2094cb6f175604a2054c0a903d22dba1b9ceff1e290dc67b581cd1ed90d8e7fc836286df2dbc1a3812886db2fe42fd436b91a22dca1b3c5b708290d9632887130fca0c4a1a2c34520050d8e1a2900086c329d45bc435f89a20caa1aec35d0f0d0d6639f874b06b20d7660a878886b71fcc56343598e7e1d2c3c343578b62105a1aac70f0da10cae5bd863106550d4e3908a3686a32bbc562434d9f4615247d243499fda188c7f743459ffa07447ff4343914a228c0cf43399142227c0cf433584162b0a199c7e9122a24fc38989008663)) (q (ReplayFast.packedGroup 6 0x21ac42e46f9836e00e2378c19f03b21bbe39686b303b51bb602c8038824729f458a403980721532090c123024207ba375c4c1029e07ba374cb7b168613e2373c7930f2a2e1a372c6e307ad0e5e60c83968d972b5436543558de20d52198cadd06610dfe1bf86e08d7f067c0ec87c70d7d1b861c88552895712ac52c8b768daf02e40d046d58c6217fa30dc0970d89085670a88e51c2d077e2cf861b03a507560ef81d504291b4e77386d19d7a3b4210bcdc5042e371a35fc20b0d7d1b3e29b8bef0a751b3647381a28d97168c2ae46c99b8a21c46e346c79bd637ca362c17704e5056e70a88e71c2d055e0ad81570aa115760bb8516869715740bd8488866f0cdc1a5869e849f0934127819c8d870904121819c8d8337144358dc68d433e4c1a686031f363eb4350469f8a861a7a35dc8d50d751af6296819e8a6b1af45b7421f843e14d235fc19f0f6614b235ec34702491aee46d8b868d6f3c9c79d46b593ea1542042c0850a9d1ac679d8f4a8d5f39ec1c48e7c8d4f0b5429446a395a22b6c5c341f983f20682350c46507460d14247826f06c60a3234fc54117091a6e3f187e7033d065e6f98e0882bb2de45b786f70a52065c0ae84c08d2f2dbc5388b6f0dee1adc0f746958db209b2349c69703b51a4630984f48d1f163c129468d8de609b2345c9150d091a2614c8bc505351a1e48886858fca2422341c801037223f2340c8fd1866240a33fc69b03b519f6193830f120519ee3fe87f9033d19e60da819c8cef1354269819c89db2a342768b7a8ceb05ac0c484cc8ce705ac0d584cc8ce31ffc337caef158119b61f18beb07cd19ae48887f31211188e311860d09f119a64a1833f1205136610980430401131626c84c48ccf05dc2d0838705c62ff4287466584ae09540ce4663807a195a330c1870999197e27584e9033919762d0817703f707ec5e581fc8cb7083c10981a08cb3025c23d4657870e16841f046558c1a17fa329cb7b164629f427b4643807607242a646418e4e09b231fca85150e067a31ec9a5146118ee0b582728c73292c2558b768c671f9448889048c3f1ff439b88fc8c3b062c29945af9e123c922cccf091e3d164e7718ef6848f091c76644679d723b32231c46708c5162e70d8e308b13386c71b45879bde3812248cdef1c15115622a8de084cf099c6de44539b4a36f2147c2671b6d09fe6d28db6848f114c123827f051e3a0a229c4531d75091e24882470b323922248c4690b2638ca234c45f0b16387222fc4590b12381a22cc4590b0e37c222cc45508d2378a22ac28508aa3732142c267050a36e210dc1a700260b2c10d426784fa099c6d34035801e00340d2805905fe00d21c9c86b044a12420efc1df0b5d08560ef8d31042a117c6a4427d83be09f422c8d3286930e4c1a4459d87261672232c4650b3918667d08fb28c2b3e7c7d946119f423ec2301cf9f1f6117f67c08f908bf73e047c745f99e9e0ab22fbcf2d1e8117d67958f408be73cb479f45ef9e563cfa2f6ceff1e2d177e76c8eee8bbb3b6c77745c99db63bc22e3c28b1d89088e71e82228b8b38fc11145c39c26389a2e0ce111c4d16fe7098e288017002c6ec45b58016375a2d7cd3104f9077e2d781df1a1116be6828d1c84c7401c131428da00a098a141d007201509be802900a819f033c6e04235819e36fa005c0cf0016370a0f6c2351b51033e2d7826f051a0a0c06781ed1ae116be11a8dac8b5308d46d54263a012098a1a2cffb06890d267f583488b3b3fa41a444c39fce130a247cfe509850e4e7e0839288cb3efc1c9444f9f7a113a1d1cfbb089d0ac67db82b0855b3d7415642939eb60a4a1b8cf5906e20e8c7b2437186e23dc2145ce8905150a26743828885033a1414044639d0209fa229c28f08c6119473f84531d1d11962328e9c88c7118c75542239c9e088a135ce4d04d50976725825c88cf391c123428f8b320a3c2338e45091e3952233c4671cc5166671785939c32162e70185899bda161e6ef84699b9211566da828584ce368a13ecd470429099e22f8455050a09f46b48d4504cd115622a8d9488bf34bc22ccd051a3107c664c81f0856b325c0f84263856a098c22c901484c7098c80e42b5856a117c22c901288bf098c80d439387263f5422f8fca87270e4c7ef444f889e3f4c22f8fc8889f0e4c7ee42b185623f4422f8fc685630e4c7ed42ad855a0e8c7b442ad86e23dd2149c29307463d9a149c3711ee50a2e145829308a63a5a149c4651d490a2e2318eb285130a2414584531d290a2e2328ea28513118c758428185020a242298e9285131194750428188c63aba13fc27f0502114c748428188ca3a7a13fc4631d59088e111827f091e397213fc4671cd509ae158826b091e396a135c4671cd10976156825d091e396212ec4671ccd091e1498247091e395a123c4671cc908d611a828b019e35b4140423588aa366210ac215051209fc1358d6a842b11546cb41f184ba113c0f88247042a08d423444bb9eaa3d4c25d8f5309563d5225dca4b16ed0d861b084bb16dd160e3078625161d0f461e88b7287e3069c05383f082c706ec0e0818702c515f6187817704f115e60d386d70da115c649f848488eb2c945958b2708ea14622a5c5bd158d110e0dd84d502da058a041c1a70192029c0414407834e110a1fec2a502e2101c1fe4445834a) (ReplayFast.packedGroup 6 0xd745b747b586c213223d9c0d90a9903460ce80d10a991ec63f3869903b5085610a815b03451ebe5248a328f5b1f9c22247a987ca2fa41f1422b844e08ac5c247958192032c0ce44bf894a2e1224cc499097e068230fc639146d03fe3be8f8a81f703fc07d82728a772fa423f41e183161b3a0cac6df034504fe2d9853a808f19442ea85e50bd6011c0b58b09160a2bfc0dd861f0e4207841c4838716ee1b94524847714660f5c13981950db60c9c0cf813f11fd187e0da8a850c3d1a8639b8735033d187e0dd84cd0eee063c30f847116e6067c24486f516f115a60928baf024d059e0548506808f1c84023416596862c52023c6a1008e19442ea85e50bd617a43d486510baa17942f5816f02ca15a40da4165836a1e540da8b0102ca1eb4591816716ed1eb62c7851701d2068401b832709dd1e563d6889b0f291eb60da8b1508d62de23d4c1b50f5205aa3d5c6db12d6067a3d4c7a908d62de23d4c1bb0f522c542778327122609cc04d87ab031613323d5cb730f56067c0f08b23090618e44d18a328f5709b437a8b788f53226c3cac77716e5059e0da8595070206840b384ee8d4319442f285eb0f2a2c040b581b50eee1a845b947958bd617943d485e50bd605bc3ca47a9836a05ac3d4461f88e2187a3d4cb1508d62de23d3c05d06cd1e9631c8a328e670d84533873316dd1e5644d8b730b021dda023c04716ee1e543d28343134a1cf23d2c721008e2ddc32885d50bca17ac0b784db149228cc51b8497036a16c43d2891509dd1e960b28595056e0f7455f80dd11fe068448e80368f3f014c0944579856e0f920abcb7702ae15e23cec9130dc61d923cdca3704660f723ccc88f164e2c522b4c4cd0eee11c42b4479593461c840238b77149228ca1ecc3af07b103c60788b84808f16c4023409d964a2c52023c58d008e19442ea85e50bb617ac2f483af01390a665b9829d17560a623c9c05d16dd1a760b5817f864a09ca04ec09d1326187204ec795036a2de40bf879316f21e540bf81b503761a744d28abf033e0d0c39a809d11fd1a763ca81b517d22de40bf879916f2229444783430e420cc40f2823106c2299c0b58b6f099a09d434e80ad056d1e6604e84bc8f271e644d28abf0e420d0c04e88fe8c3b1c84299ca4f146502760b58327099a0274139417f836a2a244d1879907120e042ac89790c3a14cc5b9817f0112226c0d081670f251e663908a330c72292423d47958e421e5230ec9790c391e5648a81b502d61e542664331946218f419847958fe611c44804745934a0cc64d1834285f7264c198409d813a022401b820301560bea340c943069e15a63a2868085f702240d08b7901ca03bc2898089031e2c94447846b162a11c40c582fb16e61bd430f863e808f15a402346a58e5e2dba023c0470e42293c4c98a3286031a9418046a19272187a235cb4308d5059e19381668c6724e4319446b8eee2dca0b3c16b006d011e32885d50bca176c2f583af08d611bc1f4804701d606843908165111e226c5b98167054a05f413c84cd10021a84193890082cb06d40b284cd015a13bc489891d04f101be114806f02491e4e00780130f26197c266479388e21ffc48247298e521a323c7c63709f108b66e28dc7044a08b40d0440b8f1e102a058c1fd016207fa3c8ca4f146904e61c083e8826f04dc09c8b848f17059c0bf84cc8f1324fc34347059f26180c23283451f363eb41d1848f06c61c123c3c3830a1d1e1603e807704e11e0e0bb8781807a06dc0fe47078c1e1b52350c94312720a722fcc61308f516a631c836114750c4e3978312872f2ddc1cb8554897b1c8427744bb897a1a82234c4bb0bf10ac625e82b086e312ec1b842b5856a16a2231c6af08c50a06357828083e30ad40f884691c6d0a2635782888b8f1abc2e34235856a08d20f6c2b503d9099e0f882b504cd033e15a80ce848f07c415a86af048d117e15a81f108bd0a3e0f882b5051d115615a81f108a90a1615a81f1050909f615a81f104f9075615a81f103a9116615a81f108b2382a232c4bd08c90d2625e83488b3b12f42ce444f897a113a1d1c4bd074517f638385fc8bf71c1c2fd429389760a4a156c4bb1ea20ab23bfc7071ef91df63838f7e8ef71c6438e819e8ef31c6438e820a8eef062c266477592261d5a0e1c1a107d60e14289403783fa00dc10141bf837e070c0ce477183420fac1c185128edf063414e47118e22200c0ed47678732388a3b1cacd15a62e1a0accb6f02361ab40ac475980b206720e6c73b039a2e123abc93f0ffe24223aac555188a154232ec045064a1972372ca490dc91d4e01d866c8e9f250c49c8b73047a0b3a3a5ce15058a385a3a4c42300820f9a3a3cb7b11362d0c27e474591362dca3a1cd430f2e350239fcaa5154e0b8239eca490e3e28ca34ec3e3082a1a7402f81da8e77107c2108b848e73298c51e4733854e0a942158731856e0e3c20d4477871211dc04d83d68133025c04c83d68e572914519472781220a9c13d471782ee1c5a30dc6210c351c5e02285a1040d1c3e2128eea8e1b1094773470b868a123c1b187048e13183c12283cc8b6b2b54564400b856a16d40058db3042d002e11a800a8e0f3ddc2768f78856b35940bc8d6683e30ad402481f08e0b40341314703819a06dc376470183721bfe2d885848dfb131c6d046fb8f96))) (q (q (ReplayFast.packedGroup 6 0x4ec20e82b70846029441183d112861c843f388e70f5d04ee5b982f30ffe2ddc43785bd1126006401080a5054e0f4441182991286063c3f3872110aa0d0c09d87ae912721bc3ff8b771492238444985a30e420d4c3d782c914ba26942158343003a0bf45918acd15a6048c1978933121e2422449c5b10b7a2ddc5248893158a29f454589a511ea067c2a2871b11c523d628c85a091e32dbc5bc8a67110d237e4d288de91db264c522856691d71a8c44948e7934a0d0a471c2c9085523865b982a5030a0a62449c5b10a9521be20d8b9f082d1cae5678ae915950fb64498895033d075e2238b7716f2075c5a183ed134a22cc58a831d04150fb62238b7707da1eba25fc5bb00ba10421f6c71f00022de45a181d7088e2ddc19c8b15063a082a1eec71f0415075e0eb8720866f12bc25f41d7888e2ddc5bc831d088e2ddc5bc872b16de1c742eb8b2315fe2c9c00085e90be22c0447085e1017e030406180c5149228cc51b82c9134a067c19b81790a22144c2d1859f11ba0fb41ee841103ae00c420e87d309620682395cb7914ce1bdc51b89d110dd0cde3e6852c8613264c39541d786122924164879b083e1a7c19b81d691c32de418e81d891bf1cb445c48dd8b7a158456343ed86c202fc06080c307ba104401887cd127214b44828179064e1f4c1f6471d933a08c2179c5bb05e5170e5bd8a7d0b851abe72183271c81033e35780cf0d7a36ea067c0cf1ba51af66e28dc717aa36ca33fc71d0cfd18fe31f86bc89cf08e4273877691b71ffc3f348d9812e0c941398bd704e1200649c880111f9235e2c6837d07c10bce31882f28d272654349469196f60b2c3484675837a19d246aca7d06862c52468c6db04d914de009800f0cbe18c40c58536919f06841e78095119b20944138837018d232e5648c35158123266d084531b9e374410b8db304fd231e5bb8a4b0aa1231638989088d7309e43e980b7056d017e35c805f16dd230604b8272917f25bc1cb48bd975209ea45cca67146122de70a82c11c2d22d65338b789167268c4d283388b872c8c39945bf8b8616fc70a8e171c1a38045f18dfe8efb2694561473396f613dc62184fa8bfb1c8c47f442982de10a22fdca630e6511a623485fc855b0ab42fe4281855a17ea12ec25d050108d611a8dd28d5f033c6ea45fd8efa17f21b8c77d1f190a2e1b88f331e910a2614486af05163b1a454c2891d851dfe1448ec086e30dc43bf42939e9a0a4a43dcb79169218dc5b94877881a21ea404c01510ed1e3e08988088eeb1c4c3ba465996ee188432c400995da002238bc6310f1d1a061a386808ddb2d0c5b986370edd056608c81588dbb0c9438b467581961bb21bfc4d306fd190644686dd0c81190e0d5867489cb0ed4321421b801a086a1dbc3b709c900e602b80388f7b13a43de47ad8d661eb23aac75516ed1be606986f883bf129c0ef4453856a114a18ec6db0dea0c72443ca490e2a28da095cb6f014a04aa40cc99311522062431c88710c521a64348b72915f18c45b948ad934a268c0cf412d96de04b45da81268fe32dbc1a387f091570e9c10548a98b3e165c5c248a7964e13e2450cb4309f1224644784f6910309c40bb487f8e4221f649c889b0d15139627286e08a9b3d2c14942ed96f62a2c176405b80b6153243dc19f03b21f34442886c90f32dec4d2820b09f921de32f86e090e721cc5bd487594fa2c8c27d4873964e2224374486f96f22d0c294486d8f7614b2388c6b30e2121a61a082ce90cf094436a4865964e22240b244dd89ba137c0ce48638dba1efa430c30f04ed217e5248a3690b7035c06c819c90af1034218484f88d217ea414c939134a1ffc4144039819606bc01c4849921e0b82422c28508aa0e6c10b8db2892b12545bc84a316ed210e5248b7690830b2c5bc8b7714ce20fe5248a3690772dbc0958b9f06e920de036807104ed20d64d289a3102920ce79b88318efe3d1c1b8482d8042006448088ff128631041e880a516e520ae48a880c9053205447e436f96de01741b746898d122dca413c07b010209da412c07700fa09da411c02100322dcc1a083d0903f1da4607876a903b1fcc48a88151211174e2e981769033269c39d83e8902f18e45248b77070e11e240ac899112e067a24acf2f092a3cc2409cd431a8205043a18b6e902328c45338b788fdf01dc3f7480f864e20364808c4111fd1ff63fe85d88d633c9c3588292901726743e4455987121562404c40d12d615622f3cedd17ee3b7a2e9c5d30e4117664d189a50fee067c44b88fe8ba7179c2e984330bb2202403c8279061e0c9c3ff87f49013179c2e9827304ea0a9c5b98327061e13bc62087ff12011ff644c84ee8fef268c0f247f5920223fc4a18c4105350eee4ca83ba8fe3017409347ef80fa09d23f5ca49147908161028b9d04051f9e47e8c2312091f862a381850d9d1f7e0cf89a314611f7644386f50d291f6e5b7834102551f6638d86d9110e1efa3ebc1b3036e06723eac0eb03411f4e139807904f11f465b98dff095a1c967048e1e8a671c9429943158462309418a47cf8426081a3e4ca3b184a28c2372cb270dc900264a78008879f0a941e747c790c21f2c42e47c595d22bb413247c3934628ca3dfc6f504d9128670a8e17094223a45c347bd888e0dec1d686e0891b38942468dff1c111ee653384c886bb) (ReplayFast.packedGroup 6 0x121649d8484944f0dc47cd4a2580921d922c5c4c30b1526f675a8ec9084a26f20a8c1510ec9288e76889ea93ef280c56285a313ed28863508308943b1f441cc8e1e943717ac2ea8272942b29144c98a3292d301144b44a0d8b4614523c0c5a10f01282e71c826a9413220c4898902931713441f5898a940f07942068ac6940b373c4c74a03958a314c5604a01881a0764563451d8a3a24924fec1b3031527ee20e8138829f1b0c0a7451d89da147439986250a1d27de268897e93df05ac3bb43938726371a4f6c5a1131527ae773899493d31c8c18447a58f4a0f8221bc4370185279e124824b03390fd61b083f5146e18e44e449e58e361eba1d5c41d0755278e44d87e693c309d45de827693bf0e6c6fa44c38736161a1b1c4c306c527763b18ac693b73b9c4ca8f0c8e1b1c344ca49d982b2001410a44dd8f0613723e8cdf50fa1275e11f823d048a2dcc4e6c93911b51e0e187878292eb03fc7f189cc8fa337fc3e88e0912e92756791883293a72c8c58a49d19c6a09722a7c1a1056e0eaa043c0870a9d273e021842307c927367cd8fad0e170e8c38549cb82962e1230bc2370c2e0aa42be46d38da626524e4c3e9173a0f9a4e3c60f02ee168426e8510938b16844bf44e580ae032c272466184aa19824e1c03b006927063508a328d57298c4ce8a3a8c170ca4257860a8d271aac34949bf948a264c51e46f3833e190637986408b2724fc2438c3d1201091e12384250b2526f623385928ad315a45b7489196f62c9c448435586720d524dbc0a5034126d60b784cc936722b43d749b186861d5a4d7c24511fd26b63e6852c93572e1c4d0c93312f91e1e48f878690d72264435499f9272242249ac7f311fd15de49a89490d4515be2bb85730ade15d42b086fe933706ec45647c79b661f1a4ccc18f052905460a887688da73b2475a84250da5241e3fd87cd10d921c6524876490d71bd44684859864e0c3c48347c7851e1f1a227c44f0e151f1e1cd86fd10891c367648ebf1da21c323b5c16b03390e361c681948d5b21ac43881a289cf05ac273425f864e24544bc41599c2a0b0470b4155881605643568c1d04bd054e4568a671479053e0b584cc829b053c3b5814d02a621620a7c14f02aa216237dc6fb0f8e080a4c1c1850a91257e55d84f6924b05dc49242c5858a260c3b4448f891e0d8a300c6010c0e2e12443ca67110d24963128b230a212276193830f11fd211644e892510891c164af87048977257c25d45939de6164a0f8c925113a07c22f6cef30bd90dce779837284cf24941334247924a2274123445f924a227422f428f924a0a3a22ac925113a1152142c9250509075649281d4873722741cd4459913a249422c400b913a002c6f48dfc868b257c1a2436392be0d8a4cacef31df5264644e8de6931f22746f2498d9de63bf24a6c6250c1e13da354c6a9129a0fa2354ca550d521d9239cc99d0e71262e0bb860f0a352536255894c931308fc12884ee930f29243908a32930b00f401a498389560f824c0c16d099925fe0bb860f0a2105f60be84cc8e732924390873892fb1c84484470b92be1674385497b873237fa4bcc171040a25de05b8278800f001c5c249759c4237ac2c3497395ae1fcc56145898b1209724b8c04512d525be5f883de92d705b44b4c5a103f9208e0b7882292cf2b5453e8ac28fab24ec441866a80ff01fc02687d492cb0adc33649638b420f7a4b0c1771045179e2f38ec892bf3fd443d8ff6858b1da4608876c85830b1416081a08cc305b4330495d96ee29242a8489d9bb608fc6ee476796e638047068766847f227411f8b728a2b14645e1851492b70f3c25a49598086108c3d4495780860f624aac0ff1f3519e60de8678928b0ff44a249538b16118a4a8c361146d253e1c3860d0a312536024876492970e1c1f44945879e068404a827a8e4b37ac1cc8df30e4924de3078278925f05dc494492b89ae183c2ae4929864a1c9a48ec7211239058e0b78162924f0f3c14f427d84fa24966808d030e45248e6fa8e090f6d24863bf8ed48abb163c2ae491f911622340cf42bb856e0aec39d427d84fa07543a18d2c923b2454480491985aa27cc4fc86ea8f572ddc1cb87ab07b5201e403852c89070e241c38482922f0e0c12d8bc30a31242e3b58769103e012419381fc91571cf44554787922613ba372c25d1c3e38d212cc4d104b11abe18781770afa00dc10187d3016e0fac3c381a089071b945bb444382da144203dc47b00f6120a0c5c18b08850976357825c88c71abc231426b8d5e09aa2e2c6af0b89088e3578222848f1abc12348fb8c4205dc2878bfd0a2123de5bb8b2707ad23d6262858d0b090f7652783a707ba28ca304c60903a50ef64ca83bc85cf0b9c5bd48f196de017429a48e782ee0c3c361808f04e522fe3898913121121b6540886c912705d42a385168d8f128c78d448d9c46123425686c69047188413947e38c7228ca3dbc3991c3d1a5e34b894716dd182e30581d28c67220c31940c5948a03120cac19516ed178644787888baf024408042dd854a09e20cac19505b90e365bb8a11117d075e07e810d0fc61edc3e6863e8277029441140c594c60e32061c2a905462e1205fcb79017e267418a40c1814a20ea05fc44716ee23c406280c103ae2dcc2f085d70be22de42238b77017e030c00088e10ffe)) (q (ReplayFast.packedGroup 6 0x23fa129c59504a516462c8860a92a3114c2638a04878f135c4d08b6f078e1fcc4e543c78ca2136c5248721038a16dc1d78585078e25443d349cb8e42272a060cb6f026603024e5c91509c223fc45289b29387060c2a386ce931b0a944c640e181aa038443749a1910e2de247ac37d11ea07060e0819c931b05d41e645fd85f217f24c4c91312931c8447f49079c3e09aa455c4ed1581074647481d090d71c4c504485d9dd617b242cc15b0e671d2c1c946e9876228aa28fc51f0329186676484251445170e49c87ff0b15140e5328b471292140a28fc96d072d14765b9851d16f6186405e8721130e20a45bd84d10c1e0914517851f0ac914765bc851d017a13444e2451d96e6170c0bb86e90b421472374ca490dd21ccc45988aa8507163c0bb86210a35098e14182628e33264c562458b922625f20a4c1491a85046e2c4858b03e1046608c811a85273cdc149456f819a1c6212bc8a91da902f62b780bc8107095c041436b983e0daa273c7cb0abd06d60da84e690932274139428d861e13c2137c26f05191e1e4478913097913c642d84f088171b042054763980613d2392c1b70f7a086238cc317035a272a2dac1d504fd15e6775898e8ae73c642cc456d83aa221c69642618072067205ec0bd0b7a15b205ecb79017a09822b6ca1513261c6c38f840d0b69098659185bd130e292439089a513460d4c46a834314ca297459c89ff11a21ffc5008763121e268205ecb79017a1c842688a49146609842b6882906562dca2b6c9a713ae0c3c2bc42618ffe292451b8a5d14ca28cc4d287c30b7a290448986e3123e2dcc4c4897d0c620984499856517f20f6c50989f50ad902f62b980bc8133026413946c980a601d2356cdeb1be6124450e46198ae602f22a9cf291e7502f605e85bd13261ffc4fb43f584ae0fd221ec883139910de533872f146d02f605e82f914a61ffc2a942bb818610f421b42b985760ae439d45538b7a27dc4d380bd0e460be45bc888716de275c41486190b422dcc31889cf08d2273c4c54469804202941e843f596e60d3c169425d8e4226944d18786844b047408b819484431c6443540bd96f2136c4c388870e42269c4d289a316de217c1fa82250442294c17b82eb0c8e06dc48987ff123e25f44998b730e4226243718a6514ba16f42d38b35017a197c483819d0f7a257450989f50ec61a54503422189b63b242128eb51b4207b4067800b16f2221c69681d508a616ec6d9827f0de237e42df8987134e1c841fa82250ece171c2ef8b730c6238043ff8bef134626945248f430e4a275c135877f1daa3bac2f685a70d5a169c5f78ec905ee0bac1108b6f036e191c5b9839913ae37ac700842517de3ad42518fb5017a197c4838f19033a17bc2a987bd0bd23c0c7f1898f08d227ac7688ebd0b12161c1cd86c10d920972356c61904421ab426885a10c1e262c2e983028d5b1ffc390885f130e268c4d28b2314fa0d0c46a854b09de2ce45698acd10911866390894312020c9c2bcc5a1139e15e22d3c4d1138911a67c98468844b16ec3ff8987134626944d387210b7a24e44358815105222b442c82f705d61f3442a885d00be01bc18682b702e208941024393872637120d9c1b3120d15e60bb860f0fa6262a079cb43024503c66e286ad1b8d02f65b98b6f0b5a2fbc2dc85bd05a6029c2bc8521030a0b3c41d804300fa02f415b81a10a9e272407980f08af32dcc5b781a705a6029c5008185059e20ec2d3807d0af111a60ce87bd1e323c0c7938f0d1e763c8c2a68f3708d220c41b886188e170dc430ccf9b069a3eb430c870a91cf22cc0b2478f90b6221c5b74355822603e41aa45c5802a0034473442982161e3a0ebc115113e075a120c4d5048210a2144c5c50511088e11182888b8f17142e343458446171a141c345050509be1a2826e8bdb26342f64991931a3c4a4c7c98d1e2108d611a8990819f033c4c8426b9c7609aa378cdd1131d1afe45686f087db0fb435f498594be2dea483c23913dd1e4e531836114ce1e4c20a45e18e5e1782414c9a31051202600888088cc3137c3304885910a241a46ec0cb13851f462d188dc8dbf1b7c3e8492392461f420dbc1b71309014601f81350426014403a479f96de04d43cf4a87814e0672541c943024929ee1258a79811609ca0a3c053028e08a253bc60f09e929d604783f0810f02840434a71835e06ac0ce4a3f9272220c484429d852a01c414e46a98d520f92430ce1f0b111b7e51f8922886f10dc1e741559e323c8a08dcb6f0236055212ec2d507b60e3404d86df0c4a21840d18005079d07c60f8825c94df299c51b4a6b87fa184c4674a698e361c7c0cf480b94c6202a362c60f0d8910162008405024929861cd8490948b292c25483da947729144c98a3a94bf2c7c27d43a99326299c1d4415394921c540a948c99192263a4cacee91329296e4a1890494b31c4c2c944bb81fe12ea300c69f0c01295e27684d11121294e3908987134a268c3c34a4d8fae13c2523c317036625c2520c88312261c844cfc7ff133d28fe2c58e1e8c0318045174a399a86051c6a04a35856e120243bc9a5134621da517c519177e144a4c2c0d91309272e1a38306829335040a489ca8b1712b470044638b16118a2b6c56d0ec6281a516c04312c519860d58660945700f41f247b78f6e2dca514c99d1405) (q (ReplayFast.packedGroup 6 0x22b2023c0ab0bd617544bb806113c200d43288721109216541db85e90c8a192c23d870b0c72011c51982b90dd206740d384ef114622b2055c5eb0baa25dc03089e1006a1604328872112f621241db85e90bb61914325832704be286c0bc816b01561c842ca8b230f5e0ae44d28abf13461ba41a188d5033a23f416681a7139a250c4cc863e815711f423d870b0c72165411989cf0572068406e85b110dd0186390809b00c22ddc59187af1492154451b849b16f227cc4d288d480c300d42c0865112f621242ca8977076e17542ed85eb0c8a192c602808f012a011c0ce803d0f520f8431c841d007a069404a809701361c842ca847716e60aec14c8061040224543f2881f09de1d94480819116022c241a18821103628dc519819316f214ac550873f0505018603083c0806b16044bd88490b2a25dc1db85d50bb617ac322864b0ca203542208b77011e2fa404a846f008e067401e83e3006a165401e80950e42226c43e8939040219f41a58498806b2dcc15d8299015600f439089150fca1fd415b8035084205c4057811102060c7c18240ab840202ac24c40d592ee17542f586450c96278415c85eb0baa25dc4f0872112f60edc2f486450c9610e4021803d07aa0354328889b139903565b982a705460aa41e7804701aa03940ce847d07e2136c52480e1059216ac20c810503990c1618281cc88ef226c211880088832c8c524847685770a9415d44398ca210e442485950f522ddc1f1863906a6136c2f585d512ee27844bd82a5054e0d8422082a5054e00742154441834216c4070443996e6226c4e642bb854e0aec21c844103412a164708a6f83420adc4c1c38f10dd25ee5b7872f12f6260c45288a31159260e328888092f722e45bc49578b2a006400d895691031ffc2b84849932618720afc17902be2122265c325118101e603c8880857f132c15f4181830224c24bbc6510f0d02160508084900302540d0872109de0c9c48a8a6b100225e21dbc37d076d20064008b72863f0c7c13c43b78bd20eda1f7c17707dd058e0b18b7a8a772fc420941bf833a0bfc02dc1bf00b511f65bb853b08f922065bb80810a761c2a246cdf30ece383c246479193261e423b4c6e314921da2385c08100f211f236fc71514dd1ab61f581a1079e260a353c5a315ba080a22cc27d056a36ec5028df508b21b7c0f8468195ae2b0a22fcb7b0c1e134427a411b88be046a2c4c08b02fd102620482788abb133c1f5855c8833104c5fa84188a6b244c3108095064e2202291c32702ee07f21d4c89b09f90e6e52783a8869705c44bb820685bf3e4c38541f184fa0ad46dd8a0504fe0e6c3568deb08be07c44bd8588852f1654380415d96de2de416f863116e61bdc0ae41c196f20d2c35340db875e036a0b1c631060504fe1f5838f0a79036e267872116f2036c4ce823081b72a3c5bc818d02c614d45bd8a8516de1c84340805d027e16dc48a8a4906a623d43c980db08220e442c685fb08461fcc0e085150a460fac052806f052e1e3c4064a8f8a6a2dec5b9889b0e422de45a187af063a21e2546c1750a8e144a542c88716f12a0e4c68290943b24fc34547a782ea02e4287417f82ee05fa29aca8316de245429a823f09ae16dc52487210b1a1fcc54285b70fe61c845248a8316de017448a81c5101a24044a18233146e0d843d380db08462872542c5850c9619443228901101a250c1198a3706c21e9c15c876e9507221c5bc4a5f82de0f3252dc16f033914d648a872103621fcc26b85b711fe19442c6858481b7036c3d340b9817202bc10641258a6a04924dccb6f00ba0dbc52d82289293105406dc0db082114fe1c7853e8ddb1bb45bc48a1922a25223eac3951372104216fc2df16f10a7e39787d483832dec59182c316e606341c883cf14be2a14541823f06860a7c0d280a7014a06740e084ed11412a0e1618b7316f613e4376823709dd297e5bd84f709f608fc3764295859a0a52529c34309ed290611e8dfe94570dcc2f74a238db6207a50ecb73047a0f3c3b749af847e26ba2c8c6450b211bae5b9823d0c521baa504c36114611bae154829a8573107421182b882bb1bac0ae49318362233632d820c857f19d40ce42b9857e0ae2462c93104c922863c58875871e068209fc3af027d0a461e788cd03410a1e143829104f1058e11c81628ef724543bd48638d3e14e2282c915118904fe3f9813e85872dec44d88a0827f133c1c3837d17d60e0c48a886305862dec5bc8389027e14144438b788a0b141445188a50e4226ca282c50516de0d3c02e862511261c8447f824110b61c7442f836100de10aa282c39709f227cc390885e827f14140c6813f10f621d23bdc77b11fd27be02a841491eb0d841a948a796f6223c453487590ea2dea431c2c316f22dcc4318986824b296c092486395761d1a1e3c73510c50726533872f099107060e481c085870ebc4f78b6f00ba0f1c32586510c8a2454524872109b60b241b38421083e1fcc48088ff128608fc6208b7301861dba15fc2c3057e06821e3c60f09ae27bc5b7805d078e16dc5f585850fe607240e288f5049613d40358069122a292439082c915062402500cb73069e2682321c2490c8527de0c1820c93df221c5bc49cb915a28f2466c091119907be02f805d03dd26865b98631031a0a523b7cb730c621dba305c911123e) (ReplayFast.packedGroup 6 0xb6433489610c4205dc04a857d03462b743538ad5006e02dc0e141a392b2055a0b4c6b9139103b616c82f901be1c8c17782f50faa03b43c88a4f13261dcc1d983a7067a079419a40ed8faa16845bb8387139e1ffc0768a7d11f503b60ab891301d9055e2d0838712c218840bb8095020b0fac28d40ed95861df44d189b081bf03b40bb82ef020a0b6430787d305ea041416c815716de05a40d18b731492035c06c87230656037c0ce8b73037607f44b585a1008606841c1898a81db068c2b18b7281bf16841be89ed0a3a00dc0d080df01da1e6a195c9390d16225c0fec9390d16226445687ae82d3068c5b982ef05ea041416c81fd02d213340568563126d07f60ab8b6f03462dcc08280d901ae06741be82ef05b2158c30784b113d9068e17c832b020a0bbc17a82f916f21ddc3c780bf08b1066643d8b430ac9055e4438b78829b010c3e74105820a2dbc4438b78821f1f4c1e0410590922dec0828a4905ea0bbc174872305b2136c3d78353118226941b08653029a09040878376829b1ffc5bd81770b4207f4024879d05c600dc12d86af0c4a253427c820b156a21ec1e188d10db6055c47780a9029a06641e886fb0345043e1c8885a820b1c8c17a82f916f622045b782ef05b221f45b984f116f62124391888116de136c524835306c22de448a87af11821fcc4be89e910fa380449986531f06269452e8a6509463c647648f431a5a345c13e82b5019e0bbc17e837d07220ddc6d98dbb034a37e43b3810f10f216c47da84251a2e09f415a80cf001636cc6dd81a51bf216fc75a85c70bbe0d345bd8a491fc20fe40828d410f8e248c135877f1daa3bac2f685ef109e1c1407f854d1e763c9c4c78f0308ba0fa41f387d10092231a43cc30d0846107443c8b7301520f3c434487991a221e41058b3911d5043e5b983610822043c2fd886889e31ddc27848c78786082a460c8a5114622b2440c88716f121260668b6f149210dc5bc447396e6063423943b7933a0eda0bec16902f920864d281da8eef05bc3bb481f89c61f5240dc595075e2562400c387027d1fd64c989668d371a6c4d6449987020f9a1f7c37d07dd02c601e80b1093207fa34fc16f002e279c30787d2832b008401183af056e0e3c2d8886e822f047c08b811d0c4a18840ca40d389a21a7c28b405b81a600ec02d44c1847a0f3218dcb6f0dee299c49d872f0981074e18d81d2840f29f410347d58b2a0ebc37f4207964a13da0b9c20f02e6081a3b6cb7b0c1a13440b147638c6213443f047318e6206822b9c8310ae63ce2090c6f702411cfe5a1870a8e4f2dec3b1842e8e1729f44e9438589a206841f583848e0f063c0c684888dd30d3c02e820c82c318c40b046d780921db2354c3250c351a9611b83110e4d09d631082748d1f224c5f58a8c8d07226c4cf467f8b7a16c4465467594ee2dea2c1c8c707120f82058c03d016110e61cc815b16e50d765b7871514ce0d7211ac60f0b062dea0f8c2351b8a033c0f68da117a6371a0b0c43916f5046e08d81f082bf05840af451f96ee295428f428d846e0a3222cc23d0e0d115622a845880b7004402d418596e6061414c80bb0d9d097e489825e8cd3223c3ba433d81f20cf2023c04716dd148e48a85228b871c4c50e4253875e094a2b1c8830b85089608f822486db2dec1b685628abf2c4c5bd40838892020a17ec3ad05f90216064808486d72dcc1b5855e8cb30d843ea43b9877219d20fcc1f91e5d18fe4a888c88c6f209c04a847c8c17007400c822c8b57008c00f822c89773e0c25d453d869e1a9433443c18a2e0f04101453b871223da24acadd0fd22b12171c1770b420b8a20acae1163a10521b4c36916ed0ea61d48b7a88ef1fcc305446f884619b2227cb2d16622e1a220c5bd158d10e631b871718aa13f220cca5316f51056496852a873f2ddc1c3839e87e305e43dd827887c73ea47f0844e87af14f45e4853887ab00b426b868e870b0e1451741a9854a06a20fccf31092a07e21e0c0370dad0dee5bb83870cb10da61bd847a84eb025413a433d932e079433f42a18b2a1ea209ec33d027a0da2061c23d018609e2040c41d07ce0ec41664073810201cc15042b385a20acc09b43b78e5e29b4518438b920230f447e43778b76017429d84be869729f44b9431f924e2dca161cb7b058631543a34083811a020a182c58d12950b7e7f082de85fb0e441bb42cd8cbe0af61c782f285070adc15c8277812a2782100c3610f91078656a8430834b281426388c883270c4430982451181064650c8a1f170d059e31881e0827f108c51641118c72293c1f441038b620e4420840e1827e068206ac1a107060bf2057c321057a09da055c16706e90276447809c80c721bc20a805300b206841c5819c80c32384215801d1509011e1a780c0806b2384215402d980a00d42c7897f005a0e1c5bb402d805a194439087af097a229425e88a3115900b64bb8035125630142c7897f01d205dc2ea85eb064e1f4c25881a100c219441db8977006a163c0bb8327143624ac602897f01d217ac2ea87d3096206840238b7701360e2433c806300ca1c8452483d7146e2c041b08683110200b2030c915006d00b64a1802c808f0c9c48a808f0cf200da01ac3af0ca21c84424859512ee17542f586450c9600d403089e10156011c3d782b909021aa436d84ef1146))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc533812086c72944519435b95de28a21a5ce0d1c450d2651c89d8867b103434043358e9a1e32197c993146507864c981e083b72b540ed432b96f60944152420996de251c10440c58e460312013c02708210be60bc88bd07e101ee4b9883500f50bd631c8a368563290c51b4203934e0ebc50141db808a168c0ed40b780aa084c10640b3816602dc10141579d9222a476a85c90e1e0dcc4c78f270bee213c3018f3b0a9a03fc7cd8fad07460d24137836305623ea47cb8f8710623cdc0ab8f2283230ff42ca895713f60682003cf2f1e62122c003819085df0cbc58b8122827704ec5b942e9872212fa172c91501bf1fcc4be4089811214bc3e9827308c2115c15b852501bd0b765248221115a28ca16ccb7b0d22184c0b5827883b725bc0ed42a596f618c41b64287902a267a0c3c1870ce509a6797848b1e61097e15b85bb13de1cc2103c2b7071e105a063c837104a1fc204ac93b103901e65bb8827012a01e40634205883a12620edc5a3008a0f820e1cb77012e184c1b441a395a6246c5288b1d0a5505f65748acd158d05be4ce867082af3af40ab4081870202020b6c2b7070227220b4c20716f5055e30c8f0c82070a94172406b83223cc2032c41d0846233a000cb790e460004035806501ae2dbc5338887146e18e41cf40018002040c5bc80010e46299c45c81c9146e18e426a800116f2269c269878f033a2ddc331410396de036433b40c382ee00da056c17505b902762d08c010b8a137203dc7f30a0900960bb8968800300945b780d70002269c17a82ef0e4602b40618b7700f618345bd888f16f218345bd862305fe21ec235850101121b3a03dc2d90e460bbc17a82f90002269c0128b6f015a030c5bb80d7005602740b482cb00f6040c0ab416989ea219c4478b7305fe24e4335807a813b2dec4898723013a0bfa0abc36d0c622dcc44189390cd5030e5248a32815b0b6439182ef05ea0be4000802b004a2dbc4d380c316ee02b406b810385fe1ddc03d887d16e502b63108387134e2dec33a836d0d221a7c5bc8a31136a05bc4118a6306c209e422b80ad17e2149429780df8a62104c029854e8187292451940258e4600044d38a3114ce2de2000c0df16ee18840618b6f01ae036406f8b7705f20bd4177872305b200945bd815702d21fcc48a838702fa06745bc81a3040a0bd417c815702da0b6439182ef01be2ddc0618b6f004a05a406b80d902fa06745bc81a316f60e1c48a87f30c72290c52881c300021fcc44788a3114a226c1988343115a2dcc1b0869903b6114402f8103061a0d2c34782b6838724244a08933038629f42d0851107c207ca102c8f5146628dc4608a5d14ca24243418933040a29f420a81c2840b2dcc2d085110a3202d42a2842b00320294467826910d1070e0e18b3903bf0cbc3518ae906b5068e2c686fe82fb1c8c17782f5004a2dec0b48915013905a606f8b77070e030c5b780df16ee0bd417782d902d201ec42d4169804a2dec06f8b7705ea0bbc39182d90dc205f444788a3114a258424e817708b605a4102417d82da16845bd81a3040e23ea0b6c9930a65055e4ce831516f102760c5868316e501ee4b5818b00862dcc2b18156804b00944ce831516f1009601289930a6500960618b6f019a035c06c80df16ee0be417a82ef05d21c8c16c807b05b20be406f8b77070e030c5b780d701b20bd417787230c721ffc01289a5013a05b444780c316de1ffc2c580df16ee0bd417787bd10b611c44c0416d81862dbc16c82ef05ea037c06c863916ee0e1c3de885b0d3e1e2c15b89c8813b0db427a82cb013a05b449c88ae82db162c441863116e5027634f89b502de09e405682b707d20c142d1816c80f701ec3ff856316e605f4165809d111a1a542c581df015211c41e241df8c620db20bec5630daa2dca076c80b16f10276165899b146501ee3ff807b013a2694519409d96ee0cac27a8a3313460d0c5bb83870bfe2de404e81bb1046097c14388ac813b20240ce407b9466269403d8b77070e0b2c5bc88230d3e26d40b7809d013609e448a80ad03be1d9203dc4f5134a268c1a18b77070e11ec03d809b16f2027448a80ed12121d940be804912c90cae165845b10450a1e04d87bf16e5077e15b804907cd05f60be846c804b2de431c8b77070e1c8c04e891501da00945bb81df111e220c1b6863116e5077e48a890908e226d2012c69f136a05bc13c80ad056e0fa418285a302da268c0ef83430049077e238890882db0adc5188ac506c216f420d838f085503b65bb819d05960dfa04ecb77070e27240ef85a1070e05b44c08443040a146c35c80ed013a247c238858a83bf0674165837e813b29fc04e852506d903b643d846b0ac9030e06f8b7705f20bd4177872305b203b45bc843714ce072451889a3134a00940618b7716f206ec0cf872901361b6441140c385de0be406f8b7701da2dec30684f516f210dc0e48639088e01ac0ce8662804b077c1c3863916f618341b6891f102a2dcc317845104be1a4401283e10cda165c20f82b702ea030a12fc9b502de0a1a0fec68d0415044625480450cad03b606f8b770cd2188407682f505de1c8c16c861b12c205dc04d8095070e1684088825f03f9044604d83870b420adc088890a858b16342db858483fb1b5c16241c38f7a13f2076c0ed0b46037c5bb82f505de) (ReplayFast.packedGroup 6 0xe3e067800a869721142484339908a161a18cc8451be909f613e8452856b09f415a41d583aa114a18bc88b0a390c1e3f684f485f30ce45bd418b8fae062a162c3af0589046e22a811a858f1f94499890d12110aee3ff83cc84c31eec17c4223803e1182081c10316e5016e1d8805a8437134422c421980221462106c4a7063107d6007869e83db299c51e41eb9416088a0f3c7e9030f2b744c98ac281f32dcc70083990b8100e607c80388217075415a40f996f2267418a4039807238ac1a280f90016042c18385bf1bee37ac0c3893b10d5061e69681d5030d073e69681d50c6623220c3c633119103e606781ed056a36840ea87e51a5a24fc3898915120102365b98e0107320d2a01cc03903da033c07c803903da033c00585631bd637dc2df85c7091a18fc0ea8d2d0916075469683c10eae225c44c88ad011903e65b98e01060e0e642e38e231c1a37dc6fc8deb0c7e07541e080f91a5905ce5b98dff095a0d2a07cc775111a222c4568b7914ce28cc3ef80df8ebe127204ac383090102365188a6716f100e606f8da101f200e41d68da103ce2dec10c89a7012a368404682b5041a2de2046c3ad0432269c18b804507d213440b98721000202340418843146502365b7808d110e2de2046cb770952086c046810104c22de20b9c18705fd02565b98dff012a269c0ea83c1102234b204ac2b5019e0fa42b185711bd6171c6fb8e0d1c4600043908095116e1d2c163856f0c9a191c0b98317008a12a40c9809703ea07ac08083fb039e04da0b9c7af16ed02565b787ad012903e607c82bb1bf2042c2e3848d0ac637aa07cc173019e0ad41068b7881bf368427582b5019e002c07c83e91bf216fc2e38767091a37ac4418da1122224e406f43079c022dcc00583990b810aee3f980cf056a07541e08445012a34b2130c0a90f2e0d72106c1d51a5a269c53387c883cf00e443f8b73075a093c4d385a117e201140f386a9130e2dda0f3c7210996120c3f183de82e737e408587670b8d042e0058df90b7d03e66d080f902e603e46d084eb056a033c00581e7021603e20f3cdeb073237dc2df85c71c46383443f8e0082e721fc5b9410b835a0c5c0228da10bc2152439085a102e6120c15b825f0f6a120207cc4eb056a033c5bd80f916e637fc2b885c7056a033c2b18deb1bee3834711810b122a3682085cda1116e1d2c49c872101be225c44c88ad04be0d8451840f980720cfc00081ad062e094418386470c9a36840f3856302162dbc07c872f0129079e20f818d0b7618c44d0876f07a60a7405482bb04be0d840f3818d05a6197c13041e796de10b402f81e7041a0e3c32d41398e420b72085c18d0b76368402e86e903d624a409c89830cb503e607e80f902162de2275c1d5078234b45bc856d09d604445bb4095812a268c408444583aa34b435989a50889069645189b280730ec401c857d00720ad4067800b07620034715805b0df206dc6d9805f16de36ec39781a51bf216fc2e3876704122de22bec345056a033c005800d0b7e15c46fc8df7073223246f585c107d2380402d863280730ec40ea8d2b1a5a1c0c01c8e2b1b660d143ff8a5903e237ac0058df70b7d15c66ff8b73001617042df84ad1bd637da2b5c4cf08ad15464568aca8a9f00c40d044bb9f0617cc42786b10975132e527872114650f3649c89e2849308f44c64229812e184c12440ab84520d84055424984921a7200ac015001a279c2c4403f89960c940b881a105a200fa05dc0bb079912d6010801906220f3c0488237096915265b780cd0682030226ecb6f019a1e7a026c4dd16f500c6018804d025114ce5bd860f09a208f40b1452b8c260c0e181802d09c617fa233c9eb132a179c23342618a3609820e1c1c316ed0dee5bb84a906f5149611e8b73047e091449c87ff0fcd14763fc88be8a370e44179420996de299c104403d833a00f40df4519802a0df44e345058fe61412158ca5d0561121640a84848a0b1c8441545018e421e720c5c24f0316067227ac8a3127e141219ccb43067213f2278c7fb1146121a1fec0d714e90aae5458a89157627020c1c8e505562dca09cc5bb056e0ae40b8820f030602e42a4406596e62dec489823d064e2de44438b7707fa184c0328a67184613ac518861f134e168409c44eb94ce1e4226ec4e30549135676484250bbd13361c181a087e72dcc31883f2898305c426041c38952070a263c48b1b42245201fc03f02010a5643d8b430529022e0ce81a70116082c4a6817e887f2ddc21f85510712249225fc1330bad127640189a50ddd122e2458b7889331e54080448b8c7e09f468b87610dbd0fa66d984c707d111c63908870885f21ec2ed84fc860710bc602830288db2dcc1b5893d118911ae44b8806816705c4059827888c3006401088ce88b71f1c2c3402b921e246c5c340278056009a218c9a70b4615ac218406b80d63cba22bc38f0a8a0f5a18cc3190c8e1694304445186c21f2220fc4eb0c8510562e485dd0bce3b52208ce231482383213fc27d04fd10361c4855687f31ffc2b843f18f6e27421f4cdbb14090f4650582451c550f1627684e315850f0e524871b14450f060ea87151a590ece49c8684873f24f435d43858042008c00e860d070904e63d48139008629aa1bfc917079d0da649d8902824322b40dd87bd0339042e0858b6f128e)) (q (ReplayFast.packedGroup 6 0x6241c384a900ae223c48880c1015616ec22b801b00e902ae12a83eb0e2e11d42cb859f018216ec5b7805d04aa0fac43d862b0c6a02ac1eb40f980ae2dcc447891101f1087602b888f0fe6262203ac37900e906260c48057043a06342db8b6f1222223c267845700ba14f43f2868d018224c2055c3950155087602b8b7312221c8434142178be6154c14084ba8313015c44787f315ba061c38c83a115161a84428866a825f10b41314093893e3c8c42784ad09c9015e02b872f16f2299c51889a51346247c3c440738fe619c4097837480af2dbc3f98b7716f61834488837b088e06240c68631069e1a2c2548387043a024c09980a508f2085c1ba805700e508765bb8b7b088e2dbc10e87950cc108765bb838709522dec31884d10b761d8c17980e10e920ffc3cf421781961c8c000880d0ae106264888b73110603e203acb6f00ba16ec21180410e9204d403a83df05fe26e410e859f031212e425b83ff10c5080e10b820289cb180c2a68974825f04bc4a1890484df117c7d684e504dd13a607f897489cb0e8c21644bb8c061534232895504c63eb425d44d3909e1534301895508ca3eb413784bb87461222145cf3705150dc61b88f9c81ff03fc30844ad9e523cf224fcf270be90e3e1c785be88cb3f84232448f9fc21672244cfe1091d117e7f18464885b3f8c247426d86c2250c24f414f813609b2051c54709d6028c367400f801e053a03cc837104a01e21fac8890ce90f4638d8694869717e45bb4317927e0c5a086c10d022a1a6a157c2af16e50cfe28e8b7286330b341a5405b801a016a166c27d06310a564538a5710f609520b9cfe316e612b46ff838f0b820f040b985c70bbe0dcc25d857912420f4422f42678006035212ac5bb0d09094e122845e8407099c50241ef89d2146a0f2c9111269020e425848881031a2c0b4856301021cbc5b7869f035502062b18b7901022ddc44381e50ac62dbc34f805d16e60d3c3ff81690c621b541c5884710a2280c4d189a5123e21b445681a7010506ae02e8b73069e020c0b6cb73031a0fd2041c2cd035502063ff8b7902d2020453386bb127e2dcc128833f035a063431885bb13421b5414e80a9085a07bc429869d040605b2040c4a9008a2dcc0b48b6f069e017434f8083010206aa0b6c02302d906ae5b98253031a18c42dd81ab04aa1a72129c65f0a3606720f2c169052a13942d984e303620174269829500ba0ebc2ca80450b662de41298abf157a1c843ee87c90f4a079432c855889a72dcc0c68631069e0af428d86650d39094e12986511106262214ac16916de2de412982950ca2164a14ac72f14ce2afc518424f89a619dc12782948dab2dcc128818d067e16ec0d6805d036e0b4c166869c8a03292428046bd94e21ba21d9c33910c103e639083b28017002c07c46bb8ffe164a35ccd430f463502028c42300a10d463ff83508d47183c35180d48d631ffc51f46a78c1e1a3a351c60f1125104670b81831c2905a65bd888f02d10f461e0841107a11a7e0d788dc82230114254838702222fc44b1425389c6094a055c13701551a7614e88cc8d232984319446788ce3c32230ce0108c22dca0c0c18103411a36391800111fd1a2e4c984ca862b267418a46859386038233acb2501e518de12b863e89273cbc2498f30888b3af4222446193be18da222c44508c111c65738ad115890126022804908e1110e26f84428ce70004715467180021c8c49a466396e60f3c3764469939e084c09f404b96e60064234402f805e012c094456d8b7a16c42b6451587d614522eecdb309220a3c2ee454f80de153a231cb731c020e6423146438c1e2a0a31fc4250af118de704863387321b92317cdeb09e918a631686271709188e1b0879e8bef292447a456b8b6215aa22ccebf1d921c347688f0d08b23ca42fb82811e763cf430dc4a31e363c8a2c9c72f0b2517e604b85f88537250c49c829a8c33269c1b08a308adb1ffc5604213934e18e451940558426015403a432d80be15b2080c045095e0cb4080405780ae1992304c58f12fd179e19c84c310260e4a043c0d70486021a18fcb73136e0c7a1f4c27d07d2368213bc2a704ed12466d9849088c315e423085e71da110a64f8842886f32dbc053805d05a203241bc45ff8e5e22e2061c30f01850c162c683050f5218e45124095883a02522f6c4a504550f9620e838307c917764ef86fd0631175e32884d70b09159e52585668227043408988a50ef50dfe15383eb06fd17264a1834112011456267851484fb09f450286f10d7a09fa1e5c3cb01a91696314862f0e75162e15b8587808219b227aca610dca0f4c1cc84f482db12a40b6457d8c4223622b8cb730cca28022b6c05d10a90eee1dd84ca8a3b09541f945198596145a19dcb7905aa0e72157c33b055e029414d45178c6208f429545138e36234227acdff098512265b9893909110eae1c183aa89d7145c5f58512894f2dcc70083991c12241a24ec7ff11f907560ea8a050de21af42da4491821636ec37883e91b4216d20f5c38f078216fc3b381ea89172ddc47e8901071608fc193863684cf042c13344619dda263a22cceed1321115677685ec88a73bac4c8441591521052222c8a91dad0fee3bf841484d7388413543d39c4227420f8c1f11bed0f360f88df8801707c400540cf819e37da1e0c0cf1bf1) (q (ReplayFast.packedGroup 6 0x2c640384153886a13bc59c802a823b00ac4164119834e229433c823507dd045e3058a39048d01c652e8a650e420b8401589331201019e34581cf1a2e0ad46f580cf020212341c78eb50b8e109408b893900ce2de47da8b771e0604746ff81191e86221c3908739149234b451987c31d9209ac4d2881d0bbe248408d83730af21b4c7868070823304745bc811716ee088449c806716f6183c5b786f70e26134408c89d714ce054c0cc889703810476033809c822f019c5b9809d86be2dea033c68b022e019c43f409389a209143078177061e056a033cd17056a37ac0678101091a0e3c75a85c716f206ec268811705760914307834d1be6019c6ff8e091f6a3e0c6d98da1013a05dc18786c50b4209fc5bb8f030fa6026c12d86af023a128c5248189087e08b440280031422130c04982151e3221847a181568377045c43f868b1a2e0ad46f580cf020212341c78df300ce37fc70481171b66368413f811d05122de41a68fb51f063ad40e783fb16ee3c0c1b984a31f263d0c405888702361114369821681272bbc4ce80931581019e08b82bb0376086c13a8117057606ec10d80bf00cd09d65b7871510fe13440bb830f03661e0442041e381aa1f4439840678436134411b830f03660a3436280670fad06ee5bc81171686073c5bb831d07522a2c10588ad0e79045e0f18b731bd6345c0808df31c0238241cc81bb0dca38ac11b886116f2045c1cd899316de34b422d8a3903ba079c180849509da026c2de8457061e256a0f1c1cf16ed07766d98d171b4209fc13a4117949237ac68b81011be638047048b73073206ec372872116f219cc7158861022e0bcc5b78d2d08b6204c51c8177061e168427981dd03c61ab41f28383083a0c1e10983de822f38046f58db31a2e36840bb85a104fe130c13a860b0b5634ac16f81a107260fac1c181170a1d055e7c9815685f30d0c45042f3860e170c452815283770bcc0dd82e316f10bce0e78b7685c71ffc268860f02ee1684347825b05c62924076872116e608f447a89870f86269c4d2842b068622743e942e3910e2dba0ddc2e3039e2de42518deb1a2e04046f982b5019e1234253838f0512105478c87391d92095c0dd85ef1f260d347da8f831e0618fc35b8f4309a50b8e0e78b7685bf2dcc1a08237003e008409d8bc9063d0af653383f909e222944e541cf8c42199a085cdeb020237cc6d98da104fe042a0ddc42510b9056e3e98188823737ac6968dff1b66345c6d0827f04ea2dbc0808df31c122dcc430811b02b61ae40dd411b9bd636846d98d1704fe073c0808df31c1221843a5811a84eb130c37e81ce84df37ac68b81011be637fc7048db304e909ae6f58d17020237cc70482b5019e1234483826b04de116a14ac001061e2932147cd2d09ea06bc6a18d4110261e841c942179e1a085a049c99d01250a062d784ad0a9a2de425185f31066213c16f427584ea042a049ca63063a024c1054275851e1b94137c6b9069109562c688131472133428a424f85aa147a10ec2a704e9049609282e28423082c17c41ff8ff21f9a0e7cd17039e130a08ec9070e96079208dcdeb1a2e04046f98e090236047408f843903fd046e6f581011be638246d9827f0726179c08d41ff889a0eca08dc11b069221820f2c90704d6056c1c984c283a72dcc1cc8e011bd6345c2318953039f1b0419c85e7023e11320ddcdeb1b662184399811a835f042c09e86910dfa0c620b9c44d067104f6319810a813b027417141258b1a18843c185c50989036e4aa80da81973eb4065410b9bfe38245b986e510b213d2080c2b507d103e61e6876681b73eb47c380cb9f2e02ae07f83e2814329f434040938e3e1faa004cb410011020e24482628103166c0ff40758c0e074a038c34d1f063e4c0498f1b094617cc2a9807080e73ed41d1406d8e5a18f2028cf931e3218dc35b854d055a3c34791805080af237c10540519066289c1a6860304dd011e32e804701b6015a023c05716f2221c02b8b6f00a2007c010805d00da011c2a480a5069e0de439180cb0ad2285450482c90c32268c4d28a4b123e11dc2d0804507c20df40ce8a7112e20c9c277406d96e6220c03687230002079432e406d96f2015c0288b7310e60f1c441806d0cb901c6427854d00e901b65b7869f16f2020402b87390b76295c02e813312221fcc03989b9014201c403684b9096e114408089a7115a06ec0ce839106fa105c21086010646084409e40759f063e4c1a684e880a32dbc02b8075052a014203ac65d00ae295c5b785bb00ea07bc3b182bd031a196c1bc86bc80eb2dcc040891116de017402b8b7914ae01d478c87f301f234b40858fb5094610942d0804500a209541f5887b129e3c0c041899d0156049420185a907ee19b2041cec91e8605cc3f98add0e3228ec1b085690152020a0b9ceb5031217442e785cb0b9a15bc0e78172831316841e5412596f2298c51d805681f3250c1a3890481571fcc4ce847116f2298c4888b7311061a342dd805714ae2dbc02e89b9024a04d4054825507d621ec2838529072a26ec5078539158a063c3838adb073e11b203ac5bb047e220c5008b7303562eac0c68631035e02dc239405b8cb627dc0d040578cba015c2f08b6f043a0d1c02b888f16f203e40c6807509da134427e805b049d01d607c87f316de08741a3800116ee) (ReplayFast.packedGroup 6 0x350440987a1072503de4c983dc81d31adc791854d055a031e4198a270c2a117c131842d07460d347d640b98b5e15ca056c1550959028e78c849e80ef060c366406f9b420b346f581ae80d305dc30787d3015a2712019c03310162de2019c0e90066221c5bc403380ee2dec30784d10d1e03a40518b6f0066169c2d0817716f216ec0348a490e42261c51b82c9134e1e4c0a583c9018e07ec11083270bb101a63f9891514921c844c38505135e0b244d38b731402029412f403381d2028c5b78a4900ee2dec30784d10d1e00cc164872080672dbc1a3824116f22dec268860f0b760ddc1c8878f11e20dbc0378033028a050c2118103037e01a412981c70c8e18a203bc0a3024e38ac0e78f03084a03a47648d17056a37ac06580cf028e04646d08eb504fa0d1424685df14160dcc490857900ee221c5bc40778e421ebc4d389a513460d0c524835306c2052c7a185a102ee0d347c18b791e32128c07b85ef0d6e213c2a680ff00ee13443518525017101de7c989551f5a123c131848907463ed4155874700ed049e05180e9024e221c5bc412782ee06b42d0830f029a024c2dd8b6f00ba0d1c5bc81530482049a0a9c01f0046016a0a5c0190036097a0a3c9150e4224d41df88a51365049e4438b6f068e16ec093871f0e461c6c0378201134e268c537821105bd049e4438b6f068e29243d782c9134e01bc174878e821f2dcc0cf88150f9a0daa063cb73031a16ec30784d1047a18c406382a708661a22081c5410b2e087a074cb77039d03661c883ad082d035e10381a0818f0fac29f81a080df2dbc02e837700de21d2032c06500ff1ffc18940059bd634b40ea8df31c122dbc68b807f0dca0f4c002815914720ce205ccb6f00ba043c3e9834f064e1ff45b9407f83aa37cc68b8e090dca0f4c208817280ef1c840a381b102ee16dc1d78b6f16e60d3c02e8367129202e42118181003e0294093807f00ee031c39086210296205c55f8a32818f2ddc4c389a513462afc20c83430c4a22743c240b98b1a16dc1d785d716e608dc5b7834f00ba0d9c4a484230cc613ec31280c702ea02e43d3810309d60f24053857b0f6603a2063c23716de0d3c02e82b70a9e031c06b80d905ae03a20a5c177079e060429a821d047e23fa0a3c3af07a9043e21987ef024d02b605684cc81d3071426282c4815b05d425884ea814703b405180ad16e62dec30784d1047a058c08781cf16ee03a44438b7881d3073c5bb8a4902ee13442d0825b16e618c411e8b6f0e42174c41f8a3306c203a2092ca33059203a64d38034815b2de408780a316f6073c5bb860f01d229243908125105228ca055c3e50155028e05180ad110e2de2095c74507f102b65bb81ce81472de418a868b1d6a345c15a8deb0196033c080848d0b8e109476485df0146073c781837316ee34b46d98da10b6a16840bb80ad0ffe043c7da8b6f1be63e0c7a189870e4229244d389a513460b241a180f7024a38ac15d88fd1416074c1478943137a1c342228f0f0502176c2f285eb0096096c01a41258b420bc417b86ae81ef217c4a68235022627fc20340a3815a043c09289150ffe2dbc4c38721149203a44d389a513460ac442f82c916e60d0c17c8a650b920b1c2fe82f1006203dc16f85db0bca175447081e30146082a07bc12b09da082c1e1840701520b3c3ed837f05460aa42fd814b01ee12ca095c4f709fa2c7c58c81de824b2ddc0e740a396e60d040d384ed0bb617ac2f485d51612028c17e8407027602a415b83f30eb20c32089ca8b04161c7c4d940cb819e0e3a056cb79015a0aec0e78e011e0637ac68b81011be63824345810f015a0aec21282b5019e12341c78eb50b8e38ac50583fb024a136c764892110ba3d0c251834d005a34b47c18db30af217cc42780cb015a049439087ff022613844d940cb9b42077413f83d30da63c342a9854d03a626f42d788331f0e0dc47c980ca824b2ddc0e740ad821e1a2c5bc872105e20b6c1d7802d16de0c54056819516ee29243d782c9022e1f0c4d28747068610bc09d8034815b1c842c683af0c42049448a887f16e6088c05682b70f520c1404d827303e5047649c84cb07760ef40ff41198e422852018cb6f0062109a087c067039d03c61378b72815703c40a381a080cf02ac04e8b7300ce2ddc5bc80e9922a1c844cf889705b9019e03380ab16f62ddc074809d16e629243908829146503a626b8609125603a42c781770c1e09140dc830f021d045e55d89e50e7a082a055c0ab00ce2ddc08b84cf075e163438041178fca1c842708113136503c65b78141025502ae0558b6f16ee2de452486de8157019c0ab8067099e16c42c78b770ffe292439084970e0216145bc82e31e062dcc1cc8deb1a2e04046f98e011c1238ac3728b77037a2de439c8db31b4209fc5248721057a34b40e9870d1e1a0ad4067848d094e0e3c144841506e63e0c764825708b218dc25188f5092e0d347c9856b1e321adc791829312aa3eb40558f971f0e0a2c2cc89bd022e26fc1e7811d01e2046410581530d262bf412781cb0d8209541234157899e163c44d89390ffe1f9c1d7870082a705dc44e823507de1022078cb770732133c6f58db31a2e21ec57c89f30fc208941cb825512da03c4123411d8e4226fc52e8a6513261ce43958153047e055c43d8b39023a00d20abc55f130a)))) (q (q (ReplayFast.packedGroup 6 0x11f451980f5095611ec1c0805b0086015426c8145015501e603c808100e200cc0858f050c26275c4bc87211f26001c08488ac8187184c1c385c50b42262c3eb80c2822b293c19740c7834e1bd444c819d029e18ea003c72112723ed40198a3306c6280c5218aed15d2128400380c701fa045444b806f021e04144748260818f368468b8db304fe3b2421282b51bd6033c13e848d01961a2c75a85c70bbe0dcc3908df31e8637fc70481e5124215e405186b70a9a0ab40638f231e1a1b4c08d886114ce1bdc26187df0726047c0cc40818c26058c1fe865e800f09a424981f9000e08ac021808082171c844eb8613044204e44c3810980de0484047815e8157050c2cd8b8480df2a043e6846a809303c403889d716f2002c30989cd12721ffc44b8899023a04e42828721101e01240ca8581103625e408481a0809303c421289cd112e2de409c8f051132047475a8ec91c56345c15a8deb019e14146d0827d091a282c06583450bbe0dcc3ff8721101a22b451987511a8637cc3ae890f06c63d0c0198fb514062bb4574806b0092345c15a8deb019e368413e848d14163b2421280cb1d6a0d142ef83731e863e4c4298f1910421f7c5338d2d050a01bc07c40499b6609fc0558721127238ac6f58d17009218bc14788c31b8e299c41e878c81573ad47c986d3015504262e9848a81f31b4c07440f385720a0c0b8827881e3202c5bc40b788920ff2055cf1901d1002e005856301e201c44eb803301562de4005830f006a02da078cb7716f2002c4e68897027102ae005856316f201c4055865117be002c01982db016d035e5bb8a4914fa2c8c18e80f311ce227c3e4873d033e10a43d540b796ee292411081390e42261c3fb80fd022a2a0444b883f05620a1c0be89ad14ca243c48d802b02f2113c1328b3d07b60e5c04d8a9503a209ea055cb7900162ddc4e688970271019e4f2873d10ad01267158d17021603c41998d2c806b138c0a94031888a17cc212805080172de40388b730c62002c2dd816d031a0d3c0f7805d035629c437483b1016e083c40581a501ad002e038800b16e62ddc443868b0e4229244c382c9134e0124038800b16ee261c4d3872110be299452487c3006a00c40338987134a1c8415887ff02ae2c8c53e81a311aa05f40ac4067813a2dca01ac07100162ddc5b9863113ae00d404e404980ce1d8c2d089130dc61da412e804900020d040554035930e2694390885f14ca29243e182b110161ffc0ab8b2314fa235425e87e7167200ac4a1817d00960654092403189c60a5a005cb7300e218c400585bb02da06341a781ef035629c437483b1016e083c40581a514dd002e0388b7316ee221c3908a4909b60b2451989a702821c845bb8a491466217c00589130dc62cd4280815107b6126c098838d13ea247c3e0822f117619ec0cf817b10d9002e3908b7700e2292451989a709b63b2416488871a5a3d0c0b08d17020236cc07c800b084a128c5b986311c023c0c7c98deb047a0e644708df3094e382414484d506e600d4328800105d6191c32681811f6a00c415b868b02760c3475a85ad124215e42f981831e1a1b4c430845b1a82052408486ea806b3c0c5bb84db1a2e04046d980f9001637ac6f984a7051213541b98e011c122dcc1cc8ec91e8605842518f931c561b9431b85f3035e01c45bb84db16e608f43908a491466269c164885f0c62192c2d88645032a1ffc2fd8035053202942e982af031e1d3c18186050e760c3455b832c835f3ed434586d31e1a154c2a682ad018e3c64791414180661d8c2d089130dc61da4280804913520f9421580a50282097400087da834b275c14e41838aa6153415680c71e323c8a0b0c0710baa17940b08071005a1ffc5bb8a7d02ae1c840d1817d0e160ac45a0815882c300cc0bb85a1090614420accb39020904661c1898a80e32de40388b6f110e056401982c316f61c843dc8a6706a6290c5288b770c3e2dcc49f811916f21c840388b6f16f6299c198411982322d0459c867d14fa1ffc1fc8621020a08dc13b81af02f901c63ff815900662dec53e8b790e420ac40d181a500e204645a0810502fa194c5bb82c316e60584345880b03062dcc11b83af0b62206c09d41838ffe2de45bd880b02b200cc161868b00e2194c08c8b4116ee2dcc0b08a7d034a1c8415884ef005605f40ca881b079e16c426787e10a6a0382082c7ff005626aa038cb7b02ae2de4345815900660b0c390833114fa06940d188a3114a1ffc0c18b7300e206044568a3309562ddc11f830f020a06be1d78190834b2dec58b8b3909f506666d98d171b42077413f8d2d098624fc359840b0f19060e5668182831307dc0f9894483072ba42a8416996de2dcc052883b00fa0b3a0accb7b16f205a45bb82ed114e22443bc8b77164e1b8c524895d02b227cc4e5416982d2073a0c0c01905bd05ce0db818a82b7160c2aa4159912a0f444fc895c820b08dc31083870b4206dc4fe817704ee17140a682ff0cee273c082413b82762a120abc721114a06920aac2030201054e1d7829680a33af476889eb00a1052e2c784cf0e0104be5138615029604ba0a6ca7d03c104be22f83a3025d052e1a68fac81d311140518f0d01d104665bd811909f9051e5bd8a7d09f9049e4c984ca8233315427c411796f6045c17341039a2e04042ee89df1a86) (ReplayFast.packedGroup 6 0x1c402e8b790086016c5ef8055861e01c4309800516de1c541c384d102ee27b42d083870fa601541f54061927601ea02ec00516f2001e3ff8b6f0e260c6c414800680b72ddc0028b6f110e2de2028ca270c2a0144131842d069a01667d6807280a33ed422f40499f6a119201ec455093d00d622a85f280631d540ad400f8ca200d2005c24d13f900265398008800f1c54406875103d90016038800b000a00c45b9823d0f7a18c4003852b08920162002c0710016001c0028031001e00cc3c384d116e618c411e8655009100ae53e872103460d0c15880510209003e0188b73001601c4003800f047a1ef405b8294801f01c40028031001629f40b7814d0f0e2dcc11e86310c261ffc0be872116f209dc158802b001e084c21883871002262a018c071006200f40038034806300c42b1404b81ee079a018c00500662de40188a7d1136014402d403d85760012003c00500e2002c003803d0bd217943de804b16e5016e53e872103461ffc158817d0209012e1fe804a807b002c0028b79007a0fd40e74055822a11a201ec071000e002c3de80050bca17a401e8b7307fa012a028cb1716722c52025c1b70366067201ec00500e200b40198a7d000e002c3de81b7061e2de402587e903ae1a0445989a3115a29a401e404b800a01c42ea85e90bd6002c3de8007036e012c038800b0f7a030c003404b861e021c3b587d2807b069c37a819d029e05ac50d403195da140a003c0050f0e002c0028071005a001c5bc8721006629f43ff817d056200ac45188a5115a15b42ed85eb05761a2c5b985e5030a175413b800f04260e1c09f80e080571c840d188db09de250449982ef0055003e45188a5066222b41b0856d00c1001e4058b78800b002c0e7800b00e20014003800f16e61344195400f8ac6001407681b700e2002c392820d000e1ef4309830f0e4e112416587d70cbe003c3c5836d05b21c8431680310a6214bc15c861910dd00c604f8088800b001c00580711a2e0ad4715800501da3b2421287ff1e861c8412e85631312275c1c58b73111a0a940268941126601545bc84ed020e3ed44558da114660d8c0be8eb510a220e413e8a4900d636cc6e383c103d61d9c782827f08c2177c505837300610016005800700e2275c3ff804b16f21a2c07684251d92111c22487210c2637ac7158059000a3ed43ff8e2b1a2e0ad40658b790d163ad41a285df1e323d0c39080cf0a0a20a44068da1102228c4519898706c6280c487875104fa34b45328f0515d2350c6f9848d06320dcc0358285027a282c2f78050800b2dcc0028277123a2504499803c80b319e440f404b8016001c038861313ae1c9a024c3870c1a168422181b70595009e44687de800f01c4013800b17be01240034043910a1f6443b8042800f001c5b985628087299c4a387150dee28cc3ef86b3066a1c42013c00700e2002c21e8b73004e1a2c12e87211466275c255804300e21c84003843d16e6002c076825d004e1ffc48e8989111a244c2e489d70d1618c456b83c5030a01540ca881b00960682021c76d08920e1c30680430b42110c17f4055867a280c42687b08087168432b81f304b1009e0388007087a2dcc31887ff14b2244c00580ed0d1609743908a3313ae1724255802701da1094715800700e210f468b82b51b4209f41e08767141607ac26a8ec916e6002c5bc868b1d6a248442e872104ba28cc5248f050ffe0e2c4998941122617244eb83631e861ef452c8d2d0c6238047c980431b6609fc0818e0907e21b4c3b685e31462061478c8055032a206c0d080a5067e0a6c165807d00b209b202acfb5140603a4574806a804f0e14306838709a21db42d08763100206845178a31088605a414e852706c20b2c290802680872dcc318816d031a16ec02e885114e21a740ca8a02800f01c400589d7000e010c5b98049836e02042f181b30595010e078807113ae001c5b9863111c21ffc3908b79000a245441682b7123a24cc4a0868b1c5600cc6f5800b007a06542bf881b03120a8201ec07113ae2dcc3188ad7084a345c15a80cf011a032c505828909aa3b2475a892110ba0e64700800b0c26010c47082b716e6292403381250592269c00e83810e6227242a5845d0079010e7828043134e0152021cfb51d6a3d0c7c98d1714060d8c57488511e3201ac0808df31c121b9407c403d89da058a002c4251a2e0ad46f580cf011a032c7158a0b05121354764868b1d6a248442e8f4300e2275c5b9863111c2380400586130066368403282771a5a00143698453014600f4390807116e618c4470800b1492261c09282c9134e00741c080bd0e6100f67828f0d015a1534156803d1f6a065440d81a0807b002c0388f931a2e04bc02180b9147226f414281d2800f01c45bc80490ca2001c01987e900161ef40db8613061e2b5c4eb8721122a00f40638681067a280c34c87b1107a2a444174055870e16844e7898a80870e1c2d0898a807b268c4d289390e422072003c7ff001601c4309804901e206dc78c830f0c9a191c32887bd13ae2de40198f9305ee0bac390897902163c14063803d0892178c2e982cb0242107c0d98006807b01c4005861313ae1ef418781b70e42031c019810b1e3201e43908001001601c430989d7061e03cc3de80330b76017420f803d034e023c04389e104e605e40378139115a)) (q (ReplayFast.packedGroup 6 0xbd2025c02d006e00145bc801300ae012c0358113134e069c18e80a516e5005652d8770802700b401b8245004a1fd459180050622183c00a801309be07d452380a100ea269c5b98249056e02945258167013213fc2404015805a29f401b80b316de0914012800500b60c443078015010e168c5f585970fa214242258ac30e1229ec3e980b116e6092415182a9056e018c25c84b7066e2062043c02d006e091401280150fea2c8c00283110c1e021c52584a90132025424084231506035c5b94087805a00dc12280250fea0014188860f010e269c058809516e62a0c05684230ea5021e53e800501422b0c3c1808703b5005601b800505fe005204cc3890a1a0262012c00506220092059c88716f102ae012866e814b00dc00284b50c1e092415b80a5017e0bf2012c005100a1fa401240a589a21d4c336819d008202ac0b3407d80fa11fa016c0a5005a2dcc49c889b0e421272052c005014a00b45b9887e813f12a4192809e814708f40514073913624e447e405586c20ebc11e807300aa298c5bc402d800a00dc0da80b316de0ee401680bf002a0672016c02d043502ce007872f0ffe121c45a8330806f00dc00240b191661cfa056c60f0002021c25a8249146902ae00084b507d5029618881b9004901fe11c8a5e803f007c00d814700fe13e2051c3cf064a1304148409f84ee0642045c311101d01e6591806500f102261618b78810f0c44285850d06fa1b0c53c819c81072ddc16581c2810322ac3654057802a086402b407f8c4a157203ec0e5069501ee5b987cb074a156a03cc89b024501de5088b7300ee139c16a4043808605d4275407594fa239c050407396e618c4470406796f601941d44047808e0012032cb4316f100e675a84250072177a02bc3110fae0092028c0cd097d013649c849c80930004361808a802b183c00a4043816a02ea01bc68b00670004088803716ed00c65258232804f21ec21d400196f201cc0138049000221941e38043151623cc45687e2800301cc0248639086e009c35584af0066295c01881b7164e00044478b7306821c5c2a487e100ae094403285b90b5a2fbc033806f0316029c169886910761484159813701ea0eaa024c049008a01cc0138a57164e223c38b87e10cd2152415b8721090604544b140498ac62dca019c5a1004e01cc52b803100ea2c9c000888f0bc224440218b730066152438b80490fc218e415b805700a201344d384810dc614ea024c0270bc201cc52b8b270002011444785490e2e1f8402485f70f3d012615b8a5701c206842de83830092258a02bc6390d560adc17688911512288435080610592084c215404390ca0f1c02186b080632dbc013807311da01142d0811116f22dbc49f872f164e19042ff88df00ae269c4d183ed0dc61e6448c803080eb223c007811680e72ddc09381108093223c50a88f90091013626886310fc212a45bb8b990ace16a42a484dd034201341f280678a920d0426880cd080a100405384dd00ce0bfa038c63109a21f842c5804c80df02fc1be8808800f3e4c1a6800680d7044c52483a6806704444c983dd03cd009e019872f16f2299c01380df146d017625b822a806701745b78b7b0066158c5b9406787d6059a02ec05d062e2ddc02e872f00ce26944d186f316f1019e5188a6716f101965b781b70a920d04066863109a2291c22b804d0ec60b44211805310760364543405d80ca269c4c9899d16ee2dec02e8b6f0a921d8c15b872100c229244714065930e2dda030c0450b4202541c1830680bb2dcc2b1405b895e167c323807480a3264c51d862300a1016609a804108461b2202ac195085501463f48add09a22b142de804d8fc20382024c68705f61cd4021c737041500f62a9861b095900de12e8986806b292451b403384a21db43de844902e5002601a86c70079001e4aa80ff009201640414005800a2dbc0388009006e19443898033000e2dcc1b28595008601c40048037000a2dbc32886ba8087145c0218b790ba60ed40de81c914ce187c03f83270161010e0da8518806f00cc038800909c6001c5b9800516de1c544eb804d102204ac0a94033800a2dbc5bb888716f100265bc8009000a2dbc53387c9134a009e53387150eea0c5c01340098ffe002468b82b5000a2dbc3a18d2b02aa0f040038767071e38046f5819716e60e64483828900663e4c443868b06b63c1475a8ec909aa10944908579006e00145b7888716ee01c40038b73047a015201bce2b06661b946d086d1050a074c01b402b9426283c3e289dc801300145b780090066237c38a88b9134629f43ff817d005500de7a1868b110e3ad44de8f0508ce02e402e80ad0a9a0ab40284007800e01c401b802d09c60aec0a94037800a2dbc38a800716f21bdc36f8b4311be299c45c8a511166268c4a3835d00120d643a6835503fa1afc0ec81650f9a14b446988b1033600cc0be86e6800f01c4021803709c6054c002800716f100de01b8b79000a2dbc0308b6f14ce016a030c033053d017678c803c80b724ec172806100da29fc40a40378ac60174038805b0f7a010c3098245061e1c9c22487d7006d01765bc800516de1c4c533831b00ba226444b88ad14610176533871306d21d4451b40378b42183c0bb80b3006e1f4c08c81a080b72ddc0028b6f110e2de2021c0430066158a021c00516de) (q (ReplayFast.packedGroup 6 0x7c010801b134626944ce8005001a2de400f801700062dcc3ff808b002a20a2010c0090036268c4d2899d000a00dc0068b79003e005c0018b73102a1ffc0458993134e183c0d08a6f012a16f42d18509140e1bd40a78829048a09ca00ac03702ea008c5b988150c1e091403882730582026c3df801516e5007e0068b79110e2dba005c04108dd000e01b80050016000a00dc00d130d005e00b89a7130d005e38e8a150846010400e801b003219b431c82c90855002600c80210e4204cc003803700c2221c4c38a490012268c4d28a3716e6299400b87ff10520a1c000800f0272246c3ad890f150200ac5224017804200643908133000e00dc03088870012261c4d18b73134a205402280511399003600689930995005649c810e80272ddc11482cb007e0672006cb7702220012005c00b1326005a005c00b16ee2924519400b8016261c25489a713260814022400b800e12a404b861300fa111c224838108f203ac07780dd00160d8430c84c907ce00ec29b819c8017001c25480970c260e0423c80dd01de03ac03e8449088e005400384a9012e184c1c0847901ba03bc075807d0892111c00589a713260f9c01d85370339002e2de80070952025c309838108f203bc00685bd000e184c3ff85b10015003600687ff00250056209841b005214dc0ce4013958a280c4558a0c801b15842ba89fa8017020456240098ffe001c01b83cf16de08f4307800b131a01fc193831106520c840d08901105a250c06080e70192038c3ca80070b4a0bfc0088a150cd9000e11e860f000601344c68008801708f432140098ba60682003c005000e002411f800b16ee011c354400b80a6002600387ff000a00245b98005000e011c0bb865d0afa2ddc18480171142001c02381a902ee15f45bb830900de002c0d04009808a1ffc0218063035a16842914007803e001c0888004800f2ddc0298f0316ee007c0198015004a0e646d98deb03e201d421280051d9200e475a87ff1e86194c7c18007003e00cc0bb8005002e0094192806b046e002c0d08a830c4a253438b84ed0fc1001e715802d00c612347008a0b032e2484372863f0da2276c004803d109e1534003400b80161684234837d002600340d3804901fa26ca009c00b0316013c0094025800a01143ff8b7300ae0c2c0218063004e2ddc21a84f909da189401885a1004a0df43eb8522804f02240e7401f9326187200ac0151326187200ac01f002a1ffc002806716e606d40298033054e0c940228091075e01bc0bb892f090e09c411d8b6f0c4a0afc4af87e311ad007e5bb81110009005603b8b7706122de42518f031e86019c029803316e60e646d98deb03e202347008f9300ea10940028ec900723ad41d787ff0ca63e0c00b834d1e3228ac427801516e606e411b806502961b7432782eb0c9201e4013801e802b38ac0168a0b032e2484372863f0da21adc4ed854d002a036a03cc0450b2a0f642f681a080cf019c55d898680ef0014345811080eb2de44ce823080e7292c21b4061808a0c945bb8011012e12a41148498807f092c04280c9011e184c03e803e802f107403040118022005c0414013808a004a028c31100a10006000809280e30004384406f800212d2035c0010d490196000861680631684018400180020012019c0330009018e0398b7a80af01945bd404980922dea029c15716f5000e001809c809b000c299404b80060db2021c68316f500c64928b7a805f000c2b2402d892234b42638312802b00545bc4025800a00041218588802b3c6425189d480270bfc3eb80d0800700dc002800316ee0dec2f886a880071c8400189a7130d000e021802509a2000c0598b6f005a0014009899d0062012c029840f0ada2c2453e849d06a201344a185a316e615a435180a716f2016401780c50029014e0258005002600c4001805311360132029cb73061201c2025c003006e00140254013804a134400180b316de00dc30780050ffe01cc5b982490026028c1c1854513d9012e025889b0099012e5b9823d125d010e26880370c1e001412486a700f22dca012c361107d004e00c801d0855000e031806b005a001401b860f01662dbc5bc80130096168c031805709a20914021802500de2b4456d80cd06222b04055867f15da01d4001842300a60804094812d082602a41ca8b7316f201940f4839d0676283c03d407589a2001401b8311048a01a2037c133026a0352031c0370c1e091400280b316f2004c02b804b155e018c2d18add134e0254188806f000a2b742d189a7012a2dbc0bc8175056e0684020866d149601d45578b791166043418e88ac80eb2dcc26e82c90e4101be0c9870904e6026c0378005006e0c443078a7b0e1209140598b6f16f2004c02b804b0b462b744d3809500b62a0c05284dd0546129425c80d280df2dcc03288e711662c640378b730b46183c507857700ee1344347826680df01bc0d084d1008501be02084230cda1204525840c80c7001418884b50fa62dcc0bc88b3063a0434456404b806e183c122804b000a03ec0bb404b806e0914002860f009602440bf404b805a00dc0598b6f004a012c56189a70882112c0028b790026015c0c3860f09a21a3c15b858714dd005615b860f000a01bc336875300820052025cb7915fe2c2402580050952292c5458a89022629a428986db0d6a) (ReplayFast.packedGroup 4 0xe42001c5bc800916de221c0048b6f0e2a00245b7800300122dbc0028b77006e000449f800b012e16443098b7914ce00345b986f70d2e082402f800f10f6189c316815d0a0e1f2c1ca855b06ae02bc39d400f96f200240068b7316de2ddc00084e314ce012c3288014801b00145bb800c80170ebc0004009800a00041dc80110012003c0054011806e2ddc008801280171c8401a89871052002a009c4a9002500265bc8008801f003c0004015905228c2006c0010d160ebc01b8613013d002e005805516e5002e0008721000d000e11f824507f100064eb80050016000409a801e800300dc0018005002a0c442688069002a002c00c8001003a005c26886a7001a2924010801b146e0d8421589a71465006e00287410aae0e242d34001800600dc005800509a2183c00d801500b62de40068a1702ee000427580fb00b215042a1822700ba0732010c80b16f1007e01b84d1002a0014001831100d1007600e803709a200540028003062201a200bc015039d002e5bc800d110e2dba001c00d16f200143ff8003002a2de401b800d000a134400f8721002e01a2001cb6f076e299c0e4806d0e5e01cc51889a7134612145b9800b0005007e002832480370914326862d005d0056390800516f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080400000800800020000000000000a00440a0000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080400000800800020000000000000a00440a0000020200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080400000800800020000000000000a00440a0000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 77, 79, 86, 90, 101, 103, 157, 175, 187, 210, 219, 230, 235, 250] 0x4000840080400000800800020000000000000a00440a0000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)

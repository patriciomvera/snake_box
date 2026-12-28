import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021f43d86d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x340580a012223846010) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622bc48831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623445883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e470881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xe616c29843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61b43582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45a839)) (.fork (leaf 0xc21742681d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439855) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc53827) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1762dc59833)) (.fork (leaf 0xb215c2a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021c436869) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1141d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15e2ac4782f)) (.fork (leaf 0xe615429813) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043f861) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c632c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11b806))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc598a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce18c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b44682d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb615429843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b853) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x13a2444688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1a433827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45282d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1a616c2b853) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c871) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a81d) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa25449815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c6584f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x103145) (leaf 0x79072)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1642a815) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x16e29c4b837)) (.fork (leaf 0xf61742d81b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61dc39853) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x1622bc5388f)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21c434867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x16625449883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1541a815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622b454831)) (.fork (leaf 0x1ae1642b853) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20238460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45d89d)) (.fork (leaf 0x10aa13) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea15429845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d454839)) (.fork (leaf 0xba1542681d) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642b849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c434831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b44682d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de2bc5388f)) (.fork (leaf 0xe616c2b853) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043e879) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ca334628c3)) (.fork (leaf 0x104169) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b839)) (.fork (leaf 0xc21742d81d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61ac33863) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744d895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x1de2c45782f)) (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2581b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822c4578ad)) (.fork (leaf 0xea1742c855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d42a835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b21642b849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c234448851)) (.fork (leaf 0xf61d439863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xe615c29813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10d1f7)) (.fork (leaf 0x17a2744681d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2681d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1762dc59893)) (.fork (leaf 0xb215c2a849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2444788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0x108a0f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x133836))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b61742d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x16228448889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x1622bc5588f)) (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021f43a86d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21a433829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e22c457831)) (.fork (leaf 0xb215c29817) (leaf 0x11a804))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d633c6588b)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1131c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1742a84d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f899) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x101163) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de2fc578a7)) (.fork (leaf 0xb615c29843) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043f841) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x102169) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b2354698c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xb215422815) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be2844f897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722dc59897)) (.fork (leaf 0x1b21642b819) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x14227448821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc3583b) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x1de2c45788f)) (.fork (leaf 0xe616c2a853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21e434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16e2d4598a3)) (.fork (leaf 0xae14c23817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15429815) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0xf61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10613f) (leaf 0x10ea1b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc217c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d459835)) (.fork (leaf 0xf21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45288d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x10c145) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45582d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822c457891)) (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f81f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39857) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a224446889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10117b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xae15429813) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1622b448831)) (.fork (leaf 0xb215c23817) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3ac678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa15429845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742681d) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c428831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c440871)) (.fork (leaf 0x1da2c45682d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de2bc5382f)) (.fork (leaf 0xb615c29813) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x102145) (leaf 0x73066)) (.fork (leaf 0x14227c4e899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19226444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1be2844f88f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61742d853) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x14224446889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae35469853)) (.fork (leaf 0xf61dc39863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x15629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de2bc5588f)) (.fork (leaf 0xe615429843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043f879) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2644a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346584d)) (.fork (leaf 0x1de1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x106a0b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x13224444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d42a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744681d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f22e45b839)) (.fork (leaf 0xfa1742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e2444788b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12c828))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1622b45288d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e22c457891)) (.fork (leaf 0x1aa15422815) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846e8a1)) (.fork (leaf 0x15623445883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2d853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1a22c448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2844e895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3a1e5c2e1176a0b721e4cbf10ea10f16364868c878716a41e0c2310b310efe2d48598876320b44188b64838b3f6c0e28fdc875f19ac1d343a98e922ffc3a543a791e61b343a443a3962a2d921c1c86510c606421c0c24505b90dfe3db8aa486fb2d444428c1f11010dee3678a2f13f50de6471837784720b7a1bacb4f0fea30343f94373931e06421afc3dd17960f621aec79716a90d6e18e82e686b30e341c3818e86af05f427a435583361e2c3de8782869f08ac173434985ce2ef4170434788c211740c94345899e0d0e2df8592867b271c19e43418842108c0c7433f82da26a419ec9cb03290cee5a885bf014e0a1a19cc4cf16ad04b6096812f03250cde2e08592866b164c199c41d0836063a198cb5105222e94146416d934a05b44d4432f8822103c0c7432d87c60fa40c943279ffa4032125c24b1cad0c4e1258e54861f092c72943098496394217fc24b1c9d07560ea8d6a85fb07546b442f383aa359a169c1d51ac90b3e0ea8d6283bf077c6ae42c583be356a161c1df1ab10aee0ef8d56854f077c6aa41e183c234fa152c1e11a790a8e0f08d3a8543078469c429f83c234da144c00b1a5d09fe0fe8cdc84fb07f466d427b83fa336213cc1fd19ad09de0ee8cba83c7078c655427583c632a20f2c1e5193907fe0f28c9a83b332340ff81d918fd09a60ff8c7a83072d2c0c140b1969602c202ecb4b00b9098648e8b5484bf209c5fa882484bb105c0c742598a96095e1b783d484a31d9c3b48b648497392c0008e4c848f02340414233949e29440c8421d969e1fec5f787f883eb32cc3508cb4815f1acc0578b5083c334cc0cd8d3483bf35446a9817f8f422d440bf8b5683b735045cf8d4283af35b46b781b383661ee45a741d59abe06a46b041c99a42347c5cc8cf68217042c685400b8016346c68581cd001607dc0fe8d1b0392333466e8cef001607f40ee8d1b039234746818d0519ee33ac66d821d199507366708b9519c507266858cc317163312005c23303aa07f466f81f719a207d466081e3196207840e681d703b6077c0e4800b20164024620400b8016313a0e4c1c918b9077e0ef8c6683b7076c63a41d783ae32120e6c1cd192907860f08ca283ab07f40fb81dd03c607946798cf519c633746668ccf198a32f46558c9d048e07640ea8c7d18fe31e4636814318d5091e646873d191108ce0fe81f703ba341c6848cf7041a33bc66e8ccf043b32ec6598b831969083667b8ce11722338a0ffc1ff18d2065c63541ff83aa31b20feccd3033a33520fbc1dd03ea32fa0eec1f703fa07740ec81d5191e32446448c7d18fe31e4636813f18d507f60f28c9e83ef078c65641f583ea07940f08ca083eb078c65741e5992e000c64c41e3994a066465341e1839a077464941cd83ae073464141d783b6075c63941db83be076c63241df83be07848049007187d07860058c4c83bf072462d41dd839a076464041cd83ae073463841d783b6075c63141db83b607748039005187907760058c4a83b7072462c41d9839a075463741cd83ae073463041d783ae07648029003187507660058c4883af072462b41d5839a317c0ea81d720023ffc61b41d7801631120eac1c918a507360e681d52006400461c41d58016311a0e6cc5503932d2c628400b968e310a004c00917da002a0e3c00917d6002a0e2c00917d2002a0dfc00917ce002a0dcc00917be002a003c009178a002a002c00516ea001a0d4c00516e6001a0cec00516e2001a001c00516de001a000c00116da000a0cdc00116d6000a0ccc00116d2000a0cbc00116ce000a0cacb4d16922d820c9cb4b168e2d7a0c8cb49169a2d720c7cb4716962d6a0c6cb310015062e597800a830f2c9400541819256001a0b6c929000d05ae481800a82d31eb400341638f52001a0acc7a3000d055e362800682ab1afc00341538d7a001a0a8c6b9000d053e35b8006829b1ad4003414b8cfa001a0a4c679000d051e33b8006828b18fc00141438c7a000a09fc63b000504f60038639000904ee0038637000904e60038635000904d60038633000904ce0038631000904c6003862f00090496001862d0001046e001862b0001045e00186290001043e00186270001041e00186250001041600186230001040e0048613001504060048611001503fe004860f001503f6004860d001503ee304800881f3174c00440f78ba20022078c383000903961c0800481c30dfc00240cb86fa0012064c37b0009031e1bc8004818b0ddc00240c386ea0012060c347000102fe1a28000817b0cfc00040bb8666002205cc19d000902de0cd8004816b0664002409d832e001204cc1950009024e0c98004811306440024081831e001203fc18d000901f60c5800480f7054c000407782a2000203ac14f000101ce0a5800080e30324002406f818a0012036c0c3000901ae060800480d302fc0024067817a0012032c0bb0009017e040800080b301f4000404180f6000201ac077000900ce0388004806301b4002402f80d60012016c067000900ae0198000805300bc0004027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x39c2169c5691cfd0b0e7438e8c85770aec16183711cdd0b0e2b48e7c85773a1c745424b84960aec2e98e3a857715c472442a186260a842e98e38854315c47234279861e09e42e98e3684f315c47224275861209d42e98e3484eb15c4721426984d20bcc06a8d49058509a60eb8d7483ff07fc16982bb0542351a0ffc1d71ae507d613c855f03ea09d40ff82690ae9074679a8a111e65073e0e781d1016a11e217ac2f105de0bd42a88b4e88cf119c5a843358b7a0cd2257c199014e12ba2e6cf0b1e1a104c2e6463b8332022c04145c596ae16f42e246398ab22a822a4cb4f105e152231bc199019a029c0414535832e14d227fcb5715920dbc27f44258336109231ac1990156020a319c199095d11be5a8817108dd056e0cd81b702f2056a1e2c19907890ca618d8328869f0bc41a7463188a62f3422a455d81c606640548407046e1572317c45717121142316c72717f21cb2315c9f9180a28020f6c2df17560b8a0f5cb4f03d62e740f646298b362f6c2cb459d8b3a2ef42cb44f589ea2d5a313c88116a118963fe8b4e8c0b000448941c7838e1812311c19d0d8d060e0bf8182816302bc058434b80020d2a310c19b02b5187e0d487ae8c3b0664041461b832e00da1c2c005070913de27b8b568c3313fc5ab44fd89fa2d5a27dc4fb16ad067e0d4819e83e307c45a7461783d62d3a03cc00300f1079e0f38b4e83df07bc5a7461583361e0a145c28b16a10a361468b50851f0a3c5a8461394e22d52308c7fb169d182e3fa8b4e8bd729cc5aa4507838e2cd2004c009167914065348b5485470664346427b8012182a0f2c5010a0e2d8a06ac2a301aa34a468f875f1a41073667086eb19c503562f5827b1a16073413d8d0b0bd603540f28cfd19ca09e42af81f504ea07fc2ba826918ee2de463c41cd99ee33ec0e681e481ab338406a8ce28c1f08ac306c31705d107a60f48b4e8c13283c36d89f88c0f0e6c1d0818e8c072d5c2e38b5702fa07f2300c8c90d3e1ca22fdcda11066368a2fcc9d113b22d922bac575191509ee13d8d128ac7158c7e845ed8ac63f3a2f5c27b1a2907d60fa8cb68abf157c663432396a202b419182868bcf2a9c55583a28bcb3eac7d6855916ad178e2aa854716c5178675d83eb1d79177e6f988911be9176678589cd1e19175e6f988951be9031e1da80c7076d17564208227032a00140c945d39c620c6c71745d19c02380c6f98df51bce2f046ef45cd93a62d922e5c87f16a1153e2a78b568b8b0dbc27f43b9877a2ddc1dc45b981d617d417445b782f623bc5a845b5871212dc27445af939227145b245ad92e625dc1a1459196a20a5414745878aa6069c29b45838f7a1f140c8431b863623f45a8457f85ee0b7a2bcc2f705be13e6127824d031d0fde358874886bb06c416f4289969e059c18081e884fb19ac33683da84ef1f543eb8190841b13e45ab41fd8aae13820fbc1970c8d07863e887c90321059e0b3835d169d077e4be8979032107765568a4909d9076e22f845b16c5075675d83f71d79042e4fd8c2b13ed002e0ed857903aa077c0f18d4f03c209f413b800b03ba07dc0fe8d2f1a3e34c4670820d0216338c69086f11969042e65d8ccf0216338c690872f1989042e66e8ccb19b633c4681810b1a2d09de13b8ceb0512072467f427d8512072413e8d031a32002c698457983ae35e20edcd8d1b1615e46bd81db1af915e60f18d4b058a0bf4152c1d71aed078e152857904f634640f1827d1a0915e6696827b1a26342c6958d211736347a13dc1e31a0233fc10681e583b2339a0f1c1d904ee33b20ecc27b0af215fc0f181e50aea07622bfc1f5197115e62af8cc88aeb32243368c868ae338f40038e3e8ad339dc0028e788acf3cfc25f8f408acb15945aa8fa1157a3e8a2b2cb4f1f42150c7d145639f9a16ac7e545619fda071c7f7427f9fea00247fb427d84ee33c413f855f03ee333213bc27d0ac207d413b45618abe332a1b8ce6b16ae0dc47344287850e2d4215ccdf3057237d22afccc3015e33122aec08f0105154632787248a9319543fe4545955e2a7a29ac6cb0c9e191a297caad153d14ae7c285051f0d14865aa8a6f184629c20acc81d02b2208228ecb5108ce146605281928a2b2d440ba846e88273c2c4ed8f0c84bb104c12e429185222d42278c07100da09b2276ca9b182a2a8a275c6e711e61d22274c32d0326013c1af44e3889a030c22944e186de13d226aca45148e0642266c7f7169d132e25e84c980aa0f52263c74d029e13163ac8194898708b4117818e89830594139412d825a064c0218108897305ec14344af845e020a255c0d701b6063a250c4df09ba063a247c4bf07bd121648d8a0b12f611f657d89a488f726a461189aa829f1d340a7874888f30cb41db447794d62d52237c297051d119e143828d0102118e14c819288930cf4227844793ae27740ca4445953229245aa444384da2e041384439863a10ce0d1834886e726441b94431912e224c5b2442d9b4e36f2215cdf3053a37d2214cbf30ea5109e3c68b5487472c3c1d144258f1a1e0a0dfcfb5037e3eda211c3150701107e78584631e190de64658378883310142cb440d880a1662204cedf1de506e67a581b91e990fbe5638aa4879f3f5c1e743d3899e164a1e8cbd70b3507160e28fe0879f07147ef43cd8b3a2edc2c943c98792)) (q (ReplayFast.packedGroup 6 0x1f9e2fd8d7c8fc32d5c1b787df8a9613d23eec9dd134500e602680390c3507f60fe8b568fb32a0453f81948ab7156c2a68a9c895312a4248443981a210e23e7c0af0d6211423e1c19103c21eea3dec4bf145a115a3ddc6e50cca07da22ec36708ba18ba24cc49909211ee61b784b108ad1ec637086e503211ebe02a803a8f5b290c576403b8076186a0a1c143027e1d223d5c75b0eba2d923d4c7570d4e1d4a3d3c2610f4b1a7c4d247a397f226b2331c1950cc6131a3d0c7570d4e1d3a1e2c6ab07891e660de83cb863a0f2a3cbc1af169d1d8e1b5834a813f1ac41d44085813e02123b0c7630ec22d923c3c82b0f3a209a1f8c3f1032507fe415819483b337cc44c8df4839307640e481fe8f0b3b143c1ce9b1d5d1e066d088451b451dfe7c28a811f0d08666d082191b451df678584731e191dee7b38f788ef322740ca47779b4221046d147759b923742223c36f0b7a115a0abcdf3113a37d20a8cf0b088e3c320a6c151029a26a20a9c15702a626a20aac9ad02aa2692121c2410486063a3b9c235046e063a17dcda11072368a176c2fb05da2d8a3b8c82b158e207a3b7cf031e310216042861c8edb39641308e5a80ef015c03b41498c160524308476b8b062a6a21cc2f708711da644681948ecf0c7c5b147658f621ed40c845eb9ba2379a0b1c47702c617aa3a5c2dd17520b8a354c7570d521d3a39ec5a90b291cd648d8b0b13491cc650e86590e5f1a7c46c87248e5b1edc3e9857f169d1c9e176830b05c51c4646587108d371d5c34d87288e3714f402383b48e330a2c5d0828c8e07064438181f68e2b091435e4713918e1c463d988c08e171a9c3ab87548e0b19440fb429196a20a5c0b882908e071f2c3e381908e0302bc05687488dff0c5417446538ca607da261c18f09861bda26dc4db16ad1bf618d80af0e911be652183cd0b7a2d5a20bc16102f2188206cc41701b218ca37bc16103421882378c7cd158e2a62371cb510532029414546578d2e2c2c48d86568dbf1a743ab87288303184c0c084768d93231c363c7c111811af606f86bc8d8b2d3c10a804503d50a465a8828f171a0a42192c7c1155e2a92188c311064a2d8a06ec351069501de01d80dd034a186a03ac07700ea164a361c8c1048a23c45a846c189b2135c0c74211842208540c946bf81d612cc24846bd862a0bdc0d182e88c6702ac04586328ce72d3c180816103d119be48f86048cbb3c6478d841f1dfe3b8c775465794162692326cb570b8e05ec27a464b9eca3dda184cf5b1e6e0c22323cf111e4519167738f008c873b9c77d46419d823b5a2b8ce971d5515a62b885688c7f37e4707463d9bf238522ffc5611bc517f66e68de28bab37346f442cf859e36f20ebc1d71b31174e6c08d9886e3075c6c942ff9b02364a15dc2750cae3c4a13ac2750c9a3bf213ac2750c963ba213ac2750c8e3b6213ac2750c8a3b0a13ac2750ba63ab213ac37104ea0aec17f8e6086e30dc474c42758b9e09d43218e268b9f15d43208e108aeb159431f8dfa8acb158431e8de48ac315842ba8dce8ac30b3c2b28dbe859f0a9c1678da8854f075c1538d94848f0664009832f048d075e14f81d71b0500de007800d032e01541ac80368107066406b808d0486020a2afc839043e17520c4c5cf031102ce2e780b280c317fc03045138bfa144a0ecc1d90ce507fe0ec8d0f03fe1584693429f83b20a7c2af8d108ac719742b141bf837e19ba35dc65d0cdd1ae67c18f928d6f3e047c946b59f063e42359cf811f211ab67b08f708d4b3d847b746a39e5e0c4a34ccf091e3d1a467838f1e8d1f3c2478e468d9e0e3c72345cedf1de91a2675b8ecc8d0f3ae476646859d723b3a341c2f31d45092e70d824a8d033874125467f9be2381233ecdef1c0919ee6f88e068cf337146ec46779b8e376a005c00b1b6919d60058db28ce7343c14f41d98ce60764674467399ca33f213fcfe504fd0bf67f1827e858b3f947f442a59fc63fa206ac0d51b3909a606a8d9a801703540058d9e83c709a46c240d58ce60a9417e82c501aa078c6a6467384d23622338c2691b0d09fe7f3827e838b3f640e245639f92158a337cfc70ac517b67e285ec8cbf3f0c2f641bf9f3e06fa32ecf9d037d15467cd85508acf3e642a844799f2e11e2189cf3d06250c3e79d830e83733ce40dc85671e8906e60dc8f508caf3be4326cee50c973b54323cebf0c8b3aa42e9c3711d290bce73382f285a7399416942c39cc60b0a2b4ce5f05750dc617f85d30ad239741b88e6c8ad315a473d45d39d0e3a22125ce2d04950a8671582a084f338a413c45719c4a09d217fc64305fe15c471185d31c6515c62b88e408c873834320cdf70c7f378431ecdcb0aeb36ec2b2cda5059f3644153c1d71afd0a7e69281fe83af15840eb82cf054e3514691829e83af075c6b845619a1a157e6728cf883eb31e40fa432798ee07d213fc32704fe15847f9427f84fe3fea193c3270abe15847f8455f84fe3fe20dfc1bf1f6615947d441bf837e3ef22a8c5511f6215947d34551837e3eea23cc4791f5e15947d24479837e3ee2189c3130ace3d22189c1b91ea90c3e18785671e8d0c3e0dc8f5286130c242b38f42861306e47a742f385e60c241b88e74861315a474142f39d0e3a42169c2d305e60dc473942f38ad23a02169ce871d1d0b0e16182d306e2) (q (ReplayFast.packedGroup 6 0xba2314c5ab15f618a2356c1bd101d1a9668581cd039107460e886ac86270c4c35642c386261a9213cc279058509a61348dae910703546d846ad91061ab24c0c8831ed90bce0dc8f111e510b4e169876d05e63a924bbc2d31d4122161698e9e837306e4442430f9e5a0c3a4a5c0ed1295238e2ac8b56860b0c144718b4e929f13544a7494d802a2532302c11b0c09243e178877305c521de366887691bf17dc17880df037a1bfa37cc4db0df10cc65a885c7014a0cc40388450911312c425f896c8f6b105448746538f6a194a2a4c1330a911ebe06787ae8f2f2d5c1b7855909e91cb646488df11b21e5c17047158f9a1cb220bc5f50e2906860d08416848f0034123403b80a600ea207c4d7081d0e461c884d1111112e633284b8919f3e147c3852b119d174e33885d292db283c36789fc9287250c5a846278c4e2d424afc4d109a6063a4aec8ef10be1c424adc4cf16ad2566795830e92ab19ac40e495380ae186a4a8c541038d253e0c881e10f3e212c4a3494d8d821d8a4a5c0ef031d25265a7864f0c15251e3c7861490d3199443446cb8cca1b2a4a2c5f50b31250e18b8330928317d4483491192222d5249fc4b7092124f607180e7031d24ee26a84ec9273074435241a586de2d5a01dc0cf034a00ea49bc2a7059e10b410c8d8e926b2f6c4924933880a3b8a498cf15125f221479381b88e3329dc7c3406f8e322d42036c06d00e209ba034c06900de09ba496c02100322d4418b846692571ca45f7872a83ff20bc0ff49298f82232c41688c0924f23c4460482d90ba216c0c8416982d2065235ccf631ece3dfc35c86bb038a1fe41e7865f105a159a492c97f141e27e2491ca2f13ed248658285068c0b135448b86048c8f3aec5e98ebc8613191c18444f181c213c40c9491f8b2a2f642cd491d945e1d2247fca2f141e280a0f7cb4f03e22dec0f748fd91fe27da36ec6dd19c60724685883701a233dc14f46938daa1a4c42688fc922b06ac0d7818e9227078454c49118f2a2abc23b490f92fe1822486c0e1032501ae135806b04e1242e5a88ddd0bbe24266f38dfc920f280460189f6920b2c043d24463852e118a481c40b09fb16a42cf40c589ea031427e490190561e7441245af95822b142d746298b7e08c431448ff930a26240c848fd93121abc15148f79be637d42eb889f16c9103e2078351070e1d8a1cbc1c3001a0e5c01e88e68ba3380c2e88ddd1bcd23d61c5825891db0b945c782dc91d30f6c5e483d8902325ec40848e7831e12ac30d46698cd2236e3da88d38c9e07da0ecc1d902ae0652467c50b16c523364bd88c3941e27e225cc7b50a6908965a885c709710886110822516c522fe06680cf031d22f64418f6a91770dbc31748b98d3a06522a6cb570a9a13d245bc50d16ad22d637786ed032122ce42f8b1715d922be34a8917032122b62298bc908a122ae4658161169d22a6464869f0e4922965a7853d1139228e3ec800303252286001846d0325227602381e882f305e427a489793ae065244acb51051e2e1c145489382c20c0413543f587ea2d8a113c245066d087e6d08da3043e089c0c94751897a02b422644c58eae1312049c1e90126185a3a6c74d17f61d42447ca1513f50266135809904dd2236335874c82bf057c0b786209113100c1b680dc8f4703c40c9460b969e1e54557860a8e2723cc38946a38da21ca223aca11097e11d4500465b835206522f2c7a3134d158e2f2856283a3074435143098cb6074418444798bca11e20dcc1d1037119c619386708ad31db42b442c38eda0b0a2bac32703ea15d470a42d38eda0b4a341c76d0d0509a6193826883c70c9c0f141d783ea0c9c0eb40d5864e03522ffc32703ea17fa2b2c32703ea159213ac1f50eda0c9c13a437183ea0c9c1b845cf864e07d42e7488783ea0c9c2ba8e0e859f0c9c0fa82ce854f0c9c0fa82a6853f0c9c0fa829e83930c9c0fa81c88ac30c9c0fa85611bd119e600586788cef002c33b46bb8bca1aea0dfc5e5037d15462f285508acf17942b346ad8cb61ab2352c65b0d490c3e0e8830e862707447988312910b196c7ae48838cb63d7a440c17b0c4121fe18b834e90fb063c12e887b86da113243bc8c9108921d60db81bb031d21b60be828e90d70b945cb82e68d971b2c3e881f690d31b2c3e8870490cf07040e1818e90c710ac7004861954e2aac5b24549826a198426344cd969e152432a882f0999216625f8a2d10af0dbc226484591e61f344604625969e1894266cc0909991e9650787a4907f37cc15b8df4907b18e45ab438f871e0e540c7483b85e207b21e0c5c1078120de690875f1a3d059e0b3879504e520d62fb89fc90630c54172482d9f1e3dd47bc48299f0a1f647c34823862e0344171481f83ea0c9c15385fb0859206650786d913f1205e1f283e716c520565148a0290270cb41b283de887f098421f86a11349204650589f8901f0c54173480d838a197c1e787f88c4f189c60b85ca900b037c17885f503d91ffe2878b568ffb12fc51783d48fef2ab45514675922e11da005c3270cea1ff46c787fb0fee002a3fec26900151fee10c8d7a8cb73d5c26d8f58864f35040b38d4283eb1fec0fa865b064d1fee5a78327009607d23fccfeb04fd1fde0f180d48dc31b8435582a28feb03440d787ae8fe706c43f5c54b0a6d194e37286650ca5) (ReplayFast.packedGroup 6 0x1ca651789fe828f051c39447859d4e3a4c2f08784916f1f243cf88b68d5f13e42c942a38d5e0a8a545c31d0b710eb61d681ea95070dc45414a89867a1a7423d466f922e19ba39ac69f0e692a1e25f8630833f05940cf44d38cda134a542c77d032611b6785846d1e192a0e21687e7039920564b788148cc71e8433148a19e163c343be88a102a10f1634a83c4950324642624a7993420cfa3eec69d0fb920e641c88410329127e0b0849e856737cc1598df494ef13142a4866117fa1d4a539ca2d140518860b0862094e310541e6473d88161cf20a9c16d02a6065251ec2eb06160b924e0c2eb061a0b923d2c9170f4924de4b78a2913fd197e32f83ce910725bc516896c8ff3017c0c746778cee1fe20e6ca3d039a24da0dcc9c1147a07340dc46b98cee1ae240fca3d039a207a320c9c10c8115d60e68a3d0ae91a2e4e0868a8813270420441d7839a075a2ffc1cd147a17fa2b2c1cd147a159213ac9c1147a0734441827486e307341b845cf839a28f42e74887839a28f444342cf839a28f416742a7839a0a9a0e4c1cd039110b651e842c8ac328f40e685608cf328f433c400b947a002c6e28dda838b19dc0e243cf8cee0f3a537c9c11db529b651e8dc294d728f46e0488b93823b7239aca1d0e691da6445876894d3283c36d89f894cf00fc01b4815941e1b6c40a4a658db6230238dc49d0e35203633b81bf1019298e2158ddc816b2d3c0b281ef016a09c2530c847033a1f6237ecb5102ea2d4414b85150dfa0a2a52fc3cd047a0cca52ecdff1b9217f252cca5901be0b4416d86e914ba16f4492859294bb037c37488cc94b72abc3e08a9a94b3036c06b86c0913b2714557889d169d295e42384f68537171c14d4a55945e27ea529c2af16c529460388a408c7b18f413c4a4f82fe2072526c9c51535292e1da8a49979e0eca520c4bf145a113a51fcaad14862a6a446ca2f1119224647888490d91204625d827a82df282c408862b12fe164a0aec16f02ba1882323c6471d4d19de5ab8fd30b923f522e8ca3d1b8619da15bcded0ba10aa644882a916a10ace15b82b3032528f66db823b1b71218e5a88ddf1bd6218a51dc8bd1ef928e618b893d05c528de3db8aa0946b18fc2b440838156101c0414a33831e12ac19986348cd31b64334445588aa2e3422b4441868e10142204a21862e03ac3a54a1b862e06c417b80d10be60ba2191c5c106450a7e0e6829e9433374c6f38610881b17042064a159416284e0ef862a925b02b44964a0d910a3aca1e1c5c1080a16a42cb8be50785281e0c78a05815611324d3c85110a60642156c32d055a205a4d1c9a31856269a14fc837053d28064a584b113d522be2f288af08f526762fa899c82f32d5c360836f02f1056e360815a933f1f5430a435d85de08e41ae498f8926267a16ec46d13ae0b72382c6d90e0923fe1b785c70ea11db605681f48cb709e46fe8e12864f08e42fa898c8577196c48989910c3507d62268bd5089d06e644181b9064e1db40fa82bb1e5109e644182788ad3220c2b442a191060a82340c8830d01092e441824a8cb7263c30dc6cf11fd0896112824116a10b7632d819281d30c5416e405381d2014c30d49f596ae0dbc2e2808909e927ce11c82f11319071e2d281c692272b1c48949f1897e1ef4033890c80bf016402f844c93df28b4085406788ae019c22649eb892e100424849e985de1bfa4a3c6cd1192230245bca47128d228e11f841d015218ea3fcceeb1e0a1a6449c86b30d7607143fc83cf0cbe159c7c68f7d117a256478c865d0bb3176477b47759c0217442ef8774908f22dc3ff8192904b284424e897b13f114b62cc852d0b2d1bd66d088471b4518462158dfc82d31ffc4514149829205a4308454f8dea1bcc31243f18b4e071a0eacebb1d7a07541f840f5904e2094336854f07a9018603080f493cf00140ca49e590aa1c4a451c8b7114502065a88317051a020414349c796ae1f7c2a588b98112186219fc8b9067d26864e389a0925b0c5c14347df8fbe2d5a035c2ef00d51536050892c85372d5c0be854c852b0a6c14a8b6293c7005c008833293c31f4c3db898d05de2d3a4efcaaf13a127665a8829702ea22524e8c54b1079273e1ef8b7d07b5272e2ab805b07a90d5e5ab855706ad27162a18b55155e2d3a395c72b17de1b7a441ce21060a387a06ac88301aa270c6cb40d581aa36ba4e1cda11b462ec46c749c19da625fc76849bf85de03ac0d8860e89a70d8c22b80e107b9127e11684d311011256017802d03e10d86248849f092a2d8a1a5c36106950d5e5ab85bf06ad06d60da87ae917f22fc123421780b612dc1ea4213842e084c5b142a38d2a0a8a106c013001e2d5c36085bf02f608324decaa318222a624ddcd7d0ba62d3c6d58dad0432363c17f48c383be230a4dcc97f11851bfe11586fe936f23c4366874e8d8f23c436686c6936b1b3446049b3925e3c5478b85d91dee190a4d8cac706fd26be17884ab05bd26ae5a7882b0f221842025c04b03ed23ae475875b0ea5268648c85e49337043c4cd499f89362d8a4cec2f101be0b7a395c69d0eae1caa04fca37013d266e2c18534933337cc1598df4932b12fc47a4993897e28b41a38630931b0b7c5c982e48ed72d5c2de84db03f919fe557876a8cf719fc33d8df31bea37ac6ef8bc11bb9262e178880f8472)))) (q (q (ReplayFast.packedGroup 6 0x1b1a340c10514cd0e5e008800f072d0b4e34082d28497092c16946838d021a0a162c24b0d0507160e282c4854b0714152468b91161a2a4f4c88b1de127964458eee84d309a453640d581aa29b2150ce19054126fe6d68a6a8b9317245ab499b8712280212fc243146503d612f80f492e328b44f840ed972e03b2361c23b0d8508b61168ae28c3725ec30d466f92e219ba191c32316a126561228a1a85370a6c5ab48df8bee26fa45bc6e713c9228e082899a909728bc4ca4605821e181234bc22b11bd18fe4be86968607150418140cf909622da01bc0cf006d033606688a28aeb15d448546379432242a073c1af01cd15a631f8568895f022c31b409b811e12ba043c09b010d248650f89209183068c4f44887910e15a21d6c84911810a3e1438065051d0eae1d583ac94ef37f431e457595ce28621fcc3f908c504d609a8a7684f315d413c4b1b848a0c5c2dc4b158daa1b640c84a299452241a589c2ef04720b92588c22b14412c3e21685d4961324542bc463f8bfe10ac31f4aff8cca207257bc5f515ed2be650786cf14e52bde1228a20937726ec5354a918bea2a42306c9150c19174674d85d08a471f342914ae795ce37f21f8c36f07e12bce31784570f9e12fc1d44af18cc21d4a575c071089d2b660578858817712f405d4a67822e2b62073c0e714cd2ba618e82e895cf177c6ef4ae5922a0b7a56bccf71afa2d3c6858837039918463088b50930326047be4a9189620e245484ad585d60ba254ac245081929c67498ea70bc215c2392c0010af1051e0a387248b6716cc2cb47f78d4a0a7c21c8cf68ba33abc56f40b18162238c53840b18f9a2d542e880b111c6290c3fb40b181622d5c2e888e314e22d3c1778b510b8e1f4c54a84150bea26741e64a95941618aa538c6b916a929be3b982e881f7242c2158dfc816302c447187cd01f5122650589f8816317445a788e3091202c43e981af035629bc5aa44b389662b52537caad06661be45504a059e163c34234c46908e22d8a058c489169e0bbc05882df047102c65ab84890ba202c45024a078b7a29c2502ca0b0dd627e23d7c6a5053e1ebc67b499d8472136426b8a048bb70e7c3fa44898ba2282c2fa862a81f71ae45aa40ef9c2e0a82058cb4f05de08e417280fb016103b624480ed01de1b041e640b18aae12c405844739f0a211c7c342dd88e60b72214c663098a10a2181c5db09360c0a4a6c9db10c11bf64ec86fc90f716f40c7833310f517464718b550ba21f3435c490d94860aea435c03512191e166d58a6a8ba3238c2e887d316aa1ae654e8c33153117462e88239133a283c31545d18c36174232ec25d140d17464448b5706de2d3c2de865d035e06ac199844d0cee02ac5a88b570b7a22241b78b4f0cba06ac0d78333089a19dc05587d311c617442fa8b550df22a622e8cb5711122d3c32e81ab035e0ccc3e98f7519ee0a7c6be85571b1e0bfc4dd8a6b11c62d542e88a43153117462f08e931c1635f40f180d50ba229b46eb867b04961a0c75386891bba37ac3ba8e17054222147598ec911161a2c790836f0b7a019c22b82390aaa151c5a78f951f821ae447184448d7310641e6859d1dc617742d18eef0a1e29bc3c282791c26242c2168da11b46087c1118ad68cef0d644a6465d84722d5c2de888906de2d3c177867716a2213432e85f507120b7c07786c115c6253232eca0f0c55143e7b18ef71e061a6449c8b551dd6197477f89590a1d19de5ab8557111215540588a0f0c55143e7b18677117a3e147c3877f0d72143c195c8a1126102ee20e8ad48167028c239844e816308e42de836f169e0bbc20a85f5071221ac54a844d00ce0b7c140805f01de02c44a680b302c20cac05d4ae382c2220220cc5a908312b862af8da2940b252c16f484d883a281234bc69710992536199894d031d2b7e7628a6e87f30fe414a4add85fe10b256dc06500e222b256cc6d511852b5e2328b62909b2134370487f81a221fa1c2c3e307092b56054844c84db09b45ce826e95a710b46e945ed885a17f223ccf0b1e1a1df416e43cf88f217b41e74ad19d3a3aba16ec9dd05b91a7634e89dd08f5293e527828a959f3bfc566cec514de3baa0a6c757029a1d4a565cb4f05de068c0f74ac98566297600281d8865336846d1821f033a20e205dc98d05ca07bc05d83289217374c6ee890b1bce297228cc45708a60d8c28c4ac395f62bb255fce1304f12af62168dd31bcd021e043861c8f47115c03387a2957702ac31a84e3010e064a55bc36908992ad60568080956333dc68588370bfd203678186990cba24e44ac86b3117a3df47c6856710192aa65a78215006607aa3d5ca310f550176336805c953f16cc2d1859887e3019c196430386060fc254bc78514dd173e2e7856895170bbc11c8a8a879703ac1e54a9585de0c9a549c54b16ad29867c28a611f0d00de01e80369523105424e80df09212a3e06882f10c1d2a365058a0295072d5448d8aad161611da320c5a30b3515c62b886409247037c37589228a3b212c4268190855337cc1548df485230a4428e492d925a2d424d5c6550eb218b239cc73911cb1cdc41046c790be1b1a30ac79f0c2914a65a787b7155e26aa293cb6511ca299219bc415066d0a8e42e82a28a4723bc46045178a52149429185270a2e1fac5ab49b9882a26e24ffcd8f1505) (q (ReplayFast.packedGroup 6 0x254e008895287f70b3c1fd4133827a04ca3b1c9870ec5215642a887691f708fc50e4587958e28da1f6c6cd07d9129e1c58586860f0c1c25348e1909223ea09dc8f114a504c609d81309103252c441424989b2092444043d187a2164a042c41d049e035c04246e193221b8203bc39f00ed0fd647083f4895f08bc25741b5874206d2126c4d704990a8e4ba82a282b7003c0ad4b31966226ea51ec24514792dc600e8019043d2dbe011801f043d113e2e3844e96db1edc2a24b6b808e19ca582ca43169500c61ef803107a902864ec8a1b16a202842da447d84c20d4423e43f187e20dbc1ef4b0396062c145b243118b4e0c4256ec8e3154127fe4ff8adc96d30f745bf83de96cf238428341f1860a232c1714033806607c25b0cb570c322e9427d4b5f8dce2d76517810a96b72abc0238b4e96b3155c02d8b3f13952d4e5a788cb0f66133212cc4b104b1025619682ad012a09b24c4c98914512d3600b8011066617042264b4b955a13b25a4c7850bf626ea56ecd8f169e35ec2fd8adc917322e427a4b47847216a404c46e190ca1b821ffc54b06d60f521a5c34d06950fee2688abe867f0a5c14c833f07f60ffc0c94b4593b2064c1968365139d2d0e4bd896c891f0f8c1b1810b145e123a159c607056524164bd8904911702a4445444181121e8a0fdc353088107e60fd81f907a92d060b082ad04e11d462e08750967f2f3c1eb4b3d8b7a1b042ce443385ee10ca59dc18f06b2254a59cc4db137a30545318b5492a721d44a94b379ba2218c6f68774917f0bdc45f4b13803e0064051834708a52ae6336866b04b1247647c86cf0cd624722bac4b10ac30dbc03344d1853e19c46cb87851ba615842ba827886db2d5c1b684d10535298e5578a9a93b702bc05684ea800f274c23489db000d221e6ef88868caf25f432b461d8c3a1a84507847a943b00341978823811e187210fc21f0bf62d3a216c2f10456208a13cc29f0ce2365c3c282ff085a03ec6e4856504f2298c31e47f38a7a1fca50dc019003600742da472390ce2a3a325c64b1f1505e61c581788b2f16fc2cb4659943a19643914711897a09621f6c8f30e210abe50d83ed055d0c261848a3514e2190a539c96f14e5190618e8640875b23c41d649218dce22420bcc5f302f1226e0558b3290230f8c59b417982f2133c5ab476788121a320bcc6db0ece283c0bc89fa8ecf2d5c30188110d8e2d421facab912410fce34a892a861b226c31142b9893a0d0458942ad87c60fa415642b3836a063a157cdf31bea0ae415982af07e60fd2158c30d0ecd0ab615882ac966f0d8c1ef41498292184a4dac8cb13692cd602883d88a0b142c2828b62959f24bc5678f1495b72b6c0c949f5945e042a15ac193065a01441f042b1856a0ac40c94655899e16c2316c23d034118965ab85bd13e9052e32a862d0296189238cc7191f0920462678a068fc32d5c2de87e082f328bc25f855316ae05e412c45bb8b7620423a4c66d00b61d22599cb510b7e05f4143486d96a216fc436417996ae015c0288a2f0b7a0dbc0bc89f5091e0ccc4b849099ba2242455f45878a7a161a598c5d30bf61e124c5c5f301a2262a597cb570b7a05e2596c05107d223a2248c4b10921262e0de831d13152cae52188b296531b9c52a47939bfa0a822d9c4db1531099e13382550b2d0bf62d185b2826704cc3c982fc888b25e44be827708892c9e3af810880db01b40c94ab19d921a2a4abccf71a162ac441b83fd946a177c1fe45178a2e2d5a48dc91b12ad22965a7830111492c9633281de9647093c071874a9643055c58fc83f1431145e28b8b548ab30f1c1f84517884225e44be81e10a2e156435c427f8eea09fc3bb8784963317d4177899c94bb054478a427f9c02297413f4a2b808e06ac33948fb91de1f3458e400994562c6447d8008849b0e641264a5f85de1dcc4c6427f9c021dd441f8a5e83b3076400182b2838b071413f4b1d91922992549ca0f152504d6099813495c303445704b1381a624fa57fc8f315fd1e3e4bb8eb2861f3c5c18741ad835a1882003c00716c9127e0d6849e88ef1e3c23b4ae983620d745c98b1295271b3c394486f8b562bec48f476984720efa210ca9308411c6e1c9871a85fb21243b4886e854b0a9417e4a5f843e1e12426c5c110990efe20283be92a316f452f833487d719b41f5835e8e7b1cf45f189508b2b2f8c2ca4ae7871224fa571c0e7081e13e2337ca450cdd2b8617b81a315d12a2e0e482fe94db3b244f24a6b882a28ca533c3410685254620583be8ba317447754831834620c2253c5a7094e2542320c4f90b7109be2d4809704dd00ee01d818e8b6316c4320479b861616423c4ca4710b61e243cd899e94a721244a34a338b7a164a04fc66b11f2027a50fc1a3162528060d18a8a936706ac4c645258a4a2802325cf630c95191632289b2901b27a440640fb9b9237442ea80fa8da72d3c18082671149119e7828f18844736841118da287fb37242b28a3514c6221a1fcca2d0dce27f219fc29507fa0fe2156c2ad0556205a050c0a108cd04c609c8131067d0a8e36982a2943737cc6fa82b914a528665708da0940317d444180b093e306ac11648bf922a0d220b4cf8502d23e1a3b1cb170f5910860588af8849b10843b141798026003c0bc415b849a004c0ad488b8026005445f46c79196) (ReplayFast.packedGroup 6 0x17e25f818f145e00ae0158b86804b0b4416d86e9171600942de85931371009601283890dd22332019c9c50a3e13b2012cb8b006a0dbc5aa896d097e0b5c16882bf05960b6c37480251296290c3e688f310aa057c1168b5105ca257420a85bb169e22ac0d0862102fe2554019805f0b9215ac27985cb07be02bc278863080bf1f341b78a330aea0fbc2698192804b2d5401288e30a96290c3e68a98804b16f41b7896d097e0b6c16b8b8b16aa290c08c8031171600d41b784f512da12fc02f8a59004908b611689ff13be2d3a2dbc0350f9a2d54521836f12da12fc55285bd14650fbe0bf85b7103904663e686f1166a0fba012c7fd004a0464104854180ba018407942f98062064a09ec7a30c3104e609e81391071071e17c85dd0a82071a316c4d90c591a1e5078a128d0b1a1434386471d651cd60c78333156d184625e80ad06d22d3217fc29f05fd04ce464869f161604ca12ac1df0e69094e3088abe83eb048c0fa41e984a609540f447079b2e1e12380c4db1536133c5ab43f3941e1b541f9459d956a2d4219bc5f1066d15663b58a9a8a5b25fc20a862a870b008c00e838480df01bc527445188ae114457984bf0e022d42272c30b06322d8a172c23b10be0b92114c22910662d3a24fc49f031d0f1e5ab8557165d0b565638a9c8593043c47c87c3145a2be215eca0f126d0abe56386b8843712e449d41ef9bd638020edc5bd080a167202cca7514f62d92007cb570b520164009800f171905ce26a8a6281831c1c3aa405996ae1cf43688059145e042a02ccb7700162e3c67b829f0ce22d5c5c882390b7a106426b893d1a1620dc0eb8b491bae19ec705873d0b5210142968b5509b61da45a58e93058a3e542f485dd05920af416a8f631dee3c843688f751f823a9c1b785e10d1205cc02c823916ae1cf45c885bd083213940cf84bf0da2042a02ccf8503b613bc2a38557103e374c15b80ef110a3acc764868b101a2a5c55f890b17060a541498059171a0304012835f097e042a0edcb570da2067c25f810a833f0dbc2de805f171105ce5ab836f00160a7c3388d0b106e075c5a48dd70cf63a4c16284db1ec610142de85a90da20fa41568173033e007c4b8810a833f0fa45aa832d108e027405b827103de1e54557852082e70f9c1578b5706de0a7c338883703ae2d240b980ef056e38046e98deb103e2de46ee41739f0a0fa475385e10d122d5c1b78e93106e3bdc7908f75110a3acc764868b101a2a5c55f819f03b60a7c33881d7169205d40b9881f1215076e4b8810a833f0f9c5ab836f09ee0f1c2ac845716de076c5ab85571b1e3e147538ef71eea3a4c2ac85e1055a22143448eb31d921a2c4068a9707f635ec10d819e96f3155c5bc4b9196ae220c39ec239172e1cf24c2c98503c12e3e2d48b5701b6035c5c6c40516790ed655683b487ef23e41fb4b8b89b62d5c5c588e317c21f3454c4b8b92da28bc5c5445380ca01c42294b8b92da2d5c01a836f097e16f402f8b8989b21b040608b87804a0f525c2c3dd07ae238c5bf4955958e25525c1c4ad08b611522e7cdc90856173a5c0ca6b0b7a164c507897f13f925b65ab896d0dd2136426b894b021524b65a885c112590e161a38353070912ee25d8b62941328244fe4b7f87161ae24b6c7cd006a2d5416d82d116ae0dbc4b684b114d6290c1c485bd154a28ce27f879711c62b1c04480310f4610524b6c96d16ad13f62de84fc92db25b44bd897f14652dce2de83d0856b03c415a40dd86d203721dacb5b138a0ed210ac051042a083a552c2db05ae123454c8aa5166b27143f5454d8a9a2d42526c7c114c9292650788a6876b29241da46f78b7e0f420bbc1770ded146e26d851b14992bd61968557166a204a565c023003e2d3c0b28211159526b61f189ac876b27145ad83b4944f238c1ef49d59556234450b8af50a0d22a65608aa715411d3e3ae8a270e9d229e4fd8c2f13f118f64e283b48bff17fc215863c875b1f044da40c1818200ac0c74145941e232445483ad028a1f5450940358dd225bc4534033892a0d7c01a8032914f283c5168a028d471a7c351489b899e2dca154cda31b4237cc6fa82a9114e157a3b2c89b16a118563b2861486472d440bb8322935b0d4c1dd415582aa26b44ea819496fb2d5c2a584cf0b892dae5b58b4e95d317cc5744b7b8042008c1c5832d06ca152c4e743d38b7a0f4a5bcc17d09ed1cc64e58b568e37098438d46598e62236434f8bff0cb12dde06a826903c619c46c787f71af5254e3db89ba924f036c01e8952900b08e440245bb90be249a081c5e90b75040608181010bc616ea192c4d506492dd65a781a7114905265a78b550f2a2abc0c0858302912dce29e838b0fd52d1e04b8b4688bb16f4202845c94df0bbc53749cb897a0dbc4e5418196aa1e5455781809027204c0c9442390ea108a58bc2f10ee60b9a57cc6b102852b0e2168bad10fd25ce58b89728b2b16542cc497392e6290c5614abb86de12f422c480f85de203a32ec5c70cb9294e26785f1140d27fe5ab836f0c9909661ce8258903f0a7c4ff41cd903e07345a7444f86de113a51bc8e30a9626f20abc42b02ae2d4250ec6cf145a0f224c8c30511920b7a134c2691b4203540f18d7d1af62ebc6d140f38da203ca4bac22f15750ae61c482b88297052c5a744d192de2be2167c2cf09a1))) (q (ReplayFast.packedGroup 6 0x238c0bf8b570b7a135c27a423b96a210b443f81ab035e03ec1998611095e2452103c1a5046613b20fdc373106906360d2818c825b08e406683ef02322d5a07dc5f51105037e06980771afa35ec3f18da30f0a232c3f787db106e0c1406f816b1a16072433881d719ee1c8407d8837060a01dc6bd8d7d1196034c0b58d0b0fc6368c3c281c90ce2075c67b81a3047217cc16f80d701b6128425340fb81f601dc6be8b55025903ee1e38239034603ec103855881f70b9c255836901ae1b3c5ab81fb16aa003c7718f7516ae2ddc0058fc11c16136c26784d909ae3e54440893d0956252c6858cf71e4220dc0e486d1141e2d2c3388a551d26075c7538b490bc2375c33d82c50d12102407d800f1dc62d5c26c84d7129624f425586d1141e295475384db099e2d545a585e11d26382c5bb800b1a16072441b8cf70ce2075c5a48dd70cf60b14344840911020dbc7908ef71f2a2f8c7ba8fc10476342c0e4883719ee19c40eb8b49056e374c56b8b38847703bc4428eb31d9227942878a97157e08ec50786d1019e042c50984bf032e1fe211dcddf0c6e2b5c46c89ab0d3e283c5aa88d90e5624ac414875b1a16072441b8cf70ce2075c5a48b5516963e547b18e0b13ca20347818a970d322afc49c86b30d76071432f85671f1a3df445e89591e321df4236847902a2087c294823b0f6e0fd455788a915422b142e6423b9afa2b5c1fd890b1b1e155c0be8315042201440d1820e81f7372459b80ef110a3acc76489e50a1e2a5c55f80fb15ae2ce20fdc55703f62d5c2de820903f907ee1ac87fd13f506361198a9a82d712f45ab836f16b1037e06980771afa232c6bd816b01be122c398416b80ee35ec6be88cb0fc6368c3c288371a16072433881d719ee201208ac4b104ad037e0d183ca81a701dc6be8d7b0fc6368c3c288cb0fde1f6c41b80d300ee35f44658d7b0fb61f8c18287210df619ac5638a550472037c2fa880505c60c6c41040d399ee0a7c33881d71a162ba416a407783c62cc414f8cf7022a01dc0b58b4f0392342c5008d8f1b2e1e146d08da3044608a420a85db096e08e42fa80d3060a06342d182b9035616e4190838906c106362ca8b5683171ae45aa418790f62d5a0b5c8cb09a620120a9c7730c7504b65578a4309d903660d1835a80ef01dc5218b5480ef01dc08a80d9025904e623e8b54825b2cc40e48d0b0bee13cc46f8b4e81b325ec03b811516620a7c67b86fb0e42072468581e3025a12fc51683890272036424388ff16ad03662ed80ad01a60c1430780d903562d5c2e0887c82732d3c0c584d2825b2cc414f8cf70df61c84501407796620a7c67b871d0e2e2d44370807704661b2a03bc1fb025a2cc414f8cf70e2e2d4408a86fb0e42072468581e3060a25ec03b8d970f0a36846d1816b140628c43a18a250e8e04e4421877709da06341d18b6502a6201c4008a9882a72d442e5862706fa08ec0c3889f04de054a03bcd8f01a61bec39082dd0576034c03b81a316ae0c744e5839914dd0b765a788cb03160c741cf8399121d07ee08a85f4834b1f443dd418b940626f451788e3034a085a096cb31053e33dc0e48d0b022a034c09685f7073a12dc4bd818b080212620c5cb4f0e2e1c845aa8afb090a1c6c4d2412d8bee13ca064c0c90161045608a836f16ad045659881c91a16078c08a87851b2e363c14f8cf70e4204b45a7805b08722ca425e818b07ae2f3c1ea418b8aae2d5a096c1e3022a1e146cb8d8f16620a7c67b86fb0e42072468583051196034411c835b0406080452a84bd07ae2f3c1ea4115825a220c5988da302d6368414f8cf70df61c3439087170392342c2fd82fb0eee210c5a781fb097a147c4bf841b083a27f45188743144a0ca40108363031607246858a250e8628c414f8cf70e2e1c840fd85fb169e368c6d088430eee05ac5b8870d00420d8c50c811505ba11ec5aa41159482048c08a88bf11a202fc2fc830c831728645a880ad089226a4311818b030e2d92194c5fb169e368c6d0884302d61c8438b832902da2c0c5aa451f8392342c25e829f19ee1bec0fd85fb169e2dbc6d0851f004228641b1862f10d603243a8844d16a2145c08f88f907ae19ac517870a8a3f072468581fb043e028c25e844d06de2d5a0fdc5bd16ad04b64418b310392342c0f1812d11b223245a787f71b1e365c3c2840503f616f45ab412d966204b20fdcb6f16e20d1c3178bc906c62c4c10f412d853e33dc0e48d0b0b52025c37d8305094a2d1c28f812d003b00740fd451f968e101400c80a30216264c5ab412d853e33dc25280970392342c0688b47025913ce598829f19ee072468581e3119603443cc84d289e32d3c269cd8f0bf61c1a246cb3701dd114e43187751bd62a3c6ee43ef85de2b92172c38911990b5e42d899e804b00945ab402d805a00bc30b42d1903e17f2165c02516ad0afe5a880a514a20a32116cb51014a114c146411387162cb205fc8c511a22d9202fc11909b2017a012c96d004a2d54471854b0f9a1ae2012ca2f171602fc2de8035004a29641b7896d097e044c16d82d1004a046424685b682270e1c00b8011002a00c41ea822d02261cd2116c011002a150205fc5bd004a2d5416b82d112da0b6c3748b8b0232290c1b784bf117213d4301820916a21ff41eb895d017e00cc55489708233005c00884d70669) (q (ReplayFast.packedGroup 6 0x363c2698d97169e09fc4ca8ddd1bd5085e47080d282ef1f5c34340d38076078c06a800b07ee382c162820f079619ec5988dd503923724685834f01a606ac57b8333095e2454441861081a705dc0698b4f09a6080c0db81c91a1610b410d8487042e12bc1b4818e84371b3c0e48d0b00b606dc0d9816b031e086c4fd871f0c162d5210dc3690ff905de0e48d0b07120e1c3678177122a24942574177969e134c43a816b895e25fc50789f880770fdc6bd8d7d05ee00ec1c5838702d635f410d83f71afa0e2c121838709f20e246be825d071635f43e08d7b02ee0e243e081c90d9e342c47889b510b6042c46187450a6905de33884d3167205dc1ac819916aa2abc191893a84bb097433881c90d9e342c492833b010109761c584d31672180a121cb5109720ff210dc21b07160ffa10dcb51051e0e2c1348d8f1672180a0b5ce0b058a05ac10783cb0486097470582c5001619ec6ea8dc907ee0f2c121820f1af60bdc2218d7d01a20d3c06c81ab09a619c410d425d9a160724338895309a6068c18a82e7095605dc26d8a6316a900ee6be825d0ce2035400583ed08920fb401d81791af911262698dd70cf61a0c4318b371b9221246be88c70dce148a0b5c0d504d219c46c781c902d6342a221cb510486100c06a82690ce2363c0e486dd01b2342a201cddf16a2002c215867c87ff1f041ff83fc867f042c461874511450cee1c48882851f375c10788630d05083e0058dd70cf500ee1f6825d0ce2035401d8b511bba0f2c341867101aa35f42018dc91baa37ac700820f119635f2107c20f155e2d52107cd7d133220fc47787c10db6293442d8a9d10362d5c46d8af503be12fc5078a0280770fb41fb8315004a35ec0d182f7048a0ba42ee85e9007635f43e0832307f900ee5ab862d02fa155c2df8b3310da11bc14780af067e2bd425f820f16ae05f419d86c10075083e275866d04fa083c1b2821088731b6c5244403918e100642486e70a450fb612e867101aa002c6bd82f71afa0fdc70582c5079619ec6eb84d30456068c18a82e701ae2d5c0be86c105c2130a191cd7d1af606943f8860309b62a6a06ec40301b9097612e81c91a1610e4367825d0392342c6bd82f71afa0fdc46587c10d860fb41348d8f07fe0c7457085b90be60ff40e48d0b11060c8a1f6cb571afa1f04367825d0392342c1fb83ff07da35ec2f9889a87db2a446be83ed001635ec1fe8b511bbe10ac33e86831c0237ac6ea8dc9134e000459c892513e2100221ccb77069d1006257818e87fb0fb442e8b55155e24ea191c08106460cca1a7ce0b058a03441e58317069d09766bd83f70362068c0d58d8f04d2002c2008d7b035635f40d981c91a16034416c83fd093a097449f43fd919623cc1fe8a648803382c16283cb0cf637546e4842b0cfa377c10d43ff8cca14d210dc1c91a1635f419984af031e18445aa8693155e086a1fec883141e072468583330102216c25c8a1287ef0e341fb83fd07ee19c406a800b071a003470589271b1e365c5a48dd70cf61a0c59b886311c237221fec2c50ce20354005800d0cf6375c4dd84d3124d0ce619c891e87ef0e341fb81c91a161fd21fbc6cf071a00345a78d7b03c603541fb80d500160e34006867b1bae134c49343f7858a1a0c705892709a6375c59b8863112237221e5cddd16a2002c33e867b0bbe37246ea437785de0dda1d1c56507450f1600988fa847b025c2d4823d11250e8e1fe8886873b01e40c940b98172110a13dc5c304f50e6e2de84e0873336846d18b71108229821b6cb5706da127a1bdc41512890dce0c8878b0c290d862d485f3099e167a1adc5f30e4500ee170803a86af155413d43298f8e251a186c55702290b865ab836b06ad0b765a782ef0356058424a42d5945a0fda165c18f007e2cea15dc86507890ace5118a08853b2d3c3d789ba852726544588ac70d722d52131c0250921095e26785f3046508ee0bf823592b61f82119c239036908b63ad88d50d45026e071809a840f238c336896b022907ee05582630525073e44c829d16a106d620284fc835b2d3c557821c831b1ae45aa4187899e2a6a097cea70bc21a22096c231062e06c416582e8810303445a88317048a1d4405685c1097a0d8c040822d01f6064a095c1cf03cd04a657b837a81f704bc027812a81bf220c30840d380ee35ec6be88cb01be134c33881c9053e342c67b823b00ee35f406f84d30ce20a7c67b87210e2e072468588cb0dba1b3c0698d7b0fde1fb407d86e1025204b40d88206825b08dc00a800d0afe2c5c091863b12f6121c4fc41298fde1fa43ed87e30fda04a448a8001034a0e0c3e182330c2904a60948207036a2d5c47c895f025a23e4000839b030e19b43884187904e1e7c3e1412d831e1dcc0cd81ad02fe209c332874503f504a6182857f05c208d40938129031a181c15983ff16ad03ee03b8d7d01be134c338829f19ee072468588cb0dba35ec09680771afa232c6bd80df09a619c40e48d0b11f20a7c67b87210dba1b3c3ed87e30bea033412b80771afa35ec46580df09a619c40e48d0b15d223e43ed87e301f61d14410882716ae238c0bf85bd06de13d459c40fb80ee35f406f84d30ce20724685812902460a7c67b8d7b0fda1c8407d80cd0bea069436789fd01ce077c0cd818684af22fc1b482570e8a27ea12bc821104e) (ReplayFast.packedGroup 6 0x15960cb86c082bb13640ae45618f9a2b1c35c455994ba24ba2a2c0a508c222b22a0cdf5039e37ca0eac0190036075229ec3a315a114d64f3821e8a5f3e147c38719105229f43b04523955a282c48d451f897e2cfc3fe451d80b206520adc4db14860f4203ac07502b5143e58784a08737365c1cd44a39bbe128c5a844fd91622a62194cad3065113ee42887d516390aee56f82ba89e72ab426a8a9a89e32bf43b144e18f1e130a167ce9b059d128e56984a289a72b4c58743239ba20c8a167c293059d11de5aa8b0b12fa077c26a8476878708c41e144c99c16009224ccb570b7a1b0430c449791c6152c24c414d82da05340ca440b8816125c57344c38bc229b2257c42b1211128e6f384a18856196a24fcdc907d90cfe2a5833e893b1f5454d4481897e12044fb44998f9a2a6213fce9b04fd10a60578428891b093c433448b92fe25ec2c9448796ae13dc5f184fa846f20dc10d408781c608dc043448585ce2eb417141a7969e069c29e86c488fb3e1453e8f8688df16f42b0446b8406134c6be446586de171c25e876c88a717ec54585ec863b363c18e42cf94da0b3c3238eae8893298c5aa444386b21b044ff442d8316063a203c0ab080e208a201c1c300710f8602783e087cb0f9425683de8803245c3d842ff92f625fc1e9420384061e144df89c305fd0ffe2c98b5509b615121fec5ab15fa16621fbca35043e17b21f6cb0f0cb609941e5c42b06710ebe685883706e10e6e3c287fb0391084e2f687fb043507ae0f58211842211942358212872b16f41b780ba870b16f442b43738f962bfa1b6ca2d0e910da62de8418867f0dbc25e833e869f090c431433f8c0e13240c7433b8b7e08c41b043399bba17b2194cb511bbe10ac191cde70f2507260e48785137e270c545431d842e365c4df84d31afa2a2a174c20f15a617ec6be405b8cf2016a069c00b048619ec15c80d28273002c121867b10c6034a05ec01104c204e405e89a50b562cf20ebc21703ad0b3e76589e485773b2c4f442a19d961a2a14fc9770d090a4e4bb8eb4851f2214342427f910a3ad2134cdff054109966ff8abe84bb09a46ea424b84d2375a06ac0d51ba9090e06a8dd68017035400541cd839a175210dc1cd0bf9083e0e68dd284070a7c2e941e9853e19c20e4c1c90ba5071e16785fe8377214419441018a3a0dca07ec0fd020106de1cd8b56831b2d44056894283170e34493416b93060aea091c31b015e048c3a9412d8946071a094c363070904465598a1716cd03661c4811480b719ec02d40d381de092a02dc48d0495014e563852e807700ec0298d7d03c6035409480531afa078c06a803b00b60b143418e0b025a014c02d82c50d0600ec069816b03162d3c0d888a504ca14f402381e901a6382c17b80d91376072468580d10d9a0ba40888825021103665a781b1114a099402382f701a635f40f180d51bae114c06c418b969e14f402381b103d21b4c19c416b8076016c1628e0b158e1f340c5412d9b92375459b89bb0392342c10d87cd01bd04a65a88403058a1a0c4318e0b025235f40f180d51bae26ec0e48d0b169e06c42f98a8e82532b1c3e6818c81bf0abc5aa40d99c1623bc3668a2f104a22344b68b2681a7382c5aa85f301031f34157405b80a635f40f180d500162d3c01d820f079619ec4dd8dd503923724685805b069e072447c87d31a160344115830100b603644aa88790cd61b3c51787550e1e04a202dc84910ed014e029803b01aa19c40e48d0b04d2363c5bb898b01a5014e01d800b00a600ec02d8dc9025a0b141018e0a80b72d4420182c50d06382c03b8dd701be1f041578b5480a7375433d82c50d06382c59b81b700a61b1c03b40538102232c03b805b1bba37ac7008df50f821b3447889b510e205ac494895500020bc40298641019a21d2040c7c10bea232c68586cd145e1b0c0e4808116a2377442283af1bd621cc6fa8e0080a700f40dd839500a506de5af8e0a81bf06dc06f4217839219c2069c7c1055e2d5202dc22b01a617d404081c91a16016c26988f303c635ec1498a4c8407231c20041b7837a0bc42f986ff145e25b206fc4d301be1a94338405b81a208ac17885f51636016c0dd8b5514b62d5c26d8a66825b372401d820f0796248409687b7158e06320b5c667114504b611582f11586342c0e486711662134c6bd86ad01b6035c1b640df931626542698d7b03c5034e2f9822b05e21a5c04084d30392078c685812d1af502063388b3109a61af46bd407796a2377c21581ee80b706dc37f403b81a600ec0f180d50646034c01d81e301aa0fdc178808101a600ec0f180d500160fdc10b8dc91baa19ec3418b3700ee1b3c06a8dc91baa2cdc178823900b637ac6ee831704ba0a3c5a780df02d624540c7816104922d5a02dc0d51b92375459b821b047223c436782f11c0220fc4cc832d0486134c526805b063a216c19f8389096e16e410183d88487380441f8999065a00945a787cd04fe365c6c7805b16aa1ae44718b570c5a03341ac8243059502065a88ddf08060c5c115842b0d0638046f58dd51bae3724367825d01010c8e68581c91662083c6eb8683166e218c4708dc885732d446ee85df03dd020643b8851124a020451688a711fa1c7c0d2428f91e21b3c526885b067d09762fa85b9057206ac0db84f084870dac1ed421b9316))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4401a8245052a2d5418b834105c60c142948381036613342df837516a200d414a8b5504b22d3a1baca0f12de29e42d5837a86af25bc507847b057a1bcc58a842706e90d0607586d105790a5658886cf0579029e5ab84cf072a18440534035806a2d445ab87b511fd029e2a589ff067d00d601a896f0c1100d65aa8b5716a217d401a8b53048a283c5a788cb0a52029c26784db0bd9029e31485ad14f100d64418b55096e0e245a88b5706fa1f342df83030462237c01a80e7062e203c1578357014206ac50d83e10682151c5738493052a22544a184ef014e0d2c235437d910617d205fc7cd017e149a074c91501d20b2a029c4e1059e3a9c0298e92839f073c3ce837c8bdb2abc3db8a9a8b972d3c46c85ca87c315345a240b386de02cc19683e1032505de1b780e702ed176e327872e840b1edc53140d986de03645c283a50a2d075e0eb82048bab0dbc258865c8ba70e2c3f945cb8f8a25222e4c77d126104f6312813c8b8f3bdc20f876e87670ecc10dccf71a1620dc10d449f893e086409d44258f3e1092052c169105202942308a870a91170e1b7803084a7377c67b8d0b041e094a141c20f1bcd0a061408283089913de5ab836f0aae13da2ddc869129d16e62de80a915751276523849c82fb2d5c0be823484a7379c12945a589ca2b545b145998db21b5426a45798d821bda1f6c57716960fb45f2836916ad15de26d8a4306d22d5a0e7c1cf0ef1156e0bc8d7c8a8335f41078dc904210a4651686a880330064148446d860a232c4c643ed8be62c12148cb5100421b8c5d0829086cf19b41b3439f86de22241ef420386d60e1c1ed41578aae015c1cf8114827737246bd82031ba22d3c0e682a70cb620fc6e483ed0cb6055c09d41d59dfe075456640c381860f5a02ac35900aa0d7a205c0eb08150f2e67b83ca875f33dc1d743f79b921df4236854107ed0f061e0897f152515062a089991141143e4b78a28896b14a4544819488d700d4177860c8797342c41b82d084d31e4c1e5826884572d44115879a880309842f243b387661002216c75d0eb60162211c695029910066c78400846f2d442158ddf1b9233dc11b8a348803255c58f8a348767055c51a4259958e290c557837e8423084412c850f0fce07321aacaaf0f6e2a8213dcf750d6d096625082108483261c51442119bba379c5a8865b16420fb2102c1e908d5068625a85ef04f5062e01983b281d309040744075834209642c085770bba17a40c5820500ea2d3c5ab836f0d8202141aa82110f7a1b3c085435580ea2d3c02382f70346068412c85f309b6185c2a184ec83f7137426f81fa84b304cc03a8b4f0342062c0d18b57078e135c0fd4205826620120d0cb570266068403a83c70aae06dc3128a0f03160ccc1b785570b7a17d4315896f040a035c375835914aa05b41f84205969e17d4219820505921b3c08541a1834225ec5488a0f0c55068603a8b4f04b2036c5ab835508360ccc27c81a086ab2d5c2de83cc84b301d45a7813303460dda0fdc4ab0af106f651786cf0cc501d60de83c700ea08e45ab8133062a180c14d8585095607ec21141bd878e01d411c8b57026606f426b8585095620ea0decb5100ea06f412c8a4316a9096603a863f0be62c042ad41bd80ea06f45218b54837b2d442168b570b7a07f40bf8075109e2c0411c813306aa16640de88ed040a09644258b5512221004085459996a218fc03a8b010ab72d5448889170cfd10b6099807512f608e4491883a83f705f42de841d03f618d203ac23916ae156c18a817d078e0a6c3b58b55031610b419980750ec9156e2ad841d08360f1c216455b96a218fc11c8b570b7a166426d85930bea2d5426d8b570b7a2abc5238a450b061ec42ad810b097e28b41b786250b8a1e8c02882c88b332d445aa80758c7e08e45ab85bd0f2a2c2c55780750be615ac33f40758266046403a84ab107512a62ee85a50b310e3e1c784a88acf3e542b345b78d9e223a2bfc6e513ed15ae5aa8a450ce914062a885008a6b3d8c3bd4501837e1402224c4db089114be3db82ae8a3f100c0e2450188060a9227dc04307d20eca259ceff0bc22b320ebc1c90ff6075a13acf67096506e613a8f1703710bce78a82f289e322f435a44b3917a3dfa253cf051e3511f6781869088973c0c78d44178cf219f2005c00b0cf5101e7e086ba837f3f040df44039f82197a09ec13d16ad02f600a80bc850f0a1c5aa42c9945e147a0ddc84f09e1041647981ba81ff041408382c881fb03fc07e43678dae0d9a1d0c3a1080508be1178406839b083c0e640dd870e03720c5c00d0315083e101820e83af075c3c242e188121a3a14dcb5709ae0b82143c91914fe1402099cb570266133c14388b708f90a1e20b813316ae16f4143892108f90a1e5a88315044e05f414d824508960a1a23ec4170266129c5a74417826617ca1b3c7bf11a5094638c847d04a214ba09ec19306ce04f20bbc4b3031d04ce099892116a2180c59c414580b2131209dc7810dea14d2099c177169e04cc0128315048a2d5c30183c70eca135c165413382ee2d3c0998417027504ce0a2813282db12fc258810a826723c44248b1d0fae009427d88c90dce2d54585813b141e1a7c09981df0d36051c0ca856b02d905de4708b50828b1b9c0a285f4827723c409d84fb02ed15ae258838913d5) (ReplayFast.packedGroup 6 0x2d3c571812d0089021e19080fc809f02a4000809b08162d5c5aa8239148602fc4c382410012021c521885f03e2013a043c9e114c608e42d4840f169e07cc07382ef14be06ac48a893d065e2c8c043808f078a0474086832d04d604845c281d303960d941ce40bf948608e41ca890d06de0d5c0da407981ce245452f404f9486261c36d89d50f9a0acc45480be808b039c207845d072a22ec25e836f122a063c230845b08be057419681930442013c022807907ae04dc2f1409b81522d542f98a4316ae00040608b510b0a103c2c4809b02c22d3c3db8a6283e32bbc5868aec82c3039c4f8818e818302a42f98b55148609c400080a90b12162c0f88b57081e2d5452185f50af617742f4816101ce15740c7819b018109c65a787b714c507ce17780b50132023c48a416185de039c207845d072a22ec25e845b08be24540c7846102c205740c984e9008a088401981f280132b1400441f1815217cc4868b54835b133c2de840507221aba0bbca171556141a054c001080a00045ab80a90b5208e42ca4131858a1a0c70588e110c503ae06780c1945a23e436786b1114e23f433280c10d9502a60548239000216a45aa8b570be604c455787b701d60e342bb836f01d620f42654131800216a45ab8b4f01ce03ae2ae8b8c8193291c3cf82d6812b0ab404a816504e102a60548b550be617d44c48a29130a0aba05ec411013502ce2d482310b2e0cec22440a980022d5c2de840504720d8420c80a916ae00042de823908320e5436080e681532d3c59c40359eea3da47bc8f8f0c96140200bc4f30ca21c141f58522800b089440c894e80032d545ab8001099e136c00b817706de08e4002838d0679001626c86c1066602a2000c017060a05dc5ab84bd0b7a08e44378a0f091604c44d080b3060a05dc5ab82390b7a001400b848b06de039c17785d3006a07c452189e1131a2a640d588e3066602a448a83590cee00044e783a506ea1afc40c40b3969e1edc55783f503fe06b43c8878d14f2133446b846d0166290c54d837f11ea16bc336847b115e153c46d40b3847216f42458a07079a046420e886701c500d62de8a07079a046420e89150872297a00bcb5516ae05dc1ca836f002e136c2678356802f05dc5ab8239060a12f42de886f0916005c3db8aaf014600d40cd8a0f02ee2d5c1b784bd0b7a0c9c40c8b7b0a960e2c4e380b3115d00d60bb84bd16ae0c1400b87b7155e028c11c85bd0916283c1ca836f06b200d40cb801109960cfc31c8a45148e135458a83f30e7627f201acb5706de16f44a88333148600d2051cb5706de16f420a83890df200d64e88294802f0c145ab82390b7a122c5078395000a2d3c17780e7002e1a7c47089b30179005e5a780e716ae0c142e9823910de005c5ab830502ee2d3c2e982ef0b7a122c507836f097a03ac20a838906062b9c2ba87b90b3e0a5424985a3019202c42f185b5087e0aac2604017806a005c0d5834114bd00d60bb80e705de0c145ab85bd0916283c1ca836f097a21ec19980bd031e0d6401a80a30b3e0a5445d86a1069609842d385470aaa13a42f2816508d20aac13943058bea220c18240e38d02206449d40a992de038c0544375870625ca182cb5516ae05dc1ca85f306de0c1426d8356860b17d42f98305064d0d5e26c86c106b20cf607384cb169e238c1aa432782ee2d5c3db85bd0d0205cc35c86d9064d02f60c780bd0ced0c162fa830502ee2d5c1ca83590336283c3678a130fa20cf2182c5f5060a1f243e881df141e18aa182ca0f0be605dc5ab836f097a16f41ab869f16160c143d3837513510d5e0bb8b4f01ce0bbc2f485dd0be608e41ab86b886eb149445c88110165001e003840086af2d5c1b785bd11c60b8c4e7856f16820cca1a0c1770f9a0c14534433d96ae16f45bf832793720b8a182cb570b7a25fc35c82e396ae0dbc25e88e309fe0a5445c8bcf0f46013c5c2429596ae22e41f8417782ee2d5212cc7b711f224020bbc177052a1edc563823916ae19a412c82e3155e26c434084d485c716f420a8a5307fd0a5655785f50be61a0414a858312f22914483860512c22a8a14ac68102e6193c3408aaf153a05cc36c81f712ca042a0d9c425032105de5a78b5503660a54574890d169e0b8c11c8b570b7a10542fa8a07023213640bb42e384722d3c5748b550d020abc0f089e112f218144b18940852b2d5414a85f301010a565a78b5516ae158412dc4cf0ba506ce0d9850f0be906ce5aa8b4f000a2d5c40a8341047206cc1bb896f023206ac0d78915066602a605485b9139a1872112cb0b12f21e920f8c97b14862bec45941b385de0d045aa897b04822bec595835d064e1f4c15740df941e268c3ee8896806b039c33b400596ae2d442df8317048a0014056818d0b3a089401a8055815a015425e8071089d00d601a85f30bea1a040d9897903c2037a0d9ca2f128100d60028b51006a0c5c5ab80ad044a09142df859d031a153402a81f112f62d4450781b3169e09645aa41f1823228e412d837b0781015647f8395097a0cb402a833283672bdc36789f8800b00142fa8882814312242cc8b4a800b220c5a88035048a06cc4f08b55062e2d5c2df8a2101d602845a7800512de283c0f884cd096906ce5aa8b51006a091414a8b4f155e0c5c1a082e3060a0e040d9866f099a14a419e835716ae)) (q (ReplayFast.packedGroup 6 0x73405a89590b8e029407e40b58bea025470580811d4e17845de800307da3a4c67b81e9000220dc68581d70486002c4708dc9166e1a0c344857714b635f40e682a705b216a417780b5059a2d5c2de8419080a007c5ab8f631dee23e43678f211eea0864134827f01fa074c2e3893900f203c47c240a58f262c841344095977a17d400183ed1d263c842f08cf703d2000441b8d0b03ae090c04a8d8f075e02944ac85c7026203f2052c095177a17d400183ed16ae16f420c836f080a02940258dc8814b2d5c0018f631eea28ec6c78cf703d2000441b8d0b03ae090c0058bbd0bea0fb474982c5080a107c77b88f90d9e3c842f08b3701de0a3c13f81611272074435b893103e63bfc0e2840304223e147c383990efe143453f81d9037a3a9c3c1811d14e2283c1d18a351afa0f2c39580a51bb904c607781370fce048207ec6cf04fe04c2025c0cf0d9e1a1c08587d10cca012c3de851b086a10bc525409585de2ef42fa800307da3a4c5ab8f630b7a10642d480010d9e3c842f08cf703d220dc68581d704863dd407e8dc9012a2cdc51d80ef12b209fc09885c6812b068c5ab855719ee07a400088371a16075c121800b058a000c7b1836f080a107c2de8ef711f217d43678f210bba17a45de85e11eea372404a8b3701de0a3c13f816112721adc0f981c5080608447c28f870a561dfc28587ff14fe06f47538783057603c410582b1095a0f5a098c2bb0f06283c52a8ea681fb068c5ab855705de000c5de836f0bea1b3c470800f05ce082c164810a80f33dd420f815d1ec60c4c15640639272256415640038be63b8c2f08cf703d2000441b8d0b03ae090c0058f7516ae17d479088830d9e283c77b8a551d4e000c26d858116aa3d8c07e8d8f11f22d2c74981eb0c7e23841128b0b0262382c0c2894f00f21a240b68d7d0cca11bc09b87a9143203bc1fd806283d7000c26d8b550bea03f45a58e930002363c1d78f630d9e283c52a8ea711063bdc7908ee30bc233dc0f488371a16075c121800b1eea372459b86830d12007c705808701de018a0e8c9810d6e07cc0e28189880614d411041838a7a2b32031c78309c22b34016c1b51272006a00fc4db0bea2d5c1b7802d146e007a016cb5709b6125c5de82c10ada0b6405a80010bea1b3c5078a5511061f3416d82d905822d5c26c858106de16f4022816d0a360b241f8802d005201741ac87a300c625d42438189030503f65ab800316aa160426d85f5141e1b3c44185dd0bd20dbc2de80fd0c7e08945858079034606144a781e1021605b4332804b0a361ef423781ea830b2d5431f867e81fb000c7b18b5509b617d400086cf141e295475388831dee3c8477185e119ee07a441b8d0b03ae090c7ba8dc9166e03f467b81e9000220dc68581d70486372459b8b570aae000c7b18b550b02136c2fa86cf141e295475388831dee3c841b785bd1dc617840058f7511e20b64166801f169e35f45658219054e073413482d3025e2d2c7498a0d14da06d449c80f1054213da07ece0b00b603bc3448b4b1d26283453681b51272006c566878301fa0a9c6be8b3881e3155c77b836f09ce085454287a30ede12fc4ac87a10a9228ec41486b70555000e5aa800103fa23e42fa8a0f0d9e220c5de8b5706de16f4001869f0c7e089406781e1129e042c3e1816d124a1ae417a84b90cca172c02587bd10b2192417e826711c613fc3cb87a901e20a143ec862505921e8c16e802f030606140f34003800217d40fe80a11d26363c1d786cf141e295475388831dee3c8477185e119ee07a441b8d0b03ae090c7ba8dc9166e07443e6800311c61ae2001c2d9058207f42fa8a0f177a14b45ab836f003e18942de84f50b8a1b3c44182fd02162d3c00088f90d9e2d5c2de84bf0f7a216416487a301e20a14336800305ba00b40c187a90fb206120e8ce0b01de016c097808709c206d43c18acd1dfe129c4ac81d11ec6006a050c0a110d22ab44be893a8413006c74985d0810f3724043813a830b14fc0c285130a2107f65ab85bd03fa2d5c2ab85f50d9e0dbc10482c902150ace02b82c880a3014416442a184120b24085401f91e2283c36783ad10b6042c50983670591006e77f82a1094e006c00f895908e60ab651d84f1055706fc108851e85433bfc253895914761adc0f981c508060844110877f06561dea149cb570aae12c41b785bd0b8a18942ab83890f7215d415a42718d661dbc0f98959054a09ae51d82110805096e77f84a712b228ec13d81f3054a100c108822102d217243bd41a18aaa0c640d04241863a085c1cd42219f1e159a109cf8f0aa106fe7c681be84233e342b3420f9d3a0a4a0fdcf95079d07ce7ca840683e33e542b141d3956211f20ddc2a108f906d6204847c82c32ac4346415d95621a3a0a4c2a10d1d04de10782b682432b4c15b411d95be3bb2043c08704210436249838e81fb021c24f40c18a822d3a05fcbe503f502f62f9825a8153133c224409b84260b42043c1d705d101e65a7872b11b20522027c6cf057a28bc02281a3163229aa022c5f5021500060228b5100022d5c02784050675013e5aa80a9009e2d3c3db8a4314c5013e5ab804516a20004232809b0462103c05e846b00f101160228b5704ae0002022c04f015201140dd8b54808b02a4000809b16ae021c5aa84050b7a290c48684ed155e) (q (ReplayFast.packedGroup 6 0x2abc3db800316ae283c4b78291143a03fc00482390eb6165402985ab0222268453c805903fe1e743c8861f043a10c40278ac104b1009e367802680a70a8c26a85950b5629e43c48191115e245c4e4886102c5009e000801705aa19b40018001002e220c04f896f07122d5c2de836f082a12c408a83dd08420e940768490802f000c3678017155e1edc507801f047201744bf89fd1462289402986ab0e82228c26a8aa1010e000c3678017141e000447c87b7003e01744bf89fd00a61ccc495869f1b9233dc0f488371a16075c12186ab0e82228c26a8aaf1542238c52d8e0b00b61ca459b80ef025e2d5c1b782c91d4e107411c81191e4217ec77b8ee30bc23dd4360805f00ae009c1f78d8f0f0e0de46bd814b027605441d18066810f21bc03040678ece02d2030c11100061b3c507872b0f6e2d5c2de88f9014a1e5c3c3817f104e20bc0ff83b112320552029c0030d9e005c3db801f141e01744bf89fd0472014c3db80030d9e000447c84db014a21bc03086650e6e0fcc26a4061941e228c3a9878709aa1d64211405380a60894030405399ee07a400088371a16075c1218dc9166e000c47c86cf002e1edc00f8a0f00ba25fc4fe8a25146212fc394841d16ae0dbc11c81191ec63c843958aaf1dee3b8c7ba88a91542238c52d82c91c1619b4077805b11d61d4c0978b030eb2044441485cd0ece24e435981f3054a100c1088a3b12b21dbc029813b010e0fbc1b8819f014a363a030c63f0bb6040202ec0030d9e005c5ab85bd079a2ce200fc4150df2298a00bc017141e007c4bf89fd097e0004394841d08362d5c1b78b4f000608e403380cf16160894470863f0f4e06441f780b1032e067c164833301e6029416e806100b9019e67b8d7d000220dc6858dc9002e3d8c507801f12fe1ca47538f2103d2075c1218137054e3bdc77185e11eea019c4bf8a6880cf382c07780c100b604bc27081b5127203c200fcb570b7a0dbc00b8d7d00060f347b1801f0bbe033c11288e10c7e06443e185bb1c16065c74986c100ce02bc0b6844c80cf33dc0f48001106e342c0eb8243026e03bc0058683051e23e47908b570b7a3bdc77185e11eea24740a18ea710b202ac5068ddd14da074c14189390cb603c200fcb570b7a005c00f80af10b2042a00fccf71afa000441b8d0b1b92000c5ab85bd06de005c11c8f63169e0bbc1e68a0f1e4207a40eb8243026e0a9c77b8ee30bc23dd448e8ea70306005c000891d1d4e33dc6be88371a1637240e68b570b7a000c1e684d906de3d8c37c8f2103d2075c1218137054e3bdc77185e100163dd44be897903c222a400f84bf1462289405087010b663a4c55588e30d0623dc3448793141a29b40e9893900ce006c1ac8acd109a1e0c6ee809a80cf000400b80a11d262d5c1b785bd00ce3a9c0018f631e4235f477b88f91dc6178441b8d0b1eea33dc24783f107aa087c565866d1b1e1ea413c8094803f005c000891d1d4e37240018f631e4233dc0f488371a16075c1218d7d026e0a9c5a78ef711f23b8c2f0800b1eea15241d487a11052199400f81df05a604bc06c8e0b018213840da893904b62b343c185b71d25060e4fe84bf0f7a019c5348e0b01de030402d812f09c206d449c869d0306363c2ab819f03d9037e0ca891901bd060e0f481d7048635f409b80ef09c22d3c50c818304b503c67908ef70142082204dc09b14ed03667908b4b0f123a4c0a88a0d0ece03c200bcb570b7a0dbc20a84b1089a02bc3dc800100063d8c00b869f019e23e45038a0f044a18fc0f081910f8619940a188eb146228944f68701129a11ea00bcb570b7a0dbc20a84b1089a02bc1c48cf703d2000441b8d0b03ae090c6be8137054e2d3c77b88f91dc6000c2f08f751b92281c37c84d909ae061411c894b06f6283c24885ab123a3a9c0d48e0b07de2c64077808700b6066442687d3025e014c6ee88a9036a0ecc5688acd1dfe112c161801700022d5c4f683a90cda036200bc1bd0cda0ea44758a31002e1c045388aab0c86173418782f303a106a65ab85bd06de1054258844d015e000448e838911f21f340c481bd0cda13ac3a988eb146228943ac84970e020fc443081a9150205520dec11506be0e94058418993da111410383a6830b000c5ab8a070b7a0dbc20a84b1089a02bc000891d0aae12c420a838906de07e4186819f16d208041d584908263105414940f1927229b413840b5841e29b43b7895906262b445668eff126202d2027c1a30d9e220c3588b570aae000c316830304722c6450f8377009e27042d8831b063e252c40b836d040502d64c086b703e6062415240a58d9e0f1c5ab836f0aae0cd41598b80812b1e0c566825a811f24644eb85e4800717cc0018b5480971dbc4ac826a800717d44418002803f0a9c0e68269163e1e4a001cbbd00062d5c2de8419016a2d5c00185bd177a106426c85f50b52000420780950096382c26488e1003e33dc6e488371a1615dc52d8d7d039a0a9c3e686cf0596023c117826d1bba026c53b810b1bea175c5188a251536227c430404b800617d45ab8095177a0fb42de841906de101402580a4816b2d3c59c40a5977a000c5ab85bd0832000441b8d0b19ee021c1538d7d167102565de85f500060fb474985771e42178467b81e9000220dc68581d70486025470588e114b637246be8b37054e) (ReplayFast.packedGroup 6 0x7c6be806105a604bc5a882310056019c04d822516ae13441b78ea70d9e014c2df8593014a2c744d3810b032e12fc42686c0814b000c67b80011a1620dc6be80611dc613442f08ef71c16094c3c784c3036a3dd400084d11ec63b8c001883704a63c8449c80f080bf000c5a882310056019c507801f0d3e1b3c0298b5700be2abc397892b0fca2a8426d8b81014a239202fc00100062d44118802b00ce007c04d8b0b1dc6283c34f8b5706de1b3c02981191afa017c4bf841d0f4e27f448a8421059226443368147029a056409980e880bf000c5a8823100ce007c0298b570b7e164c26d805f1c162c7427e405f80062d44000823100a62d5c2df8f630136134477b809f19ee07a441b8d0b03ae090c431800b003e0184169812f0bc23a9c2c984db15422ab47498a0d14da06d47ba8253011d00ae00f8b0b1dc6026c507869f013e1b3c029800316a208c45ab85bf045a017c4718ac50056164c26d80b11afa2abc3ca811112560604309875d028902c60008003099220dc12984d11dee000c67b8001106e342c0eb81e9099204e4121886301de04bc753878f098606d42f08f211eea3d8c49c80f080bf283c00f869f0d9e014c0018b5104622d5c02f8aaf0e5e24ac3f28aa109b62e04052873880bf3b8c6be84d11dee027c0018cf7000220dc68581d703d2132409c824310c603bc0978ea704a61e3c26181b50136178479080531eea3d8c49c80f080572d5c1b7897f083a27f425f805f005627fc199409f958e2d5c367800316a208c40298a2f170216ca04dc00316a208c40298b5709a210542ca85ab14d613645aa8119003e16fc4a5809b16aa2b1c35c409b8d9e0dbc1c484b103421ee42ea899b092203e42498a1109361a7c04384e50e5a1b7c0a380df0a5206bc2d240878a8e0f9c1ef405396aa24345aa800316a2134400f8855010e014c04a897b0d3e2d5c1b784b1109a16fc20a87b903420e244828a0f04c211ec1268471122a28f404d8b5709a20dbc0018b51010e12c44268053003e215404a890504c2093448a8aaf05de2674051409b88420a541cf819f07ce263c248409596ae0dbc258884d0b7e10543dc840f025a2e0c4cd845f122a13643268a3d0bc5021e36788cc80b31b3c4664053969e290c531401f80062d44118801f00a601641578b5480b337245aa8b5709a20dbc0018b510b7e04640008059082a29ac18183890962068454f84d9109a11344a58915015e0fbc08685a50312151c1f3839e80b30bbc2f080031bbe33dc00088371a16075c2f581e90486218c5a8842b0f26002c169812f1d4e13445ab85bf077e3b8c7b18ef71eea3c8402c8025118202841688e9314ee03f40da808680b3075c2f58e0b1062196c16884e1146a06d456880b512722b3402c8f0a811f3c84043c93901e1016678689dd04b5014e5aa890d16ae000c5a885bf09a200041188087011e3b8c77b8ddf19ee20dc68581d71b9217ac0f4824310c610ac3c9800b05a604bc2f08ea700a60b4453b878f14da06d44bd841506de12c422680af1b1e15d43dc86cf07123d8c5aa8a43003e3dd451f88a9141e3a4c34e8783143205a45668eff08960b0c359805916aa290c10240599afa173c5388643061e28ec10880591f121dec17981b90826382c47989d504c606f433684eb0f561d4a043c6cf1199007e5a7800316a208c4043809516aa007a04acb5700062d442df83bf1dc63d8c5aa8b4f155e1b3c04a8587145e136c5c0409580023c8467b81e9106e342c0eb82430006218c0058ddf1b9217ac5a8842b0f260b4c6bd821b14ee0a7c5aa84d11dee3dd475385e10f1e13840e9893901e1023e481840f09b2266a043cb5514862d3c55784ec80cf0c6c479874a80c307a40eb824310c6377c153828306520aa43c9405d91b226aa029cb5702ae0a6c1e385d480132c1c0bb40038012000c02040518aae0142020c6cf119900260048b570bea103c02084d9133501062fa800904662d5a004cb550006002436788cc801300240208393000617cc5ab84cf15f625ec00085bd082a014c47c854b0ba61ee41b7823b0d9e12c45a7808f089a2ae414a87710851014e5ab84cf02610106001805d00a6010202ec6cf11990106001805d0b1a2d5c507857d14862bec000816b12f61ee41b786cf096211340578041109e1a7c06782250f5a26a43e181e1129e2a6c4e9813f11d6179a020c00300ba161402087b7003d0106001805d0afa16142c7858d16ae135c26c894b12f62bec3dc808f0712186c47c836f0962113405784910d9e283c2b98a43169e06a40de874b07de19b4140812300821d6426281cf04d90176001805d0d9e233202ec009047217d40018b570b7a1b3c20a859f0b4e001e258841516ae0dbc2de83891486186c0038a370529001e5ab84150b7a1ee4258836f0712290c57d897b0c36283c14a8a0309da151c2aa80b114622aac553800680b307c40fd82a480131b3c00440538d9e00265078a72800700245ab825716aa014c507800904762d5c00184cf0ba62d3c47c86cf071608e4503886f05fe27f43db84bf1462289455c80611039015e7c4821280a700240018b57099e08e4052404f941e1ef42288b2513f90026004800316ae16f411c83be80132d543678008804f18b41654017905a06ca004c0171106105400b8027000223e409a86b10e9e)))) (q (q (ReplayFast.packedGroup 6 0x2374004405987ee1784567403f8482092a015c4d309420ce41324027847201aa001c6cf11f2152456c800280171acc4ac800a804b13c4005ca3b03e6084420181c4800f05242ec81ba80071d64578400180022d5c267800316a2091400385f3068625fc0058a0f07161b3c2df859b0e5227f425f8119083a152c5be836f010e219c29b862501ee0f7c1f2853b065a139415f400b96ae000c5a88001099e091419b8007800e25ec507862a800f00045ab84cf16aa001c5a7897b0be61edc557861b09a222240514007800217cc5ab84cf0ba5000600580010bea1f243e886cf118500065ab800100062d4400385bf0ed1007e2aa803e800f13440018b5100161f343db8b4f000201642fa80948003000c5a8800b0f9a091470587b7169e1f4c3e487d116ae16fc7718007004a2d5477184d11dee000c67b8001106e342c0eb81e900161f3470581390486218c07787b71afa094c14f801f0f921f440ef86cf141e1ca475384e1036a1784790800704aa3a4c3c18acd1dfe112c4ac83131eea3d8c00d40259b922d5421580250d9e077c50787290149009620a85f51632164a00fc00700062d4400587cd048a1edc5a787d316ae16fc20a85f51632164a003c0070d9e2332003cb5500161f343db8b4f0fa613445ab85f516320c0c1bb86d1000d002e0058025169e2d540018b51046215dc531400b803e00945a785f50d9e35ec2688b5700062d442df8ee3141e29541b78027003e00040128b4f0bea1b3c5078a550bc233dc0f488371a16075c121800310c617ec6bd82a70652002c169812f1d4e3b8c79084d11dee3dd401588d900ce017432c84e11d2606d43c18acd1dfe112c4ac831316aa14a42ac81d0804f2d5404d8a43155e16242c28b4305ca274425f8294804b000c5a88b5700be009c20280251afa02ca012cb5709a2009c202805f00062d4400082311ec60184790841f16aa007c1578ea71bbe33dc41b8d0b03ae00946e485eb03d2090c431842b0f260fb47498a0d1dee002c169812f0bc2058449c836f170616fc20c8f75043629dc07e87830b8e25640e88a3b12621adc77f81f3023a07145388403046e08447058f851f0e0b342f485dd09ce16442824061803e17d2012cb57004e017c0018b5104622d5400f85f5055e1b3c2ee85e91ec616fc34f8a0f004a35f41fa805d0e5624ac3ae875b013e1062012cea70bc233dc0f48001106e342c0eb82430006218c00580a11d261a0c3448a0f16ae13445a885bf080a15141b78b8300a600943678f21083e3bdc6ef8f7500c228340b0893900ce03f43c185c70036256408e807914e205a4467875706160bac3008e0b069215a40d18d8e80cf0a9c6ef8b5103ae128c0e38e0b0266363a013c05f003e000c5a880010462134477b8b5719ee07a441b8d0b03ae090c4318ddf00163dd477180671b922d5421585eb0f260b4c013801f0be9009e05082af1d263a9c0978a0d0bc229b40da80a51c1613241668f63011e29dc1e5829b0eca009a052c4d11dee000c6ef8cf7000220dc68581d70bd607a412188630f26002c169812f1d4e02847498a0d0bc229b40da8f211eea196c3c18acd1dfe112c4ac83131ec603c204dc4d11dee000c6ef8cf7000220dc68581d71b9217ac0f4824310c62d44215879300160b4c0978ea716aa02847498a0d0bc229b40da8f211eea086c53b8783159a3bfc225895906263d8c078406796aa007c2fa86cf141e1a7c02f8225014a17ec1fa805d0bb624ac395875d0eb6019c705809f1dc600043678a0f14aa178475380a11d2633dc0f488371a16075c121800310c603bc5068a6d16a2180c0588d8f013502c677184d11dee00043678a0f14aa3a9c2f08cf703d220dc68581d70486000c431800b01423a4c3418689036a3c847ba8783159a3bfc225895906263d8c07840a5803e17d43678d7d124a3b8c2688ef7003e00042fa86cf141e295475385e119ee07a441b8d0b03ae090c00188630016028474986830d1201845068a6d036a2d5c1b78f2100be2d441188ddf1eea3d8c49c80f104a6382c09988c9059a363c36f83311432071a04fc795155e2c2c26d835503021484562851c81370ebc251406791e6269c364405f803e17d436788cc80a7088c10f81e5025100ae4bd801f0bea1b3c50789f8803f000c5a8800104622d5c2df801f00a61b3c0158b4f11b2017c1e8840516aa136c1fe8aaf0f2a14a45508181043a202440584c50ea62b64263405f813e33dc0f48001106e342c0eb82430006218c005802b169e17ec6bd82a706520b4c09785e11d4e026c3678f2100a6007c2688ef71dc6283c32c85db1d26283453681b500be382c4798b1d10a2284a02fcee30bc233dc0f48001106e342c0eb82430006218c5a785fb1af60a9c19486591d26283453686cf11b2283c36f84d11dee3dd42518783159a3bfc225895906262d547b1825a807f0c640814025804a003a015cb5709a20dbc00f809b0d9e014c0018b51046216fc507802b07a21014206843b086e10f45aa84d90f7a22b44fe80ab132e15e41ac8197007e11dc556863c80572d5404d8a0f003e1a7c5ab86cf00062d441188053023216fc585802b00be2b14033897f083a29a41f740678b26019c26d8181155e1e5402e811112561cac309842d0329019e04f8cf703d2000441b8d0b03ae090c00188630016) (q (ReplayFast.packedGroup 6 0x3bdc04a4005952200144bd8a0f0c55003e2f989f3019a219a004cb4f1af6114a002c005020a00145af8b57001e238c37380090b7e042c25f8a2d06de213401289251186159414a4025871a110a007c00516ae1f340078b4f017a2d5435c400f800a1b9c03a87cd0e26214c5aa86b9064a08d40bf8372801725bc1fc4009800a23845a84005910600945a88245001212940028e0b1e4201d46c784050b8212a45ab800f16aa17842a28465003e019c6858217063a00fc431813901de00b45a7800b053e14bc753878f008600240128b5116aa00e412283ec80873a4c3c182bb0b8e256403c8f851f0e14ac23988cf0a160bb40218141012e042201cc00916ae2d540168b4f0f2a00945a88405003e003c12285c10952020c252815b152a0ff42bc87271222168401e838d04c2205c54183ba805b382c01280751b1e00245ab8b5108ca342c01f831d10c603bc10b8139080a019c00f840f0b8215142f08f6316aa003c7ba8005048a12a4041841f1dee3c8445f805306360c2c4678045004a2d44004800f01062d5c20788bf06162454023840500ce007c1b785c10a8a2d5412284a9094a00143ca8aaf009a238c01684db09b21b045a58359007226b40c9817514ae1482026caaf0f6e2a72022cd7d1516128c14f80451d4e1e3c0b089390d6607cc0e28403042228ec4ac85c705761e0c0508e92805b238c5ab836f09fe22e432681e503260d640c7804d11cd00965aa80eb004a003c0044025800a00b400486cf11f200945a7804705ee2d542528b57081e0dbc02787d3035e245427c808d048e0424057875f07921d4c33682c911c61ae2027cb55019e00242028b570b7a00945a782f706921b3c343810b034a199442c870902450116367888d0e1e2952016c025169e0024068802d097a2d5c2de840f06de07d445f402d849e222a012c02516aa2abc3ca8a2d161615ac31f896f0afe253a012c00916aa2d5c1b785bd080a2abc3ca87b7019e2c2c2b587b102da02a422b843703b500264418005001200b45a882451c1601d42e08025169e002c3db8d0b16ae24b42ce818d02fe05ec02a86cf158e28bc02280a317010096705800900ea363c0028b55009e342c01f831d10c603bc10b81391dee00b47718f2100ba3a9c09785e100be35f454584a316e21ddc1cc847901421d9c7498a0d14da1dbc4ac83131eea3d8c012405f96aa0184523805e80c300143db8b5514c5017e36784b91185017651786cf021500b64418e0b00ba35ec0f1800900ea363c5a785fb0e0e04e4125886301de0a7c0028b551e423d8c016405d9ec6382c03a800500122d540278d0b042e0c7409c8d8f007e218c077829f1dee3b8c790805d1d4e178427081b512723dd4078405d945e1b3c085402d9dc614bc02e8f751d4e3a4c2f084e10f0600b202ec6530181013e0688b510b82091418b80ad0b3a12f405a828d01f6107404d4045945e255439f80448017377c5a88061094100264418075000a2d5406780b11afa2d3c2ef8e0b1b1e18fc0278b570b7a017c685831d1516002432d82250f62253c0f081970d720dbc0b680a5013e3772004c075000a02c45a78b55009e017c31f80cf1afa382c004822516a900263d8894f03c2065c35c85e102da027c067805d1d4e363c685803f063a3dd40f180d305721a2407780091ec6002a04fc8e316ae0dbc2de884d0d821e5c4ff828510f500b6566802c80bf2d5c2de863f019e0344112805d0f62253c0f08045032e1ae41b7839511c61b0416482e3024e106c45f404f80ea2d540588d7d0bbe382c6c7809f1a160c74545804f0cb608e45ab85bd06de04640528ddd169e017c06b80db09561b044f8405f8472017c5a740a58c7e23e40678b0b157a0bec3bb8225141e1a7c36787c3129e04fc38487a9029a1d3406f897f0f79002e31f894f019e1f0c09f87b111f216ec3248e93014a002a02fc3ef083a18ca027c0751b1e02c46be809f1a162a2c01f831d00be1784753800516aa23e40678b0b1dc6382c79080b30d722d5c7ba88e30b7a0dbc0278b5706de16f450581dd142a14b40cb86e50d5e05b406e404f9d261e0c566803b1ec61a2401682cf01de04846d182fb0eee202c507869f0d9e1ea429680df009d027e02f800516aa02c45a7863f01a2039c06c84bd0d722d5c47185bd06de0e5404f86c1083603761c3829481b31f4c39281e080bf02c40028b55169e0abc02f87d306ed03065568657127502d606883170c2222fa059c7d10f921a1a058cb550c7e2abc3ca8b0b0ad612e44a740a590521a9c0a7875314620942016cef71dc600b204fc0d101ce2c22005cef71dc63c842708783036a027c49c800a8147136c5b68b54813f3bdc771876f0896075423c409b89c62b6a002c00509ba137c2f98531047226ba002c5f3000a101406e822716a22d5c007823516fa0dbc5b981ad0b7a02242468037072e0e841a3866d0f9e1ef447c83a8800b026c2f98005038607044a88b5681372d3c05e8b56800b01d43db838b0be62d5c11a8b7d0a961fac1b7817f0a7614e404d85f316ae2d5411c82ff0c7e001204dcb51048a247c47680f7063613944aa83e480c73b8c1678095036a018a04acee3059e1e0c77184b30895023e545802a80d7039417c406786de2e0a030c31d1b1e2d3c6bd85fb15162af202fc6eb16b901763d889f48013) (ReplayFast.packedGroup 6 0x1d4c25f866d05922e1428b8add179e0e9402640258332283c02082770dce00340098333003e23c40c8810b0d720094471866d05910106092807e804b003400081f70e121d4c0578014804700040664017948e041c00b401f80ce220c0228b5706de002c043847300ce3d8c5a885bf01021f347908005046237240008ef7003e2d5c1b78b7f11c6009200fc6e700460a5c0ba82f104de007c74981dd013d007e6c7825d00ee2d442158ddf082e08c45ab85bf13b2342c12085eb0f260b4c097829702ea0a2c0558ee30a2a0dbc7538f750bc20004506806314da29dc03c8009003e08ac16682c71272011c0b2806d0132092402088e7147619b44ac86fd0ede12fc034408796ae1f340338b51012a2dfc47180a10dce021a050c36f0049025604a8a45148e22d403380a1097e042a050cb5706de0fa404087cd07be238c35c4025804a2134373816c812b2d5c04080670dce042c24b84bf00630dbc01840458dce2d5c022806716a2008c1b7805102150116033800516a208c4000829702e22d5c2df855710da0a2c5af83c709ee0dbc0558359008a140c28483e50621006e0778a0d14da01e449c801a810f28b4085402380160004011819280f30b842ec81d28017019c507800b010e14b42378b568037006c03c85d0810f1b9c0b6407f821e284a003c2bb000d00fe3c18acd09c200fa00ccb510462170400c407d80fa01fc0f34069810e2812019c00106b200cc034405d80ce282c315897912fa078404a810700b902560338869142901762798b54807b3b8c02e8001094a2d5c50786cf1266220c01e89fb076a12fc21a8446810706d42ec82e080f32d446ef84ae80932abc37786ed127500f62bb8a9a80532d5c1b58486804700840118b57012a28bc0854023804202045aa4021805208c401e83e3004217c45ab83650a9601e423f83de80430084011810b097e2d5c2a58812807b00f447187cd009100f601480a10079012635c8b54807b1f3411883630146012425f847503322a34085847f09060f8c04183b9018e0d34065803d041a063a024c231014612fc23a8a8d021611fc24183e307b619b404183bd019602940638b550092011c0fb8173169d020e28d808316ad028e1f183de8143008c4be897f12f225bc13b85c106c605b428c80a301c2289a014c38b0052238c3e686b916a900a65ab8365015a2d5c1b285bf004625fc4b7816d08aa1e8c42680a100521262056c481015a0e240858a2d109902b61c68b570d820d645ab85bf02f60312052c51b16ae0d945b040a38d722d52050c0e10185027e3ef88b911c61ae2030c38b00c10076011801c802b035c00a8152804b00945ab40178f66005a02dc05b025d015e6bd805680831acc04f8211038a01042014039808200e201fc041007d018e0208062806b010401a409f808207ca00dc0410035027602083c2813701041b440998082046204ac04114a5023e02083d2811b010432a40858082247a041c041068501e6020834480e305e45ba404b96ae0dbc25e80bb009501b62ee830680d328ac5a7405f862a10ca020c05f0081019604c806c80c30cb44744005800a0002029c48511da0704255404f8f060182021cb5716fa08d402185bd06de1102021c54b0b8500de26d8186804f154c089401180022d542fd8b4f00f22dbc6d18da10022003400980150332022c066808504be087c2af832d16a20d8c47c802712f2078436787a10f5212fc3368b84804f01e46d18da10bf62d3c00880850abe004c00a800d0116097c066821f06c62dbc5a8832d11f21b3c3d488890cda200c5c2401180ce01a403885fb169e011c03c8ea7047200141778c33155a3a4c0218b570bf62d3c2a18047004e19cc1ac828900ce270c0028dc904ba35f401b808300ce270c0028dc904ba1ddc5b88011011e01940778077166e2b2418e81ef1a16220c6ee89e311fd00de0c78197006e0a746858b3700a603bc70580650192077a021ca0d0086025c252823d0b520ed404a8351009e087a021c069155a01e47538ee30bc2019c7908f6300761ddc17d815114da057449c83991eea1acc046897b12de07cc77b8042811b019c507862a80e313b45ab8a47148a136c5b78b7101c61a0458a897f12de078408586b9097e0dbc2de87a309fd01965348e0a804f17ec5a78da1035606bc0e5891506b22d5c360836b047200142fd8b4f05de088c6d18da1045216f4199834b043e024401382730b4e168c0328071011a1162047c6c1047217ec5a782231b463684114897b12fe25bc1a5821f167a0bf423785a7011901e60338079022e046c047407996aa01a411c809b12f201e430289631281026e56381e10d722d52034c5fb169e02f45ab404f80d2013a04ac9ad06a60f8c0c5408f945e1ec4085408d895a12ea041c2190bf62d3a03cc2af12461c5203ac9c516d5019e548800080c31784566405f9522000202eca910001014e5a8842b1bbe372410b80d500ee014a026c9c5155a2abc5ad804c80773a4c2f0803b0d11015e0e48d8f0bf6023a02ac06515d5014e0e48322809f12ac084404d969e0edc1968165012604ac139404b96ae132c40884e90d8222e2022c09d017100e651d80388013363c0044039837e1dec01c40438096071201cc057007100b62e3802c807f0b84233893912b21acc51d81f3042200e620181c4805b))) (q (ReplayFast.packedGroup 5 0x1ea4414801e802f2d5c2de8001019a00cc025400d80ce0494461400b96aa019c489810b12f2258c302400780162d5c0038b4f0179001e373816d00ce001c477800b04761ecc3738b5702f2003400082f104720e2c2a5836f0b7a133c5aa80f5105e20ac5be8043004624d40ce809100aa2abc437819502ce0a1a006c02f00622072003c6e700ce002c5a88001000e05e400c81a700e22d3c0b2819316be0082003cb510016000400380cd0c220d6a003c0051b92001c0058b510856377c68580250bd629dc00480bd16ad001e3e68b51007e17041188027001a001c5ab83e916a223cc005838b06de152c00b827d13b601ba003cb51001600fc053800d00ce00145a888f31dee00a42f0800b013a3b8c749803f1d4e1e0c5668eff000200ec2158ddf1ec637247908d0b042e00941a785eb0f2609fc1678007005a24e44ac8b5500ce3c847ba817d16fa08d451d808902fe09ec542881d126219845308038801b019c0028b511dee00a42f0800b013a3b8c749803f1d4e1e0c5668eff000200ec2158ddf1ec637247908b571eea05f45be8235014e363c0448d0b04ba009403b85eb0f2609fc1678007005a24e44ac8a3b04f60104471800b07160fa40064041950a24c401c847302da11bc507852c804f002c01f8b51052e0a6401388e3065a0e2c5ab800c804f2d4414b8299007e002c013866d00c2152c5ab4027807e002c0008b510082009c479881d02fe08d2020c02108c500fe0338b5e8063259c085402f92d2042a014c02916a22d5c033800b04620bfc244402980ce002c2448533021625fc25f8b5f0085009618e855b0391008e30c88b900d60f7a00fc5cd007d005602b8b4e80273bdc00987830c8a01642f0857080273724015804e80172d54373800b0216019a006c36f02da0f7a005c067097e004c5ab800b0102005400b8813001a2ce4312400d897e004c5ab800b0102005400b8813001a007c5ab81970d82189200fc681169e12fc5ab801710260594000804705e224ec4e2801f00fa079c05b80291229007e0498617065a204c01783d8802f12fc018401587120054006835900262d5c26c81b700f6000437786ed009201d449d4015821602040098b57001a0d6426c81b70f9a2f3c1b784bf170a19b4039807b0b7a066c005800105e2227454d8a45002e0e2400a4017802e25fc4be81df027a1c0c3278494802f0e2453440158dce27ba009c8e30f9a1ae2006c067001a2d3c5ab8aaf0dce042c24e8a2d072a0dbc012400d803e008c47886e700020014180808b047e0664009800d0102002c5078333008209dc5ab836f004a291c42d801714ca005438680af136e) (q (ReplayFast.packedGroup 4 0x29b427282b101062d446ee8d8f002a24e40048a8b005a004c4ac827504f63dd45be803500723e1c3bf8a7f0a1a22840ec83088017001c00185f3036200041ae80db017e174c5ab400380ce1a045ab800706de16f4367800105e22d54033800b0fa20abc35c810b02da238c4dc846f00060b24028820b040204f40cf83488007002c5aa87d1055e3a9c000800316ae16f4367816d06de2d543e889b908ae08e400082f1000a16a404b809b094a007421a806503ba146c27d40039dc60174749803b16ae1b3c033816d16aa1f441578ea70d72238c5628ac113720e14237810b001a136c0cf80a9006e2d3c6be80171556000a006c0070bc2019c0028dc91b1e09745ab86cf02da382c5aa87d1055e3a9c35c89b9070a02bc2de8f631eea000477b8f2105c6342c3dd8665063a2cdc00d88f90e121d4a005c06716aa13545a580010d9e002c753803b1d262d5c11c84ed021605b45578aab154e2d3c6be800d03c22a644718ac5141e27e44bf846f070a00645ab836f0b7a000406b819f0066008a00cc017007a000e0038e0b00ce00146e481e301aa342c0e48b3701de2d5c1b782c90cda02bc2f08f630b7a3dd436780011dee2d54790801b000623e400c80111c1600146e4802b0592289408f88f71a16196c54585eb1b1e017c6ee401991d6) (ReplayFast.packedGroup 2 0xce220c0008ef716aa019c0028dc91e42001c705801105e208e436780030be63d8c0058d7b03c603545ab84cf0b7a095c0478099011a0214771897f083a003c02988670b4e342c16f89af06de152c1c581c902be14dc59b816f124603bc7498ea700b628342f083e50a72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400820040000008000a0000000000800100080a0000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400820040000008000a0000000000800100080a0000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400820040000008000a0000000000800100080a0000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 79, 87, 100, 115, 157, 159, 175, 202, 213, 219, 230, 235, 250] 0x40008400820040000008000a0000000000800100080a0000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)

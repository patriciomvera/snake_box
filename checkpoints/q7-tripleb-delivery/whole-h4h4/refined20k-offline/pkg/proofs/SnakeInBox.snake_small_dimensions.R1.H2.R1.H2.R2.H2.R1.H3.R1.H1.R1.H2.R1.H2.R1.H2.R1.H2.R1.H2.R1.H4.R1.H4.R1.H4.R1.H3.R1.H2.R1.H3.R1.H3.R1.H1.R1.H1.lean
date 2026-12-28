import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16c6d129c)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622bc56891)) (.fork (leaf 0xee15c29817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1857032aa)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe616c2b853) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1d22c454889)) (.fork (leaf 0xc214427811) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c32863) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625449883) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a23346284d)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1161f7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bd)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1742a845) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39857) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742d855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1508f0)) (leaf 0x16e2bc53827)) (.fork (leaf 0xa213c26849) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e22c457891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18bf102ae)) (leaf 0x1da2f45682d)) (.fork (leaf 0xea1742a853) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1762b45588b)) (.fork (leaf 0xae15429813) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043f861) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c23827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10e1a1) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16f6d729e)) (leaf 0x15e2a4538a3)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2c45682d)) (.fork (leaf 0xe615c29813) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b434865) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf616c2984b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a214427811) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2f44e895) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de2bc5382f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x151872)) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842c821) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa1642a845) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc33857) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x114197) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742d855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023846f8dd)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb615429813) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439865) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043e841) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee1642b817) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa334628c3)) (.fork (leaf 0xee1bc33827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f86e)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b6354698c3)) (.fork (leaf 0x10116f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1a616c2b853) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d432835) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d432863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2dc59897)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xe214427811) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x102131) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x63e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1d6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(finish h)⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1736df2a0)) (leaf 0x1131a7)) (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e22c457831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18ff1862e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1742c855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc39867) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda19422825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x10d1df)) (.fork (leaf 0x1922a444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 63 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1548f8)) (leaf 0x1d62b45588b)) (.fork (leaf 0xb615429843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc778df)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215c29817) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a324628c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da39471865)) (.fork (leaf 0x15e2444788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda1341680d)) (.fork (leaf 0x16629451883) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1706d929e)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822c457891)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219c32849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15787e)) (leaf 0x1da2b45282d)) (.fork (leaf 0xe616c29813) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x114a27)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5b036)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1538f6)) (leaf 0x1762b4558a3)) (.fork (leaf 0xae15429843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043f87d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61b435863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18e31461883)) (.fork (leaf 0xde1a433827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1d22a453889)) (.fork (leaf 0xe214427849) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12e25449883) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b9)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1d42c855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023846f8d1)) (.fork (leaf 0x15626c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b43282d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1558fa)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xe615429813) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1b432863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f460881)) (.fork (leaf 0x1be2844f897) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe15c29847) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62744d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f22e45b839)) (.fork (leaf 0xc217c2b81f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16ced229c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x13e23c4580f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x185703604)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xb615c29813) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d432855) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xbe16c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1a21842884f) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xce19431843) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17a2844e895) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bf)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba16c2a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x172ede2a0)) (leaf 0x34c3985b0a814e28843026)) (.fork (leaf 0xc21442784d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19231c62889)) (.fork (leaf 0xe21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18c7112ae)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ea1d432835) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea1b432845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b616c2581b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x154878)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1a615c2a853) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2744a893) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f841) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215c29847) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744680d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16fed829e)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437869) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2ec598ab)) (.fork (leaf 0xfe17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1da2c45682d)) (.fork (leaf 0xe616c29843) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d432835) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1822fc5789f)) (.fork (leaf 0xda1a432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b616c2984b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1be35c6789f)) (.fork (leaf 0x13224444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xb615c2a853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec39833) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3346284d)) (.fork (leaf 0xf61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744681d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de2fc5788f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x1722a453889)) (.fork (leaf 0xc214427849) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439853) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0x10218428821) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b232462889)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d81d) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b7)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1642a815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc33837) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742d84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623c45883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15587a)) (leaf 0x1762bc5588b)) (.fork (leaf 0xe615429843) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf61742d853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d893) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f8ee)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1568fc)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe615c29843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1a21c42884f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de2bc5388f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 87 [83, 71, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x173ee02a0)) (leaf 0x1161a7)) (.fork (leaf 0xa213c26811) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842c851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b3)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb215422815) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x116a2b)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1816fb2a8)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf21642a819) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043e861) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b23544c859)) (.fork (leaf 0x106a0b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d857) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2444788b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x150870)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822c457831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd219c32829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1578fe)) (leaf 0x17a2b44682d)) (.fork (leaf 0xba15429845) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xea1942a835) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b616c2981b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x105139) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17def42a6)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c2a853) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f879) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3746684d)) (.fork (leaf 0xf61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a631c61883)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x19222424809)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1722c454889)) (.fork (leaf 0x1a214427849) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439863) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c32863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43d875) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13a26c4681d) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bb)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2a84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xb615c29843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda19431845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1722dc59897)) (.fork (leaf 0x1b61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be344678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e470881)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822c4578ad)) (.fork (leaf 0xae14c23817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd62c18c4d0b090fce5098abb151d0fc650d825087df2f3c1f68c4b080d0fb62058bce87d709dc34043e3867a0c221efc97913650eee1dd83b5049d02562ac8561012a163412943a3878a0e8a1ecc8a507ab2e2c5b843b3862a08d418243b184520c221d7c30918760c0a1d6c9eb13ca09521d5c5210c650ea655a8abd17bd0e9653283a4874f112c226824e83eb07d451c83a594d209521d1c3bf049d0e8609a813704a50e7e2248447049d0e665e682a7184e0a8a1c4c9df179d07d65e88a3503ea28e21c1c411082e094a1bfd05520c90b6616c8eca86fb0b64764437b85b23b1a1bbc2d91d890dd616c8ec284f709ec6f1437384f637821b7c27b1bbd0dae13d8ddc86cf09ec6ed428f851e37521b2c28f1ba50d8e1478dd086c30a3c6e7435f851e3732148c2911b6d0d761488db486b70a446d94359852236c21abc2911b5d0d560058da686a70b546a8435185aa353a1a5c2d51a990d2616a8d4a868f063c69742b98572347a19fc2b91a390b3e1678d1085b70b3c68742959a020b6c14a8cf286670b6c6774331979226320c5cbc7031502f65e380bc813f2f0c04f431b979602dc187c50f024d0bbe43d8c7710f10ba6221824e85cf2f3c2f982e38736100a170c12b17950b6675f80011d810b465e58bcf00a2102c027812a856f2f2c093802d02590ad66938d29052f1d045e840bb8eaa02ec5e642919b5609746d6428f9b92372c0c4c811179a06245e9427d9b7230846dd41b79bca06dc6f3427b9bae09846ec411b9b2e365460c8d6a822735fc0898d808017002c6c88d7f1b020644005829905aa364408d8d411aa2358c00582d5031e364408d8d931aee35e46b58d5f1a9e0b8469f41919aaa30546ab411b9b0235fc69b8c091a71002e171811b05aa354c14c8d4505a234d415c8d25032209f41478291052e09ec005906320c232d2005c00b198509ee13d8cd0852f0ad466d4291852e33a2147c29119f109f613e8d0883230adc68b411b85aa0a640c782b9059e359c6b48d551aae35446a08d431a6e34e46988d1f1a22046c14a828f19e233cc6768ce10322337a08dcd0119f633f408d82d885c70b5414c818f1af635f46b582dd1ac635446a182e19a5e349c6008d2885bb35ac6aa8c111aad0b6e16d8cdd04ae337a16dc28f19c10b663e18bca85ab351c12f8d488533063c1688d32831f0b5416c8299052a0a3c6818d0519fa33c46798ced19c2063c66f42d9859e344a16ac2b91a410b4616882cf056e3452168c2b91a450b3e68580031a190ae668c82591a350ade13e82991a0d09f6148827d19ed0a4614b829119cd0a5e15a829719b10ad615a82b720c2417c65942b78016330215ac27b199d0a6613e829519e909f6148827d19c90a4614b829119ad0a5e14b829920be41746584299801632fa14bc27b19990a5613e828f19c509f6148827d19a90a46148829520ba416c6574295801632f2148c27b19950a3e13e8cd3051e0a4482c905719550a460058cb8851f09ec663427d84fa0a3c82d905919590a3e0058cba84fb332413dcbc71989002e5e18cb680130024635800a84f30024634800a84ef0024633800a84d30024632800a84cb002462f800a800f0024620800a800b00145f7800684c300145f6800684bf00145f58006800700145f48006800300045f3800284bb00045f2800284b300045f1800284af00045f0800284ab2f245e28bda84a72f1c5e18bd884a32f145e48bd6849f2f0c5e38bd4849b2ebc005424b974e002a113cba50015080e5d1800a84032d5400541fd969e002a0fdc99d000d07d64cd800683e3265c00341ef932a001a0f3c96d0005079640f800683a7206c00341d19032001a0e7c76d000d07363b5800683971d9c00341c98eca001a0e3c763000d06f63b08006835b1d7400341a18eb6001a0cfc71b000d067638c800683371c5c00341998e2a001a0cbc713000d0656387800683271c3400341918db2000a0c7c6d70005060600386d5000905ee00386d30009057e00386d10009057600386cb0009056e00186c90001056600186c50001055e00186c30001051600186c1000104fe00186bf000104f63548008824b1a9c00441238cf6002208cc60d0011045e3048008821b145c004410b87620012084c3af0009040e1d6800482030eac00240ed87520012074c3a7000903561d1800481a70e8400240d1873e0012067c365000103361b0800081970d7c00040c986ba0002063c357001103161aa800881870d4c004409d86a2002204dc1a1000902660cf8004812f0674002409583360012048c1990009023e0ca80048117064c002408383220012040c18f000901fe0af800080fb0574000407b82b2000203cc0d5000901de069800480eb03440024073819e0012038c0cd000901be065800480db0324002406b818e0012034c0c50009019e061800480cb01fc000406380f20002030c0750001017e0388004809f01bc002404b80d60012024c069000900e6033800480630194002402f80c60012016c061000900ae02f8004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1a9651b8bd0831706240c540bd817202f2351c00106d11a7e51c8bd08d1f278c5e7468193ba2f3a28ec25d02c10996132851c8cff0964042467d84ae00ca2bfc57f17a5185e2c38bd28b0b16145e945838b062f4a0d1c261034509a613486168cf709743fc42a185422f32151c2a317990a7e14f8bcc854b0a945e64405880a2f3a33cc279176110362068bce8807100c5e7466d80122ee2094c1291795049e0938bca8cd3096439546618f9a2f2a321c7d5179516663e78bca8b271f445e5435b80121aaa1a5c5930b322f72167cbcd11ce1002070c35b01c2367c08d8d951b2e36843f18bcb1b0236146b782cf1aaa03e46ab41919aaa1e4c6ab40e18c860d2c6c08d7f03220d2c6bf864301c20b3c6b88d59069215e415a833f05b616fc1998ceb17e633b20c8cd6b1ade064416740e19aaa03846ab465f8452196e19b830a8cab2a743c18a868ca30f241e7824e8c9f03d4078824e813f0a5c04f464d9c2e221470c452d8a5a093a324c0090d221aaa096c12d179516fe2df8cfe86970d2c6c4447388e640a2323c473204d190e1a58d8a856b0ad469545798af234ea2e8c3c1076e17445894641979a02dc1a2829c8c7b401480385ff17a518b61388c2304e918ae2fd85ed17b918964c28a3c8c473cbc20c8f308c3f39a44768e6a8c373dfc5358f808c3339a44798e6a8c2b2a8c5434613856e094a308c3cb150d183e449821f04aa0014129460d9d4a0cec751460b9cee39e47348e6b1cba30f472a46099e5e27b4798460194de2f7a2fcc8d7179917de1cd85868bdf0e9c31945eb81ee1a5c18545e7970a2dfc5ef45df979e0edc284850c8bb32d1458945d1968a2f3a2e7c3790b1a15722e5cbcd016e1716337829c8b872dcc2c0ca0117a1142e0da8313060d102637489b2868720bc41a825086770cec1a18bcd12b62f2a1aac31906010d460da8300868f10245e742dd9086211412842d58b022f4a14cc5fd0a150a4612b86de851f20fc41c825084fb2ca44dd427b94122814128413197960b846038130831f2ca428b41139e5e10a479841119512327c542400b84fa170c13d828f0572371c1488351068e002c0c7829905aa369c6ca8da91aaa0b740888d571b2e1e6469441119a5e350c0898d571aaa365c6ca8d371a7204443dd8bca8227354469f8d4f1aca35dc0898d8c868f0d1c6af8355023635ca1a8c35502360d446bb8d8f001636a22e1c1b71be109f67018e010b8609f46f945c38572370c1b2837306bb06dc6f742b986ba170c1a58d8f05720d446bc45c39b4a0d2c6c48d7f1b02368c6cb8c1b1b290d2e15c8d751ae60b74167c2951ab50ae614a83471ac10a561a585c30b8a0ae416785bf0529171615a8d2c8b8715e469e45bf8b7e2f2c67e870919f516fe67d805d19f916be75880071d6516ae77580051dd9168e2d18bcb1f5a14547d545a39f5611347d6459f9ff62ccc7fe4597a08a09e48234353a09a00248274351868e35941a98579053235021a3c3510b2e0ad41a345978af234fa2c8cedf17a60e7476e429d853a2f322bdc42d07e22dba2bccd37017234e22b8cd951b2e1fa43f382548adf00041de837106d1159e3b986e50dbd155650787350e55154656b89908a973f8c2cb8fe4833f21d40e8819f04a915165e88545194228ea0e6cbcb037a07343e7454594662f42110c22117b9074643881d110e9150e5e6866f096e15065e684b5015e094a25bcbcd02fe12da293cf7f1f0229d45e8451b96de32845ba42e9887e0ba2153c2a71799146603c807304dd145e58a8c8f163914464a887cc8a1b2f3c1c1825300a20fba06ac48901aa123a285c39b0af9140e5e7850f09f3015c20144f38fba0952278c2ad09df05bc13a44eb8742094c01f810e89c7061414e44e1845a021226fc5d70a561562073c58d0b1e094a071c0e301ce093a26ccbcf081210345fc844d179513564f889fb04a9130e5e889851532281c5c384b8897f2f4451c8c9b147506b65e587d1035a1f3225cca3517a112de15682a4896b0a74151808b09670abc12944b1874a122c24fca7314ee095224ec26f17fa09ca24dc58f02e2157224cc58f02e2157a24bc33d034e0eba243c39b179d12165e983910b1a120e2c38c250b01120655b8ac117bd017602e870b179d11fe1c884a9091511f63f587ed17bd11ee041825287e328741f8447994362a1a23bc777152111d63be8a1d150d11ce8119025171a2f42238c3ad04aa25d44dc446f90f231cc43b4407880e2f3a236ce1d1c6511ae73482b31cd511a65618a9088cf25e451d412f825e2f2a232ca3d17a110be5ca842e88c7403c134901087ff2a8c1ff446198720c0222fc1311795117612a897f147904ae4aa895905c102ee5e58c05025502e605c80bb1795116e7a98f6688b320ac5a28b1688af3ed41328fb688ab2d1458f444fa05e113a229cbcb067a04aa228c8e1179909de13b9038889f09dc81b444d95a214445e7443d860630dc17f443b8ee21caa0c6c607031910e643f888317bd10de7f185911fc910d64f18c7713c109de8198277206910c62188bca886722d445982508817286420544318f9a320c3e7442f97322f7a216c8b1115e0942215c82b163d102e50b825088032f344708c9511b10ffe3bb8ac315110ff64388c8b10e50fee4f389e917bd07d60fa8bd087ef2874458877d0e55)) (q (ReplayFast.packedGroup 6 0xd043cb47c7879a0f1c12747c5847a08fc12747c3846208cc1274389979e1a0464e838888b32cc422c47c19c2e222c70c47bf905621e23dececd130e3b3a3cbc58b0f2d1ea647287a88aa315445d047b78f6e2f4a3ddcc7113711ee65e7844d0a0a1a043838bca839b073434f47b7872e120a3d5c7ab17951ece12887fd0cf51eae19e81268f5323ac5ef47a59eee3e2a043c0870cfd1e8e0e082fe8d1f2f3c1d6825513121a3a3cccb25165e2f7a1a1c34316291e5e2c48bdc8f2b0cdc5e547879c8e39723bdcb310ee326d464b89b68edf2f2c5658bcb0ea61c1c330476d85fe30ac1824199936606644dd445d97a207d41d2873d08b91dae37687dd0f691da61d2825512fe1a9a3b3caad0de21cfc49b87ae8ecb21041aa431186220cac1824763979603dc19e812c8ec324b43ac4641979a19bc0c386408ebf2f2c07b8337024d1d3e128874f05211d76331867116dd1d6e1ce8a5b09111d66413891e83b3076460f81de8eaf070c0e282e88eab1b9c148474f907620dc128474b8362093a3a3c0b9016e19823a2c3350615067e350868103de067a360c5250a46093a072c44301ca1b023a1c83d168a2c4a3a0cbcd055e02bc15047398e761f6c3d9473392f61aa2296c833123d14ae295852c8e630e5c351472f82e20772396c53b0a72093a395c5e302ea075461481d68e53081c10582528e4f03dc28284d68e4b20cc5988b148907120c5e946c1816a02343604723864205a40eb4721970e2dc238fc3d107a6093a38ec98b0d511c6e7c68f731eaa3d7a38ccbd1153212e236ecbd30b16196430b46d397a619bc0c2857c8da33d6c7ba46cf9eb63dba366cf351e950cfe19f8f1e8d973c2478f45af9e123c922d5c5af0b551a767378e828d3739bc74446779c863962307ce431cbd0d9e1b38e32836f06dc707460d9bee383a303c1b71c1116466fb8e0886eb0d843698f3686c30cfc3068f20867f164419f836106ea3b522c8c5911e150cfe2df833f0da23a6a2dfc59f0d9e3a122cfc5970d9a39c22cbc5790d96396a2bcc5790b7e39122bcc3670b3e38d21b3c35f06ce387a1afc1b706be382a0dbc357036e37e2019c00f001a095c02b83bb006511ce44582170c1d10ee50c873304b2229c3a7843a870b181c1c240bf8cee02fa166c69d0599089634d8224852b0a5436e42db852a361416d85971b390d5e14a83570af2361a231c46308e51b6623186d88dab1b5436c47179fc23faa38acfdf1fd51c4e7e38fd08e233e741bd470f9efa3e42386cf7b1f211c2e7be8f8e8e073dec7c747019ea63da237dcf2b1e811be67968f408def3cb47a146f586de3c5216cce8f05b11bbe74882d88dd7399c73d46e99cca39ea371ce671cf91b8671d8e4e8017002c71546df801638a236ecd8506ad0a5636e82951ab91b766ac8d7086a740f41a94373a0760d4a1b2d03d20810d7681d904081c30384709433381c23842005c0e10016385215cc3331bf5038636e835d06e60d9407082b91b891b761998dfe8db70ccc6fe4353a07e0d4a13bd03104ed11ce81084728db3407c2394647a03a191a36bd01b0c8d118e7fc84628dab3fdc23145159fea14522d1cff30a290df67f8837c86f73ea41bd43779f4e0dda22bcfa508ae168c7d7445788ae3ee2369cf1d0c1b1644783436f9db60dba1b5ced906d50d8e76b83628b573b4c1b0459186ea18342d58ed10b223b822d5c5ab1ddd183677c8efa85b33a8416c43599d3e0d621a4ce9d069116be74c833e86eb1b441ba85af1d2e183475345af8b5e3ad2368ce810d9f39b4366ce570d9739042dfce310b3f386c1b3ce0706bf06dc6fa43579b360b6a0dbc597036e0d9c1af8dbd1b320d5a0dbc1b71bd1165e6c185799ab235b215acced05690dfe67582b486a70dfc1a9859720950d4e1a9905286ff0dfc2bc8597209115e61a9905088c7118c806859f2005118e23190168a2b1454805859f20011456231901486fb0df4804859f1ffd0df6231901286f70dec2d18fb286f7115c7de437786ee168c7d8437788ae3eea1b7c36f06ee164477443778b563bda1b7cef91e050dae1b5836f0b223b9a1b7c5ab1de90dae77c8f0086c70d8c1b585911dc90dae2d58ef286c73be477f436186c20d8c2c88ee286c716ac77843619df23bf216cc2d906c2183475743618b5e3af21acc37d06b2183475643598b5e3aea1a4c37b0692183475543498b5e3ae219fc377067e1834754433f8b5e3ada199c33306de03846e08362866706dc6f642db85b60dac1b083591b7d0b6e0db8dea856b0d242bc82b5067e0b6c19985be889b113428a8bca8b8718fc32985c2896b12d45e644e184b202c427046c9862605d413946019efe3e0429386008d8f06d41aa408584b2023404246c597a6198c2fb416184ba14940b581608b0f096406c80b10109155612c85548acf095c2b3448797a62d1c5a284870b0d1b0e12c80b501091b0612c84e086d300041b8852306d11afe12e81bb03060582004c00917711af612c843a87ef09641fb434d86760d3235dc31507611ae62478c4d09211ade2498c0709191ad63d88c7b0f6d1ace5438c87151d1ac61808c2d060902ee05d812e886b10d45e740d784be035a2bec57d17a51abe46f8bcc8d5b236c5e646ab91ba2f32003c00712d51aa600089728d4327645e7427984f21a82353ca3b17a1) (q (ReplayFast.packedGroup 6 0x3224356498397a6163c0bf87f093032f2c19b812c92fb06bc0d9824e82ab0a3c58941518f2e05440aa80e692f7040c129497781ce25d6136807104e525ce5e68e530c3e397473946b980ee1ae2495cac317951e163c2892a92e300f44b7c20b03c125b65478c85150920765c5881c89670ab425948fd81d61ac243ec87d101a21e230cca11142a09421a5ce691cd6186447e8bde827304e409d834b0741182e73c860b1ca639724b5c307181e0bfa437cbcf068e3124203465d979a0cdc158865d016e0a8a414ca0710dd038e12780e30cf91b9638288290dca0a424b4c44d15860ada4b3c2950fa209522cec59d17b925965038963953a2a1a2b3c8290acd138e5e6866f09c5087607789608433086410e8bdc92c302cc33f495f81b2036c127495d89da2f724adc8e71f99256639d82548b0b2f4c2fa85848e330a5c38c4953915a252e5cd8b788d6f0e7435b49498e6a25164be8250891b123c624848c88f7077446d847a9287014405d494192521cfc3d7493d8bb624f249fc0030952094a49ec04303ad119e5e88a9908cd24e60b6826c926b14742b6855e85432f341528c05054124ce190826c925f1e0c495caa3150d249e5988b1e924700ac0984921979e0d1c20684d917f22a143c78bca923b0b840348126922f244c15b80d504a524565e786091e7107ee5e5812d017602ac02880e6833326ec0cc81fb04a9244e5e58135015a04b210bce171c32085c10f8252921f143c485c0b7091113ce3ed84f292132a8c544490784da024413849058e0e164a481c13902762f720b2c165120305e428e48ff8216094a47cc58d11eb0de42ab48f180ea01bc13548ef82ea23b601d88618366075a40fc63f0f45206e34b87208e232b0c3c78a848db7098412a46a597a22e2c40f463d97a2206c352437f90c21c421bec37f06f9115e43084568b5718f436d459f8f7a16aa1b1c7bd06c50ad631e82b50b3e3a221b5c7bd06d51bd63de86f4866718f419942b98c7a0ae20dbc2b50c7a06da070c63d01c10d8631e87bd056a0d8219fc2b50c7a1ef419f45978c7a0ad42cb4375856a18f43de83751e95181e15a863d0c0d16fe31e82b50b7d23ae15a863d0b3e3a0a1b3c63d056a0d9a1afc63d056a0d7a1abc63d056a0d5a08dc63d056a046a2bcc63d056a15e472f46e180161b8236ac37f0da9118e1bf84628db30dfc36c451586fe14522d1c37f0b451c4e7e0871286ef21841bb437b90c23e7c1bd48e99f823f0a473cfc11f892396558867891c7261c5e848e1830a147235dc3370d75237e12782e9072e122246ec9291185236e0eb804903b923660dd81bf049d16d62da8b33162d235e1838c17061123565e88251117e25e425c47738ee620fc3aa48d18386071412748cf90821762465c46b1ced23262268ac3157e2f3c1cd8488918f2f2c287812d05c202cc02b824e918b0c640da81d69187254441e891e873b0e745e948c18d4a325c34f48bf941a283c12848bd9796037c09648bb81da094a40eca9d103922e673482c71cd522de25184ab17b90ef61de83c3049d22ae4568b9b16dd22863ae866f113722b45e646b1862a1ac244cc1af06a91f8e6cb87e31b290a7e5e6866f030e0a7a448c1c1066a0c1a446c33701ba0c12444ca9d0f022a1a443c413082a2f72441cabb152122061c1838f081921fe4c38297097121be54c8a8690db024c1578274848722744518bcd04860cd4184486b8c463c8c434cf051e19219e79c8f3b0c463c14365434396620d0a432c3af0a35218e07583150d2e1ac236fcb291639002e31e86df0016083c702400b8666002a31ecdb902ee36ea1bfc63d179e2d1480342b5856a1bcc1bf47bd8f7a2f42430cfa315663e823b4c76917a1217e06e81b3104d216e0da88558be61732429cbcf15862062428c3ad09aa0fba427c64d1be521265e9839b108f17cc2be4845806e175c397c17503ad0136406888b10f100d602680350cf90a6614c8bd2840f081c397483583a20eb2418c44d157e124a417c39b0a02124a416c7890f1a09420f4c823006e07a40ec482780ae208a412ca131041208e01b867c90432e6c5b947e1973619c424947df8fbe1f845ef481f97a2261c40ec73f0971206e63d846490332f3c5a28707051e067a40bc5f50b991fae59487ea902b26e44dd86f31666075a35ec74d0d7900265cc8008902714045e78b450f712046598842a9017070419e843c90132f3c5a287070d41201e37981b30cf91ece128828f10121eca402c3950d45200e01d867c90032f2c3a984308fff039c1fa40878152021a0e6c6350c65071e0e381cc8133026412947fd90fa203417747bb8f7626ea3fdc41f04a51e8e3328632814f029c0434599866a1e8a0e3c1c7034216623fccfd91fcd0b6e5e9817d0b1e0fd214ace6911ee39aa08dc29502360b6a3fbcf0d1e45083e70b820f1c311fd67bf84af1f011fce337839b0912317424a47f197a60b5462585848fdf2f2c05b81268fdb23ec12a438197a2261c5e183808fd72ccc2fc47e59c2e224c70c47d98ce2198c5b947d79c7e391a167c2cf179907965e6880d0d5e079443c47d582ea09b23e9c63f0c651f4673488fb1cd5127e7bf849f1f0117e60ba855e83a71aac0e985f880132d0400447cf96622c520e5c465039612e23e6c3970af90b3e40682ce8f9725e435447c9865e) (ReplayFast.packedGroup 6 0x97c53b811501ce09942bf81190c062f7430283eb044a025c1114009814619643ae866f15ee2bcc5148237179a039c36488d70aae025c062833b07ce094c40a84a9137e279c248800901662f7c04f88f30141028e282839d0d6e122403688bb095202cc0738107013e155c05183e70701028605082cd05950e061c2838090a30c4c0ba81dd03ae236c2828aa301ee0a5c39d8a291176132c2668461060628f45e6833b03da23bc012881510a2270c406888b10e522ee1ce86b70a0a01b453d80e7179a1c4c329826b0aae025c45d4a298eba2bb411b8a2896032f4439f8afc8f7b06140b043498f7a0d222cfc7bd0b3d0d663de83588ddf1ef437742d98f7a0b621b0c7bd06c10cfe3de833e86eb1ef41ba4af386321d745768b01046e194c0ba88db03ae09b401b8af296031d746498aec95fb2bf45e84aff94362b0c5774afd971612e257cc6c10fd52bde338875d0cc62ddc11b8653171605d44ba4af599262dda4c6c77713192bce0498719011a039c3298af18d82157a577c77715462a42576c6710cc62dda575c4e3047a2f3236dc6db04a519f65a2828f163d0206041808103b903d607a80550cf91dbe07b87790edd2ba65e78ac3033d2b9e11a8315144d2b965e58ae3816e26020aacb4502a92b865058bd095bf1134418806d12f50a0e14682830c5901b6249806d09112b76174824f0e3e1cc21eaca0707a91eae5e5805b0f552b6e3ba8929123d2b660ad81590e0e28da042c23b089202cc0424ad782e6163c2af4ad58c363daa3ebce770c16187c3eb4ad39796016c0984ad18c7e198c22082350c652b3e5038bd091231bfc3bf45999122303c2cc4acd8e0e25440e84ac988d639ca3b7c76f12aa2f2a31dc63b04f12b1e54c8a8e95673cbc79881130ff507d60fa8bd09563001412a4959979a0cdc151808b0539211e5e988470be6023e0478616855b0ab413941f592b207d2557c3370539211e4238bd295570c4c4ba4aa980ea0a8a4cec0ab13392a9615882ab17b92a86055845e953f2a643594a9b90820c4c51342a1979a0ab40bf82a0952f17cc58a4a8b979e10345fc8346950b2c8c59f8b1e95072294453825095033cbc26a8f3094ff2f3c2fe805b0805257627a895c8fb71e543b647398fb631b439c4a7b816e141424447bd9d2a0c9474940e18f7a038453a8e0c81c303847124a759c2e38646198e0494e33d1c7a28a0b17a11dfe3bf875494db0c4c07b81b50cbd299e5e7838d0926040c1f64a6593da107c5e74a63808a0c840ef4a61805e00ac0ef4a5989ae13a426e8bdc87170e2c35149a7979e016c2848402934708341048bdc8cd31cd433442719346269c13880d694af2c746468b1294a72f2c28282b685332f4c14c85fd0736293e630857e949703ac18c846188c20c0a4b1c27b12c526464c8896317a128f618987c3060128ee4bc827b0d5128e63c983f1150928de14788708e8b08a43a2452d929e1dd42964a359f0e3e2430d8f6b0d9d1c265a2842a80bb1c2402e8bca9467281c5e84a31862a03ac18047db8e761f6c3da480197962b2c4004a2f940e1baa516c0f7101528ae73482c31cd528a6329826c944f0c0460983068dd72e1c38946e38dd61b8c7348e6b1cc2395461e8e5294472a645038a9093f30c5411a830a91cf004400b82e907261404244471396e232545bb46bf82da1afa309cf2f13f23cc21bdcbcb05d2141406a8612809315740ee81d70092039a1b1c37b0e250d261a4836286670ccc71247bd81c2389a22bc8e71f9d0dbe22b8f831f2d0dae1b587bd06de3c5a510c36b1e2523a61b58f1088af115c47443779f360dda4ecc0fb13b1287e2ff8bd28ef303e43bc8bca8bff17fc5a58bce8f2703e43c98bca8f2303e43c88bca93c700544f145498a9215344bb48dd8eea237250cc699062a03ac0e08744939b1404226850f142a2f2a413ca011399036e06d882690472f4c5a28bcf073617fc2be47b98a021ee23b2c83d0ec91d6e338875a8e3b285c38e473380aa208a2b3c6ff0acd167650d87328a973f8c7f2854b0b3923064608bd08ea308fc07d84430d8515be291843f072e15ba306c5ab0c190fde39a875107ed285654e877715150e661cc8bcc82532f2c0978c13025128465c58b7294132e6c5b945358a6a14dc1274a0391462dc24ffc059080527ee37689b893ef2534456876093e73e641bb46738ce62dda4f8c70710e127a618b830d17b9278e396880493c32cc437889b293bf2e1c5bb49dd94022e2c44e882093b728044e649d981fa093a4e9c0eb021d1dce37f877287330cdc1cc49d186761db23d1c2410f4527365c5894b913a252a4e5c52f0a62093a4e3c50909ad26ee07d867e936f03bc079824e93272f2c0968bf7025d0dfe1bf87129047036c0d488228847108c4c98bdc93630d7c1b3846d041e381222fcbcb025a2fe422f427180ce01ac13849af9f0e26b64748f9508ad26a654c861088a72f2c02d8452934f01cc03c8270934701bc03a8270933b008400c8bcd066e12d20a1cd971b2a050c3f18bca93372b0c54249939e5e264c79849999e36274c78c44239e623cbc21189978c122f3a4cacf2f18aa3cc2213c423084e2f724c9c9ed084e2f3a4c8ca0b17a1263e081851904a51a065e78ac30e0e1a02330cbcb158619824c6cac313132a74548498783be2fd40ee46ad8d56)))) (q (q (ReplayFast.packedGroup 6 0x21f40b08a07153a1de4543487d96e208dc189830082c316a42db8a711376058411b8a0716e10136026887d03b929c60ba87ae82c3058407f85bd0b720c4c1804a37955a23520b0c0fd01f616dc0b08231155d05862d485b702ea1ebc07f80f7179603f407d89bb0b7a16e450f850b06762f4c2f985f5179e1c1c5388a0f141a28dc0c48160955f2b745e94a718b6e16f453888e1179a1c4a538c0fd01f616dc56e416182c22b724ddc0ff0b720d444dd8a9d140e1de454349bb93762f4a452c8a5114e235232bc657039926ee11a84410b6e16a42dc8b390ad21f4a1f5c83f07d526c67bf84a51f01242e4fe8abb15191b5e36b844e91d718d431c8bdc91872afc546481393fa2afc50a40ff8f0603fa3d7c653170e156207fc0ff1252228c50388c30ca903fe50380fe8eab19bc5e94701955e242a07ccaaf01f226c2366ca710d990ad607c8aaf05691b86538870088b729c422d41b781f206da19fc0f9155e0cfa2cbc0f9155e165a303c0f90c0d16fe07c8aaf0b7d18c607c8aaf11d50d9e07c8aaf06cd0d7e07c835e823703e408d446d955e11b22bccaaf01f215e22b6caaf0dc1002e557800b1c76394213bcac904ed113e564844e8ac729c47a744b9955e38e211dcaaf1c6d08e65388f5081ff05d42d485bd01fe0c9449681d7155a1bcc11c8325125a05d42db85a9167a15643298b25115a2f3411b85bd16ee19d40828bd2847308ec11c86530c7e2dc211cc5b70b5216ec2ac8239130a2ca401d89b2847705d42d485bd064a24b446d85b7097108e62ac85630e4218c411d8239049e1a8c2b58bd2815302a404489ba89731d042b1897501ce2f4a082c55d0ada012207fc82902ea16dc2d485bd143e230c11b88b3115a22d45e68b3d0aba156441e8653155a05d44088b1f0626075c46d80ff052e09d415780e717a503fe37987af0972235407f8105133e1d543b9881300ba02ea59eca1f165220f458f48c38b72230a3a0c6530c7e2dc22b6c56d0e81082618f820903b9230e41e88c3123e2f2c4a68a6d17992cee55686f30f5d2ce60ba863f0ac52cde37f8a36966b2a743c18a86806700ec0194b2f82d6147207ac03b01e92c960ba863f0ab10dd63c1891e86c32abc53880f906c21b345768374963711ac7294b199cea38fc33b4b1192ca2f42587cb8717a12c2e5038720833f1c1c0d6819e96131c1c5a28874960f2f44075879110511a6e34d83489607010c5814b0596662c52581c16b15ff178c0eb4af796522c52482cbcb1586241204dc10b0136094a579ca1115e52bd60d68ae882c705e40b1851c9423281c5084af3940e2dcc329817504d9226e337889a95db3c644ca8f1a95932f4c81586712059182e731860a858f0eb426a8bcf0be60f2c1cd850108190b0e16382c304a52abe71682371c5d232e5e68e551cc2232a514c561184615724f3c4b30c5927163278bca93871a5c5bb49bf92b63f6a3a5c1b90e9525de34e859e92930cdc4db876c8dcb1e04372490f8922302c249490b81f2085c0a189b091eb0cdc07b876c91e718fc13948bb866e06d418c80dd0d2a0c2a439c5290c7e17e230cc2510c321aa21abc0f9179635fc3f1835e854f12cc153419186ae03e66aa8d57032203e45e548619c9239745644851953209ec3594843816e2aba40ec8e91e4d17e62eb85f8900f093c3a6c0b509110af61c182bd110d0d5e1ab811b0fc636023a2cbd11532119236dc1c10e891ade5e8863d129212fa334c8430cf50d46189823506a11816471809e8c070de42e78c230ac112f601b8860896312a453986da88f300f401781d487d71c141f544718cde242a1f5c7810ea90ec61cd866f121d0b363c98aa30f0a2a4407b892a84070d247398e86801300245a28b1302aa20fc1668203179a10b450e83b10e9a2f2c07b878487631e4c3348bd0840700240aa877d04050e1631886290601080e5a28b13107e00241668bcd085a05544208a570e86145c5e98202849b025c1294203943a09645e8873512ca2a744c68555152202e42268ac117962a743ae8b3306260e045b88b6f07aa1c84329824d040605d446d81d7070a009c01b80250252201c591847d0f690e1636088df0abe08c44bb4381846a1a5c51342cd8012055450e82cd17962b0c57742cd8012055450e82cd0f2603dc5518a86859b1d0c19b8b451626210412542cb905a266a004c743119e2bfc5e5800905960cdc55184790f26092a165c009143625b45e68517168a295c4678bd316522ccc50d8001059625e45e842cb8d5226fc5e88a9916020c4c0ba88db03ae08943898653102a00ec3e180a084970c4c1d84225846a148431f89750447039c3f5407580ea094a0f6caf516dd045619b80c58452235a051c04f0251028618981750d92236c0ee8975012e039c47a8252813f20745e8400997a6002434b852115a1002628b8743168a233c52b8aff15462f4c5948b23165a2f2c5998a1b00022f443e58979073a262c2828b01062605d446d81d703ba214435384b90496194c0048bd112f2286c28b8743168a295c4678aff154600045998bcb16522f4c3e5898b1602214425c86530d4e092c189817503ae1bcc0ee88db0a0a0e7459680f7097a13345138461060628f413c8237179a0cec0f68341065e23bc3ae8b6f102a2e644e189eb13da27141fd888f10e6062440684710962) (q (ReplayFast.packedGroup 6 0x38fc2cb89771636167a15ec2bd0576221a25ac021015612d25a6c52116992fce6f989770b3e1f445d5cbab1c2d219e5e98a1f0a42219a50cc1af14312eb64be83ae94772e6c5bc473d9c2e16dc70c444b8896201237ac15b147514b6496852c8ddf04fc39e46bf8a4a08c435f436b8dde0daa16cc2d906d51b8637786f486cb0b6437a427784ee0d921aec27706b908e611c86e0969308e47b244b984723d8a199c3330971038607084b886b33a341ac423b9c4608ea56fc67117a529b655f8ade914b324c45247b395061eca194c32917a128661158bac8f5f1ebc5e840f181e22f2a4f1ca07131922ee5a48bd09123090445d41058a42041241dc83b112125ce34c8a6c902f00444f146838a3e06ac2eb88168bcb08a450c42798d0609e2191c5e50645021606c808487eb0fd45e947cb941a1f2a198c39d06610d261a48972968f2d1c5e8409b80f2026a019c1b30065258e0d683ac9287090453948bd9796240c45e4631979604dc4a14387811a161a07ac3870d4502961e180f48113029404441a983520694127459f8c62167a07ac1a901e916962d28fe2854b2f34117825b05492186739869a8693258c43042b5856a0d222f5c241066e17aa5f8c6530ac1031618980c497df2aec4b64307862608d41834bed957e0d825f1c22911e91f5631f87d494d329a43534bc188da183a5ddc67716b211b25d8c33704821db2581ca99151d11de55f847695b31a5c56c4197953a1ddc0cb437d9fce168c1be4ad9848223d2568c73f1181076e0ee8bf103b5158e79d85629527039c3f84a7392fa196a4ddc319035e2c0a4cac83d1375258e2ba8e7292772f0424948e5965a24ec472463b873618ea404cbcf15862022323c95515b1048628281210911118e03c848a889f365c0a48d9486fb118c1be82770c8e0d942278352922b143c5d847af92fe29cc3a2473d82b2258a2b0c561183e156a019c0f3006518e65498ab7151d178610c825286531cf453b88c084f3178431c84e9065209e2398c97f13ca26e2380c69717162dc234ec261156515d630f8e54827b04f42cf456592fa0c0209ecb630d39045e6b58df3177611b40028700822b158c4ca8914821b03ac1aa4025804a2f8a082c69715a1009e7918ba4804b287c58987af179a2104114831317a62fbc0ba866f020a1ebc5e6884106262fb408a8bcb04522f4c46b813d06562fbc39883010d1605d408b87bd0cde15d42b285230a2e2ccc2ab81d70c8a2f7427b8807004e0094266898d179e13dc417810d131a0fb2082c1051666145a398cbcd04521ef407d80fd13b21b0417484d30e612fbe50f86de97db2a7c5d08bcb17d70cdc1254be98f860c2a5f3c1750bc2192c2ac4be592e611ac7394be3943e20f45894be1806e093a5edc6f303bd2f6654c8a8695b3203c56c4b7b8a0a2dea5ebcf7f1f022bfe25284ad17b9010e0218afe82a7054c0a84bd5879a217a5e2cb3314512f0e1478b128f5f2f140ba8bd317861ebc50f8b3316391ebe3d78712979311e40984bc78bc623b25e2cbd31786287c433c6df10ce2c725e1ca1f0a4228bc58e817516662ed245bce8b06b1139645b848a86471a0c272832291e705d44794bc180da25ee02f897a977f388411d4bbd976a29c25ddcd6b1be611b407c87c10ae12ee60d787bc900f0ba44034bb78f8606525dac5650e26194c2ab45698ae615a45144ba787762e9a5d9c52116492ec62248b7a975f02b4257848a975b05a44704bab88e638623a6c4490e992ea605782a8974f0e7c4f1824e974b3ce42b148a79716229c5b84ba3812609aa5d0c79310511236035807909192e4654c86b2971f011402189b292c71df44b14b8d9ebe3dca35dc0dd0d752dfe7bf8f81111612b4252821896f702cc24445a58b4a3f924b0c64f12c12db62368e4896d703542594b6792a227c25b2c2290d912d8e23686768c273cbc798861313ea2f7a258cf7f1f021fd42584b5f9e1e3c8a258ca770961046679c85631ebd045e08b811903b9107e797841f1e611cd639a856290cb235c11b886496bb0c4c0d3898692cf066c002896696b3385c70c821704be16da4b9ce4912e523be18988ee963300142b849739ca625cc72e8b1896af2e1c5bc4b559d0e0d22044c0890cfd23fe249806d11fd2d4e030826c92b302dc4ac4b5195060f52158c2290c8a0ac43644b4f87261a8a31dc06d07050c8e191863a8b7f16fc2cf4b4d8bc62c92078c0f10166049a433cb331649169e189823510cd16962d285a704a52d2e1898380969326145c381ca968f3d847b98a351ea92d0641989268d9b037418a865e86c32a64548433f867e0d843668b3d8c463c1259cc4e904f1266e36586cc89eb03ac06e879313362f2a18ec31d09ea09e2501cb8b14052b76055825295931f2451440d78282128c06b484390862f32557cb7d16e514b6456852c8cf722bc407867a9377253448f499188822642303ce050c0d24fe5618a8c912708dc45683130601219e19e85ea8c0f181c433488b8fea094c43ecf7f09523e02433c46d109e03e239acf1b179e3c3c79188668d7b120454846759efe3e043fa893f093d16f639a86bc8b6f222c44982548b5319d43328b76833739a41618e6a832f2afc548419582d214720c9c1610f6a064c0cb887482c306540cd887481ff16dc2d485bd0b7203fc4dd8a71140e) (ReplayFast.packedGroup 6 0x39c12980ed178901ce4c1801500261d842be807300ee1b0c14588c68d372f3c3a144e189a2134c34d84e1179e00245a287f316251a6e26284d10996134c05a8015001a2f4c33784890d3611dc5e547f3802a00344208c6908ee2f2a270c39b17a5063e26284cb09a6063c3a18517179e2ccc5e983cd0d823184337839b016a12243f98a1317a22a645ff8bcb09c205d414b88c10a8a194c471855694a702d423b8bcb066e294a636c40d0062100a635cbcb016e294a51ac17304e50dde51a837697f72f3c31d839b0819249e1c1878b979e0fb45fd840c8dff2d1449346fd8096077a321cbd30c2e309c2c145118d321bf2279cbcb09e609543a4864282a72f2c37f878b0a21026646d809882a30f2c5e7414f82a2054c0a780e6981b2f2c284805b12391dfe28f86990796303216ec2dd0efd31a619b87c505fd2ffe4fe8bfe98cf1e3c632cac3022130a619081750e5e30a40ea44f1846e22b445184f117990da61cb8368989b2f3c2fe805b189a29fa153c2a7179920ce1ca836885cf2f3c28082e68f9f20cc3e74c63802e00441cf8667091127065948516811f023c2be44fd938226f209dcbcb027613f4096476197a61d841294c5f97a60e6c423409584a60de404a4c5d96621c222c2cbd304a6039c2c24c5b8542143262ccbcf0542315e1298383071e2a2a552c41b154931565038654894b12b4252483181da0344418409f97a2281c04f412f979604d40974c53816619fa18fc31f04e509c619084b304e205bc24e44df82ea137a626cc4f0809312e03b8069091d1f5e72388cb1cc61f5a5d6c3191759312639f8aad147d19863838660988f19bc24a4c4385d211c2620cb331662077261fcbcf0736140453f80b30f8d30f62808579873601b21a4c1910b5638345df8e490af20d2415a4c3b940e2dc261ccb2b162930de5e5850901ee1eaa4fdc9eb13f515d62cb85748b3f39542cf4c33811a24ca616c51f01ce17e2605cf05181530ae5e7840518a60fb2134c42504d130961f88b7098472f4433f8297153a12fa5f2c8ad16dd11de5518a1308ed2116190884489072f4c360848296371a2c3498bdc8d370cdc3e2876c88db0c54114888c856b06442d58e0d177e16442368be51c7e165c15a8b1b0d35176e2ed885a981b175c42d4bf38032006c00e85de8f5b1fec1c784048ec3039c1c786168d0f2ab437887ac8ab705cc2c7855a8ba72e1c5b845c5979a061c2e2435392a21d82193c5d30d0e0c9c1a9493382ea24ca3fdc4290ff526b654c86b281a7101c0698402882f10fc606441188b61c0a15ec411082e0af21bec95b1f0e3f6c4d68fe91f960df220fc4b308422a9215ec2c10579044e5d28bf3083e044c0cd897682cb0594610c38f04a509c6259827104a5307e55686f1136530765c38712868b0d145e64a09915a28223fcc053080d153e5e98fd7086e1fe2162c54f0c2d0b0616282c104a5306e2d0826884cb04ec132458582fa1612102c17d040909c6049827093f31a5406e89f895432f2c09a8aa098332f4c0be858f0fe1305606880e9151521be029841710dd2ac628084d693f3070419e89f88fbb141448b47b19ce60d62161c8f715620b0a376c6ed0fba1ec2609cf3d04712fd64bb861f17e930464c28b24981f175c604c313181124f6190893c981b0f1c5a74c0b979e3c64304899a981305d40ee4c018fa22ef645c8baa976b13743cb48c58bae05d4462496387d609ea228ca0708a22f4a412c96303e917fe5e78f1b0c46009a228c8250bfe11445998b1c88a311445da852116492e764a6883d125119b655e8b9d12ae19b2225c3c708952ed64128bcd08a205d42ff8b1d16662ed45e68c09173629c45bb40898112093a4b1c97f0c7920965de8c09179a258c2f98c63179e1dbc34c81b51126175c5388824977b2f4c5de878310512ef62ff8c09177a258c6008813179608d41898a2710822c4a5dec5ff179a03fc51781750e262ef45998b1c8e5f0c843974c0981fe0092603c3130f86289a495c0dd12552ce65e58d81022d2c065568b0086a7192c59c427784ee0d4a494c92906e92ffe3c78bec825f02b4097493f953a24fa4b1c4510a52175c5924587979625445e78bcb0f1e2b0c340870712c5091612282970b0d15d634d857505692fde38381ac8333072c0cc8464894b12a425244698f1e11a25a3cf8706ed2bd619a80c494d32d1c1bb49c7979e2f2c4a88ac315e91cee06f89c68dfb06d452546df94423c9a34ecf8906ed1a3e34e8a8087132f3c1d6868f0dfa0e22228c0ff0dbd06c66408450832b06c40ca447d8e7629a208bce53179a38fc7028df31ad606442c881168293365c23e8d94822f045c33b814897e73c6c5e78f0f17ee3c8c7828623174924ae3c9892a860f06d41a88c13060d24fe3bb893e951b1e4c4db892b92562a3206ccbcb01b22ffa1b9c31317e50d761ae83728e9b199c3a64bf3936e196a0b0c16104a90a561db89c6829325dc14a88b917e6365c6ca8571029200140cd4c05823616424aacf3d09711b7e50f86de90032f2c38389551001169e0d385a68bc306bc51344a5895e12942f048678b72219a601cf0517ed0e36085838d091530062dc886697ff02cc0974be59c7e391c3078be497fb262c3e54bf99ef23e2a10dce17043638625fbc5af174a158c3048f1b0d950df67ec837c97eb))) (q (ReplayFast.packedGroup 6 0x28b634c8a2c8aa72f3c2848552960b03b40128bd095c7281c5e84ae1979e0e4c1e48402959b38143268940954f1f5c45b45f18d32281c32a4565862615922f4c5e90be22f7253fc07312c911d655184749477238c51d48a9915219a2303c16f012209ca247c6070ced0a8e5e680af091e0a8a530c92512622f7a051c0a3081d16ce59985b30a2d285647f861693ef155412849c790722c7a4cecbd3071e163432146f9889a25b237bc6f70df22bb479349898a1e02dc1c98c628b2306442c8496f826a02b4099496793fa26224acc0d101da124a4a0ce0d177d249e4ac8bcc92330efc35141678a4a059a3acc94d0eb11e8e29087a2921b06d407b889312e62f32274c4e91769242e2538c4692132f2c2828ae2919b21d446688769203180c259446597a227f4232489b968a2c5a16bc3b905ad225654e890a911f2d1458948559cc239da418cc6d11fd1fe622789668fa71de43c28ca31211009e5e78f190c12009a247c06b00f2123a2d6cbcf07da101450f85ac8f23385c70c888f112a2f7a35ace3f08d616fa33ccae1142a2f422d6c3b91625166e27188de8123024404b81dc8acf26745e64553979e0e5453f45498b5a2c12278cbcf070617f43fc888089a7194c4ba448d964e24c45538b810cf111a65e78f1b15661bea1efca8919462a1a1a9c17511b50ab60b982ac85fb2f3c1db8926808f0bf407e804701f61b045e942fd8f2220a45e8404382ea010a17ccbcf0e0e271a179caad07bd011e02384d30f222c42023c04717a10b5e2ea885482cf059c48041fd8baa03fc2e640f586da03d2023c2f3008e2e8417e84cf0fa6198c5e94081808225ba023cb0705fa0be4179879105ae281c1a985671796166c2348bcf1742133c0238919121a02042eb885517a502064518a9d140e2a44562817516262c5450f81fd16662cb40eb88db0de62cec35a82970fbe18b42788bd30102226c5038b7d0fb102062468760808f1e445838a9d140e2e8454884cf01f603f42b38bcb0b3611a45e789cd06a605d417c82f305ae2c2c2a481750bc624dc0eb88db049e011c597894101022f4c2e780a104a6194c3ec8c3c8a93280c5e9877f07361bf42a48bd3140e00842c689f717a6163450388310aa62f4a418c56110621d724fbc0490abe2b34418454997a60e6c5038175153a298459985490aa627da530c8e10e811bf653083ef00be1bf2566c6530fb1154e32985530fb2009430b49f792ea09cc2b0825311c6025c5ed89b291c325d404c456781ee2e821a9c353179603dc5d0435385f20bcc3c8896501fa03ec1a9856713ee10cc5e68001049e16545e94469940e2a74234459b953a2afc548459582da238209cc1390b2a166c4814161959a05822c9cabb0d4106760d68593033a09523e6c7cd17a5137e1b884de978b19bc46f4b9f97a617a42c486429397272c127839f126f0dc45a743ab8cc60eaa183c695060d0f160108023179e0ee41c1838f0be62a2a0dcc1b9078a200a2c0cbcb0f1e2b0c0d641f582f605740af86530b0207d23cbc5210f2e157a2e2c3350b891d9e3e18a308d0f1d9c49b873f19061a1a431c23510c51866128898b0c31292e0d98a4a973b2b0c5774303867625341814b85848e2cba324c9751859144e289864896eb0c4c5f445d3940e174a5b5c88505dd2d5e5e7850f073629fa3ffcbd30a3e1ffa580cbd30cca14844c148819102094a317c2370c5d297618a87c3061118be3178b6e88db11b461786ba94a72e6c5008b56892b0e6c287849494771bcc1f389b8938b0044007805d0e0e2714401499591c63042403c66f100d042e076810b0aad24ae5618a228da722fc50142e797a60e6c369415182a20b9a436c229062a21b2262c39b0989247e56b8c450ab523ee4568994904b287c2f98a568f2b11ac3e88bcc8ce318fc11a86c8824f01743838795024d0cce1998e1701c20ae46f98c311c3115d65e98671173d0ad62ba82b4903f2f44556882486e708a41b9419793fa065a40ac7bb10290d9e117881e86930d9c1a4411382262f3a472c9fd17d923765098a3a918f228c46e42dd827e0b72437c86f179d11f623e8bd0912f2c045e84833912e2e72404c0eb12551fce5ba8ca516e11ab63568bcc870f0ed441941b1979a06c435742c391f60b0a116c22d070d14e65c288e4889714e422546f582ae1bd2354ca1b0d51198600e8019042d1386011801f042d1316337848a85ff238c012428b96d60aa2039c07307962f3c14582ff15861e3c5118bd087f320ec3a342ff80e6134c5e583d307a21f1426882ff036a01ca17fc3130cb50a2e03983d307a21f14268828b00e60f2c404877700e60f2c5e78bd30cde134c26883d307a2131426581b5073a2b0c38387c518d20bfc19d84e10cc10a2e47a8bca8133157c04c81dc80e71344269807305160fe43f9847700111fce5e783c7079a25f451e474787e22bba361c3c7079a1f141e387c712fa1ef234dcb3110562c5a270c74714ba12221fcc4d105162f2c11488f4851720f40398bd305160e6c1fc8a1f16250fe63e383cd0da61b045e9428b979e1d0a0c7c91f064a25f446d407389c21a6c27084cb17a619bc05a84c509a60e6c0398a53091101ce26584c509a620f40c78af717a60e6c5e9866f016a01cc3c788c914462f42039c0b5188e19bc4c18073143e0fe458b80bb00ee) (q (ReplayFast.packedGroup 6 0x6de0db8bbe8b27116c38543459e0a0d1209cc593179d04c609c813084d3177413441b98cee218202ac05503712636503898c92df143c02d896e861f02cc1874c45801631121a2cf0d004d08ee1a2823a99130e6c403471b9ed61c6a088c44d0a020442643cd7f0b7d1c6e38d83991eed2d267b5870d1eee3d54207439994420e645a447e99b2e1fa46ca41638a76058a640c83d168a2c4a04ac63f19020252601cf19179e1b7c6014c85917e009261dcbd11716228c6438c851875321e3c18bd1153a281c54346c597a614843624c85820a2f4a222c441088a1c4a08acf0f1e460452641c1f705b6094a640c63f15ad31fe73588f71cd131f60118021132d2a060bd8181150131ee00c801b132d300e30489548b5f3c1460185af169131e61d38366947f2e2c5008a3e97832f0455445638ac63d7a54ace0d15292d5672a8b55179931de5d28b4898331e0c4414b8998321d8246ecb8911b912e636f84b8881f3c342074b5596da2d525ebcbd30cde2f5a63ac261132d103e4e5840e98e71134282896c98e32f3c1cd850f1899314612482470ca130d60238e7e896b2f3400c84b49107284c44145c79082171c5894c1b96662c5a3a5c24f0e962112569ca1f0be62b4a5cfcb330bae145a320c0e70c8121ae5038b78827b2f3472a846b027912e64aa886b09712d5672e8aa988d6080a22ec9fd08b902ae5e58bcd01562aa2592c11518052bb626683b08e1f3c3c78d87351e463d7c5a48f790e1e0d8c7c58f8d15bb186c7b58f72884b2f3c2f9842495a720f4589461f8c3e38fc3eb4971835625c2554caa908bd2b365e5833d15a5220e551888295673c3c2d74a89873e0eaa53bc5d7164929d633b8b6302862eaa10ac2151835285e1848c2f06090a9e5e68add054d27a62eb88da8af3198c2bc49979566265a4c0ca1711551b7660983990471144e5e9858f0a25154e0c88acd1be5144e0bf857e894f38145aa440f92aa12e41cccaed1e450d1e1a38c5108090d4e5e585090c610c6e189835285cf2f2c05b82b681af2f2c02b831a815f06d4189830a81470bcc128406f97a60e6c2f980af0a3e129c03780e701461dfc06b40a39796143c02880b70145035e0578bd30a3e0e6c03785f3094e039c3bb83ff154631b42268a88815f2f4c1cd85f30a3e0b9c253806f01ce0f241e58651016a02bc3bb882917a102be5e5850f066e26dc15b407780a2103a037c06f0efe2f4a037cbd100ee2a744098bcb0a1e02bc5e985f30736147c36e8a77173e19bc289822900de0064259406f81ae01bc4c0879307bd035e06b8399104e27a203bcbd1015e2f4c2a98bcb0a1e131403b89810f2625924f4c9e90c59154e5e88a07153d13ee2268501151d104e5e7841309f6103200acbcf002e00543e3855292030abc07389008c83147c514429f8e262dc411b864084772f3405b8641186a0a7a0c8c191177e08ec53a85908933126404a4af592ee085c5b14ab99782080c4e2846b18e12a561078bbe93472ae454a8a90922b069c57a44a797a617cc32144a18e52128425389a289f3198c1cd8914884b0e6c28784f8883f107c21284b2954b22dc5ed441f954a107a27ccbcf0ca213e4127430f80b60c3a638ce5316c526d63788aa3136931be5e68e5508d639743d84bd797ae2f4a634ca07160528de51b8bd085f32f2c3c782f88237046c5df823b14ea30125aacbf51c1a08ec5668df318092a9e2b68aa6836f2fd40db44b99e7e12e25a4cf3f169108e679f823894433cf45a446f794421bda4e5ca211e5123a647486f686b339d41ac49c59cea2d52199c3331c95227e1998e4c80170ccc00540e181c2392a307c0e1001503e607c860e8cef03e433b460d81f239220c8c1910c1916ae0c885aa8237046c30640898c9e0222440c881179d20de44f88368f7b25f43de43c3878627121a4c3bb13950ad61a482b4951b27645464b858796270205dc235017524365e680b707311cee1db873a8b2b1a64486422b8456165249bc3b5126d19e622086788a270d0428945318a622e121b3c52106cd258622189608b7b283c2de42dd82ae0b7217cc2f917952e761f88b9c954f1b8c55382d898c720ac623cb31162931165e68e5508d61ba25fac11b0b552f5e0c382988c3f2f34729861f10a92dfe1d0810e94ef2f4c28f899c84272dfc109821517ad165e53b868e8393165c0e4459f95461e0c1ef41c997ea167a0d0c1a103921aaa335c66b01310a8e1518252922f2f345e580b7066e249c48b466b820215621adc66b06b52a860108019062a12cc04982290c5926f65e580dd066e2a82491cbcb01ba18c2410c78f12551a8e55186f1137917fe22083aa8717147c1e8836d07150b1616286a2822b17fc08a8ba4817708dc1148821179902261748088806300c402780ba8d972f2c05b850f08be01dc26240398072248a2b1cba50ac62bb4365473b89ce1cea56dc3710ab120de41b8ada98632f4450086a48b7b22c42de4c11867a2dd24b0c015002625825ffcbd302fe163c16a47bd8f8a1ef41274bed8d3228c25f4cbd30a6a21225efcb9b085a2dba4ebca1f00ba275c17148f791ee0acc5e64a6f9efe29bc7c04bdb9e362f3c37b86fb167a23a25dac13700a204ca20ec41d15490b8e5e7850105c52e0612f8c2c96772f442a2869f164f238c5384b11834e0f8a557cb95155d) (ReplayFast.packedGroup 6 0x2ae43a38d971b2a050c3f38baa86eb159c4cb4115822a3d7a01dc03b179e2f4421883e7115a2e1c4358b95129a20f454e848d08aa0dd459089250c710f9e5e7803b0e8610c401d8bd1115a2f3c62a8bd3020a146c5ca894d107a2d143848325124a2444496893102ea1bfc0da81d70de60f9c2aa87050e2e2f3c50384f28e2f21e440788d313ed1556456894d107a2d14438880f11a615543a74709807610c44a688ad107a0dd21f3c1d713d2147c506874107ce1562218c43117962f3c4f18bd0886300ec5e784310e851af629080f70d2e0c4c50c8c79001a250a31cc783140e1af2279ca9d08aa080435e4431979a00ec5e8897318a90dee5e5825509e61d243bc89d108610aa611882330ade23bc127403b80762f445e782a906f610e431c8a0114a61c743b788cf112518e61bd8009179d0dee5e8837b13c62f3a1bdcbd100760aa45e58307140e1baa154cbd1179e2f34154833713c62f2a154c37b179e2f3415480c51082223a1bdcbcf17a20aa45e6897313c62f2a154cbcd17a22f3c5038a9d13c610e45438bcb0f2606d45f5403b97a22f3c4f1803a822f2f2c19b82290cde14145728afb016e0ba462580d509660aa40bf837a80772f3c5e8811700762aa421c86970c720fac004467b95522f2c5a28beb10822c4a31ccbcb168a2f345f58841162516de7e58716822f2f3c01d8b4517a2278c5e58439022e2d2c4208b12822f00ec5e88bcf13c62f2c21c8be302ea0c4c5e984371b023fbc6b585ab1c7e03842a98e7f154e1f5c45b8c911eaa116c78c8e471c0a16dc08b8b4514ad045e6f981170b22232c6018f0f1e462c947af89fb1816178c476856f180d16de01d8bcf168a210458944399836002201dcbd317a22f3c4f18313036a2f445e5843917962f445e7803b0b6d10e65e6822917d62aa4513403b860e05d42eb8313036a147c54e8a07168a00ec34c863912da1bbc44487130ca62df45c18a7109be238c43b8ac1168a20ac3848439109a1e6433d894704a221d44e786a8807705d42eb8313036a289c1198231074607f41b88a8d147a0c0c01d8803178e078402e882b101921de47687c30141203644288748b6f2f2c1838bd1179e2e042db47f98fd21fe22dbc1750bae0c4c0da851f153a281c5a28c6918ba303c18d81d70e261bcc3298a710e6230b44718a3b04be26cc1d689c90b6e2c344068876970305d42eb8313036a147c50386990b2a03dc5138303046608c462e871f0636075c2e683e701fd26367e4898c95f72f2c19b80f718d527ee7eb8fc90da21c3434e8f6b0c3626321f3c8e30de605d42eb8b45155a0f9c4d9873113f62c3402687411702095240fc3a5103d2aa63bc8c1712c914567e484370a290fae5008bfd07d62f7a53acb31183d1e566b58aa916c50fe656183f8856b3dcc3678a6906de26fc22b41b98f6222e457d415f9c7e35ac2a98e471cba0ad40af817b0f2a06e215ace3f0aa6391c72e8e050b222eac53a82b4837315c40dc42b5856a1fe44304afb8f620d643e88bab16c504f65e6846b1caa38fc6b5813d12ee2aa63e0867714ea05ec2b848019c7e38144308bbd05691c765cd880118361c74183859516dd10ae5a28b2b08551c5e5db845788ae1c5a3a3c8cb15522f0442780f88e3b1a5c5cd8747107220fc20589c317be1c7457d85168e8f2d14589419f979e067c5e5464795862d141f586470e8d324e2f485cc8d5b15c433b41cf839e1ab2554caa91195306e5098bee931b1c2c4c64c01889e066a4c6c363168e2632465ce531cba2f341018c011571154e2d585528a972e6c64d44f597a63f5c2a58c1a8487227c465413182622f5c6494131979e0c640d3813117a2281c27a824307a9326e5008b72981b2f2c19e8c0c992704c45e6889d17a20f525cec3eb173927fe34c86829377191458d498d9fae2f4c7e4843706b9141e25c8c9286b7141c349835a8db3095c3a886c08a9f14942fe86c10f8e27fa28acfcb1fd2153c36c85150dae09da4b7cb9b1059259e602898d1b010d163c08966822b04541a248639662145a416ca1303d91ede7868b490e362efa1f1c82d11c90ef636b8276826330ec0988bd1140e218c54f43b393760d221d7c33d12dd0b1606e83e283ef3fbc2d141f3872a0b120dfc4e7077a135a098cc3b17960cf406e8131062a0eba098cbcb03e602140df86850d1a2f4c331872d026107ce61d8bcb067a03741d9413197a62f2c19e80dd11b20e5c3db813103e607dc2be44998bc612621a9cbcb01be0d4a102c729040a094a64cc52111550df63858f5f06fe2fe4368871513e60df2645c70b17f20d8c6454c1b8e2a306a38bc6d50e2d1a7637486cf06c61a741ae4c97872a190a0dbc20f036d324e7af8c8c99233c645e786090df532363748f7306fe1b8c645c71513e6306e36a89bf0e2f09dc7f48716977f0dfc4f9835d8e2a26fc36a8fe906ba1c5e2d186d686df3e1c1b7445788ae1c5a5dbc4571fb9256e4ad87168e1b3de47c646e99eee1c32371cf771f1915b62b686e88c1f183c371400b80161b8a36ad0190da91b6680c86d88daf406436b48dd801e2eda41bc89d11b91bfe2eb8c1a883f20ac37f441d883a107a306c951106d0b5e28f82d6842b177410a40f9832203e2115c525045514c60d78530897312e4601419183221832043c087049d2e265e985fd1711))))) (q (q (q (ReplayFast.packedGroup 6 0x31ec34782a7979a0cdc114801f0042159c61382a685bb2f4441e8bcd0f0629fc509859f06c2294452a87cb16de2c4c21989d705b904465998516812b318c5e88e3f1ad6154c72380951c0a37cc2c88a07085e38fc6b585531c8e00ec004809517a638146f9859102221e0c47d803b1052063c082869d0902057a217ce7f0f320f9c3f187471afe2f8c54f41c984661f0c3608ada82230e6c5e68e5508d619bc72e886104062d8c2798e7f186a385c33084e11afe1e0c18982290a1e28cc48680b7066e197c2b38bd10966131427181b314fe25ec5828c43124102566318bd3086e044401d8d6b0b5638fc0708553012a39fc55380090fae22dc5ed8f1b0dbe1b747028df30b223dac7f78bd11eaa281c25c8fd703922f4450389cd07360c4c73f81751fde04142178105140e27341cd831302ea178c5e3856f05520edc0f280a104da06bc4be89d905d20184558848907ca0f842b4840c885f3c142178e53045219bc389865304e60a04143876d099e12220e4cf9317422a7c5e581c90c7e08d41d584f9089107266c08bcb007635ac2d58e3f01c2154c55387d7116e2f6c78d86df0dba12e43748df31f9238145df8c8d0e261e947af86530fea21f439a8217167207242188b648893111c2b24431889e12ca217cf1b1e1a3c8c7b586e917a23f2471f82ad0cea1e941b1843106b90ab67868f5517a23c6c7b58fc90e6a1c3c38d835c83cb281c3298712832701842444111807635ac2d58e3f01c2154c04a8e7f154e00243eb88b717b63c6c36f86dd1c0a37cc2c88bd3179a08a478d86df17a23d5450384b902222f4450389cd1eaa2f341cd82291caa0c4c73f81751be63c6c7b58fef1f9223d408287171afe3c1409e8f0d0e6a1c3c38d835c82231e1454f87da812b35ac2d58e3f01c2183c2a987d71c8e00ec0048e051be6164404a818f17a61e0c47d8931124a22b44a6883d1e363dac7f78bd11eaa281c41481050d3a2abc6c084811ca639740dc836b17b612e422d8111012a00ec004878317a220a40c788fb17a6041434e8bcb140e0e6c2b78193115a1d020c9c76f088622845bd41119e0a3c347918111031e20f43008b43162504463d2898d1ee63d7c39a8ba518fa31ec540861303362d645cc8b430b7e07942b8409580123c6c01d8783012a0c4c5e98bcd1c7e35ac2a98e470b5603843eb8c6f0c1e0dac5ed82290f2a165c7828f0d1e46063c337846b1caa30d46f98f6b1fde38145e88f5514fe20a425c871d020a1f8c1568783144604445038aa30736149c22486ed032612c2156c7a5131a3dcc7af8735174a31f4540837516b2321a0c9cad318d902563c1800908aa2f4c04a818f032618fc23841938e6a1e0c47d8931124a0c4c4568f1b0076064c2cb8f051e1a3c8c5d28f2f1e6231f463d89f5096610bc5b28bd10ca6281c5b9419396721a745e84095801211545e98313115a253401d8d6b0b5638fc0708553154e1f5c45b8bdb1e361b7c36e8e051be616447b58fef1f9202545e9878311f624c4492883d115a3c6c1568f93090204145e88a071346146c542842e812b394c04a8f93020a1edc5e981050f0623ec4988925007622b44a6883d1ed63fbc3118a2117a23d5454e8a071ebe2abc7b9870d131a3e04537818f085e29845b98b43144a064c0f2849e8f6f3c147868b4907321c6c1b1835c8d3b22b43c18a0714462abc224459782ea2f441cd882902221c5a224c783158a268c530435d97a610dc7eb8fc917a23d547af8f7306ba26320c7c83d16462cfc58b409597a610dc7eb86df0f063dac7f78fc90a0e165c21b883d02ea3dac7f78fc90c46178c5108f551ebe323411a85210756111c2248975031e02522cbcf050f6e11c64c88235075511563c18e051ad637cc2c8800900762f345e9839b0cde165c39a813d1afe143c05b847114662f445ec88e7099e110c22a459797a610dc01d839b1fae39545e68d6b0b5638fc0708553154e00243eb88b717b63c6c36f86dd0f0638146f9859102ea3dac7f78fc906260ab47c98501020a1c5c5e88f551e0a12e47af8f0d16923dcc38d898d06c60d767bf8f810fea165c1ae42ad84520c4c5e984371fae1b7c0ba8f6b1fde3f242838975055a265c510869d04520c4c21b81751ed63f242f18bc701423d540d78f5f191a0e7c3d1469d9e0a1edc4c887a28a0f2f4c21b8fd71f9218fc7aa850686bb0d7434e8b47133619d671f87f510fa19d457a47999c7e154c7238e051be616444654431822610c45d246dd98261b7431188688f2b116c7aa4455845211523a4c99b18fa31ec5408b5903361d2419f476f862605d40198bf30f861b043a7c97509311d266cb8d9502861f9c3474481979603dc57d833701ae2f4c33781170d9614940c28a928553178c1544201940e2a745a2883d0f06226c54889d5129a22b447d8875155e2494498820109011c765e5850f07362f34114866f08e20cdc05b844301ae166a0afce3f1b02394c7028d6b1be616442798bcb0aa6391c72e8bcd10c2057c3e887e9100119d663f8a2b0ce91c5e2b78bc70e131ef400988068c731dcc3e582508aab27f45f7415f9c7e37cc7028d6b0b221e542a98e471cba218445c815e89e72d8c4278794891b38fc6b585531c8e39742d580e10fae1ec41ac87f9091d11561898a7286eb0a841ba443198fa2a045dd43e79b02) (q (ReplayFast.packedGroup 6 0xb4450f80e7081a155c07482530582025c15d8427147607520a3c17512ea1bf430380e704a6157c2ab89590ae63052063c0a1067e002419f8f93179a36045e58e53091a0dcc0af8d6b0b5638fc07085530fae183c1b586f701423dac0388fef17a610dc7e4803b1e361b7c36e8bd110521e0c73f8b391e1e1cd41cc871b0dd20d8c4f9895b028e281c5cf851717422a8c5e5850f07360c4c0ba863f046a1a3434286290c42189c33887d5044a1fac249829716760c6c028858915fe0b9406382e0828f1b5413b86d70b463fa47eb89be81430cfc5e5814701420cdc0a48b450e860adc589414980762f4c5e58373028e01c40508f551ad616ac71f80e10aa61f5c3078e47050e31bc1b58bdb08b62f4430d8f1b08d6395472e8d8105ba218425c870b14022ab411485090d2e0cfc7028df31fde10dc7e48fd70696194c0fa814b138616a47af8b93172e159c1ba8bf917560d8c38a84d102221b5428b8277165a2c8c36b81490b4616fc7f489bf168e1b444cd822f1e090d2e3458693066e08a4189817516ca25d420e850902ea134408883ef00a212cc073838f0abe103450f8ad30b8e031216ac841107a2faa15bc84101890a1e01d8bd3028e01c40508bd11402305c19f8b9b050e194c4e1428797960cdc1148509062605d45b2897505120a1414382b70966039c1c782d50afe326450f8b13108221920dcc0b10f79028619f8bcd17a206e45e88a01179a051c0388697014239fc45540a19e362f346c08bcb1ca612341b9815f1eaa12e401d8d6b0b5638fc07085530fae183c1b586f70dbe1b7419f8071028e1a5c5e88fd71402186c5cd8df31fde2f4c21b8fc916721cd43878f5f0e2a2fe436a827709a21b5c2d18fe9137e2d1c08886d108620e6c78282a90d261a2c18981751386194c050827310820af45898a1f1515053678d815f1ca637cc6c0803b1c7e35ac59c814308623d820a3c33f00e238146b583731be6164418981751b022f2c7f78bd3086e3f2401d8e3f0aa6391c2d580e10fae3e4c2cf8c1b0fa6284c73f8f1b0a1e0c5c4b68aa7116e0f9c28b811117b61b7c36e8bd10c363f5c0a682291eaa12e41a58bcb066e08a418981750c7e1a3434286270ce225d43f582ab028e07ea1a5cc8b1ebe1cd409e871317be194c37a826d14820a5c233414d867e2f4c7f783731f26167c60d8a1317a23f5c30d851716462cb401d8d6b0b5638fc07085531cfe2a9c3eb88b717b63c6c7238e051be616441f386df0dba25b455e8ab51b022f2c21b8fc9179a394c59c834b1e1e1cd41cc83a9062605d421b8fc91c7e08940a68f5506f90ea66458f5f1ea90dce631833f80e21a6419f877712ca2f4219fc0710d3230bc5e58bd1140e24bc3c28beb17a601c46178699067e175c34a803b17a2281c3c2831b062605d45e58bcd0e26194c616897511e20b7c056845e867f0cfc037803a867f1bc45e5807115461a545e9851f00762f342e485b118ba2cc42878bd1140e1c4c3298ad702ea0c4c2fc8a710b1a238c4d9803309be14343e1897480632f2c0288031080d0c5e3c0861483cb14a453b88730202175c0ba863f046a06d418988e0828f1e5c2af814701cd050e7868f1b1e46050a038cbd100e200ec0f28bcb17a608063bf877712c9079603885d717a200ec5e9851f03ca06d4189885b144e0f3c1e487c283cb281c28f85d70f0626a442d41d38a120e6c621414d8cc2113c19f4095862e221a038c09500e211dc5e5407197a22a8c04a8a1317a601c4290814d046a0dcc5cd81d300e204145e941d3974231a42cf8517166605d418987d50eda2ecc4ca8225052e0cec43f847d00061da459d8b61148a074a0dcc3f717fa0552044c521046a18fc0ba83130e9d01c66318bd11c7e35ac2d580e10aa61f5c72383731ca639740a68e051be616440dc860f06d6025423b815f0dee360416e8bd3086e3fbc01d83eb1e361b7c36e83a9007638fc6b585ab01c2154c3eb8e4706e6394c72e814d1c0a37cc2c881b90c1e0dac04a847702be1bdc1f58f1b0dbe1b7430d8bd3086e3fbc7e48f5509723f5c2248095029a0fac5e981751426178c01d8033085e0c4c1db807117e6289c0d7856f05d20794044872701ce0802224cf930b3e322c73f8f5f16721cd21d4cf051e1a3c8c2248a13115a1e0c47d818f155e0ea41b044499cfe2ce408985af08623d844fd8f54886338143a443a9924a24c41d4420187ca155a038cbd102ea284c2f18033085e0c4c5cd88ad0402326457985c317e6126403886c8885f02ec32981c886e702542178bd306ce10c42178bd306ce111c1b9443197962afc33c437386ce1484114831314320dcc3ea806312f910be04a8431012a0534217443188ee2f2a217cbd1066e284c1148b9b17ca2f8c3b6877912c90b767028d6b1be6164427942a78e1626bc1bf85b6845f2f34114866f17962bec48689271086159c44085771201050e71f8d6b174a044c540848f0ae2050c63a414d979a02545e9814d0a4208bc1b38447054e2f4c5e6814d045e18fc04a85ff0b3d0a9e50c894908ee2f2a0a6c09514262f340a6822908ee2f2c5f183370f0a1db20a6cbd3012a0b7401d414b8e6a2f341588f1b0076194c32581f5085e39545e6803b1c0a35ac1db8bf3054e2eac35a8d971b2a1fa40a6814b103e18ac1308880885f3c147868f23174a) (ReplayFast.packedGroup 6 0x2f3c1cd85fd15be1f8414c806d02fa2e2412985230206034c5ba40f9979a08a419a88070a86148c1e380f481a707e420240c7979e2f2c61f8c368143018c5e78023002a2f4c06380f90eea2f445008063179e2ab45e988ad19322e6c3a9894f0b860284189817504522d944ba82891711028635580a101a62602050c94f0ea62e6c4568775155a1aac0698773014103e65eb8bcc81a708d433882730585031e5e780470d7e17f45e58c37181a016c284833d040a034c05987c6802b018c5e7802317a61afc5e88aad1e0a17f478d8fc91ad616ac71f80c501c239fc1b280c70fc605d41078313122a2f34729813d1ed60e6c082850100b20ba400a802317a6018c35f813d00b20ba45e78501020a0e6c48a8e530efe3fbc10780c70fc635ac2d58e3f018a3c1473f836517a23c6c07080f701f6305c4ec811b1afe1f1c2a780f51be606dc07c819106be19dc7aa819b0fae1ec455c84b912ee2f6c40e86dd0559005600a8d7f036e391c3eb8e5d116e2f6c40e8113179e24545e685bd0efe1bc459882f30685044e6f983570cee2ae40898f0d0dba0e6438d8b4906c60524349868b0ee6061c0008a0d12f21f0c1278713102a0c24329832d12ea09b414b80610d4e124425684a915fe109c10a8252830f1a2c34986bf05d21404082839b062605d4216851b15be1f84244806d0942039c5c48c09090614f41198b528293041448a8e530efe3fbc73f8f0506b904f65e8822f018d005600a87c303e9046e35f805905d22f3c280810507361bc459882f3155a17f43bc80fb13b21ce43e3854f169e103447184091372135413087fb030e01b45e68adf085a146a063c063179e008c5e986bf179630fc61b402397a2018c16981a717a2281c7c98aad1e0a018c5e78bd30bfa10dc78d8fc91ad616ac71f80c51cfe0d947aa8a9f17420c5c5e5850f0f56114c02d833d00d2008c35f813c80473fbc153802318fa0e3c2348285080a116c15b81031be63dfc0ba83130292205424b8bcd1ca6046c4bc81d717be3dac06342d3940e024209ecbcf1796016c2fe89cd027a2b8421242b7966226d2157c17503bf0c4c0d381de818f12e40634059979e17f402c83cd05c5061e3378229066a061c1578ba8856b175432042ab98ae2f3a153c33d00b617f41024285979e24741424287979e2f2c02d8c4d123a3082142c7ad04a509ce376876b064a09ca140c2ab063d09ce14b87d4849b1ddc414422f8eee2392089cf1b138a1fdc089422b8b5638fc07087d710aa30040db404180820c4c395411b9c7e360408d8e471ca639745e68d6b0b5603843eb8bcb0f620d643fc867683af38fc6c0811b1c8e39745e58d6b03ae080c4e280050336113c33b41f586262c420ebc11b1c8e35ac72e8203138a31fc356414d8726269a0a5cbcf076e1e2c17e82bd1469050e3298acf0e2504f65e5833d01de0c3a079c0f301ad042e280856f19110316070860e812f017443d40918f062f62038c1750c91018e0318bd113c600ec5e9833f00c6024404b814d0a0219bc1cd8071108206cc0d7880705d20f1c2918c3d17fe03d41298c6d143e2c4a038c07117a60cfc0318091007605341cd810b062605d404b85010e2e3c1460b868b0d262f445568f551be60ac434b82291fde10dc7e4814b018a1dd4175866f096e13442668a0715221bf4487854114da2c1426c40c59fae35ac2d58e3f01c2154c3eb860f0dc2391c6378bdb08b63c6c40e8e551cba3dac702859108d639fc5f580c5040635fc1958f0d028604f4211871b1ebe1c3c4cd8f730d9e29a427a89bf13620dbc22b414b8cde1dcc0a5883d1072031445f82810e26194c5b2414b9626057c14d82850912052c5b2415f943e293c411414d88ee018a08bc57f18c215f2085c33f166220ac58a40a194022f7a04bc77710522f42048c33f012221045898b450122210419f807100c62f3401d8bd3012e02845e882d305da1a5c280839b16262d0c59f8a1f155a05d42688777140e044458a8c6d081a1c4c596865316fa09b413989750fbe0a5c07387b50aae1bcc074824d03a902465e680630c8e045c038803b17a60cfc0318097179a028434b831317a22ab4280839b02ea13442668777140e0d8408886fd0a2e1c4c56281d7165a2c8c3298b7d0de61f7c3da829704da09ac11b80910a361d743f08c3d0215052e32984448217042c129411788ee018a050c77710522f4204bc33f18c5018e7028d6b06e637cc2c8831302ea36045e5833f1fde2f4c038803b1c7e154c72385ab01c21f5c0508f6b0736143c04b8229066e0ec433780b717a23d54262814b10820bec17b81b3035e39fc36582e7022e2a9c45b83e701ce3e4c63486f708b62c4c5cf8a1f090e144c2bf86c104a6018c085867b133218b42838285027a1cd20a5cbcb17a20cdc1158149182e035c0e9414990522e843c1824a812f0cfc04b80a10011051e50f84870a061b02063cf0d0f4a3c8c4f98ba5171a0a9a04bc37302be2f346c08bcb1ca6123478d8f5509722f44556803b1ad616ac71f80e10aa61f5c307836b0dee1b7c36e8071018e1a4c345869701423dac19f8df31fde2f4c21b8fc909a213340888a070e26194c04b82ed05ea0aa46048e7f1e0a3f5c1098b39028610c40a687a50e1e0ad204bc6930d16305c5e5850f07360c4c0ba827312ea051c42082e51626))) (q (ReplayFast.packedGroup 6 0x14c04080231066014c04080230d32011c5e6806f179e031c5e58337015d020602980810f0620a45e840c78c1a0fe2040c0530102031c4568b0b17a1031e06389731799031e04080c717a2281c60e40c79796020407e8a1b00a6056c5778ac507f2167407d8aa317a2031c5c381f116ee0cc411385510ae903f60408053179620ec21985d317a103ee23b8bca81af2f34282833715f6249c15140c797a22e1c312405381f6031c5e780d700760ffc5e58053143a286c00a8b290cf9031e04080fb01fa040400a8bd3018e044c5e840c78be60c4c0da8a270d221a245518bcd121a2fac519841d0ef20b3430880c717a1044e5038c1c82032f2c06b824d17a1035e07d801502022f3c18980fd036a1a645138bcb1652035a080c0fd0efe2f4a07ec0fb1382005201ccc7d007103ee07d80fd179e04044418bcf15762a8c3c0877d01aa0fcc34c81550a2e056c4c58619133e10d2081c9b70fdd03f6081810101f6284c5518bd3177211dc5438bcb11ea13342688113010203f2089caa308ee2f2c5098a870a12095c373883f052201743af80b1049e1b04618880482071e0404080fc81e320b4551873f16a203c43e54101810203ec5e6896e81f703ec0818101179e044c0da8bcb066e2f4450382cd0495044e5e78008820704045e7877712562f42080c08102022f4c07d810315da23d2081c08115462f2c3b98bd10e7e22941ea410194660c5c07ecbd1013e25e45a840fb81022f3444e8bd107a903e65aa87f681e325e45248a3e81af2d144e38b9c81ab1de43bb87da81a720e420540a58cc602cc24a4081814a020462a8bd0810302940408bcf01a602940408bcf15460fcc00440d387fe0c1c5e540c582ba05ec1bd40a5820a2f4a040c0c501022f4450380a50122034c5e98aad1862112c46386bd1795034e22088c717960ec45e940c581022f4439f8aad140e2e2c06280d3062e31a446088a514862de2069c0c5014a2b6423b8bca818b2f4405280c501022f4455680a5140e273456c8bcb0d0e034a062c24d018a2f4a069c4410cce281c5e9806f160214842bc839b0d4a1d3420b80250f7a1b0c4be876101fa00d2062cbcb13120cdc27c8a330f7a1e1406b40a5810202944198bcc814b2f44052869517a61dfc5d08350814b02045e8811117a614845038995112d020600a83130101025602386da811323dc3f6408189860a5c3ea4063903e2f4202ac695138101062f18602807331ec1608422804f05b4118851c802b005401389e317a1009e0118063179601540408175014a02245e88bd3018a141411d856f115a009c29085250d821c9428d82e90c9e02cc56f80d500721ca45ae402780aa1e0c0ba8063004601540408bd30bc6173c062856f179608ec28280a501a6010401381a503520ba4327833d01e200e464140278046018c02a808117a62f2c11d85e301a602942b788ad17a62f2c013809481a722b44968758818b005460c80548113018c0408023078227fc5e9408180aa31545e840559796008c00a8063067a2f4c0ba85e30626069c040808900aa029446b856f0f8501565e88aad0626178c0ba8bcb140e014c1148bcd08ea03145e88a0717961e140298229179a178c0ba805502860722062c143039223b43788b3114ae0d0c3e5897909f9008e00a802313c62f4201ccbcb015a1ae44c94027834e3024106817504120c6c1898bcb0a0a009c3228b1b007202b40a087628073194c1038253090a1f64519402782ea00e42c6855e8047005401180270e8500e65e5850502ea0c4c0d38099015a23c43b1402780462f442f8806317a62f445e5802318aa06ac34183d107a60252011c0150046002400a8bd100c62f4c5e58c1b17fa08ec0828a0115760d145ef402397a22ab46b585ab1c7e03147828e7f06ca018c5e5833d17a610dc00a8fc90a3e28b42fa81c11f26281c0698f6b047603e434a86910d123f5c16d8aa918e63d540ba85d706262fac7298023116e23a422d8039004e281c5e58a75164e0a7a013c7031be627a41bf81d70e2a3c3420787a513e626fc28a89af1ee63d7c013805b123a050c61640398426222c01c81e081f3018c5e58bd1145a2e8440540d3945a0fca054c5dd0ab2157c08085a104a5025607b8c1080a70b340fa40239b022f2c6b585ab1c7e03843eb8855045606dc63f8b18802b2f3c00a8053076e018c5e985fd0d7e02541cd856f0a020164174886f08261e2c3e1824f082a034c349868b057a02a417e80e702fa05cc0d18023042226ea069cbcf0d7e15bc02c839b076e14043c589d905d20f845584023979e14041cd86bf00b20ba42b787c3049e02a417e8173076e1e2c15e814b004609bc32c8192818f2f3c1cd89cd08190256029806317a62f4435f8197018d014e00a8bd100c62f4c5038c71153e2f2a011c30d012900560318bcf002a014c5e88bd30bfa008c1cd83470852012c02f82af01431bc43bd4023804609345e8402380c62f4c35f80c71796018c5e7801500a62f4c5e885fd0736143c202804f17422b3200ac063034e008c5e980630d7e2f3c050839b0a02016417480f900c62f4c35f80230142031c5e88bcf002a0164174831302ea1404082852d115a034c17a8773030e146c0008a0d0f96093c3a08b530eb5034e00a8063179e008c5e986bf01422f4408288ad008e016417485010a36) (q (ReplayFast.packedGroup 6 0x1de5e8807701e6005203bcbd300ea00ec5e784f90046046c011807500762f3c2878bd1170e281c077882b165603dc06a825d17a22a7401d8bcf17a60e6c28780750cc6008c0898889078a17cc1dc884700ee1ada06ac02300ea00ec5e7850f17a603bc4158b2b09f20eec06a8011084a2c5206acbcf17a60e6c331839f01a903de5e78bd30736198c22083b701ab2a5c06a40ef813e008c03a803b17a608d45e784f9008e0c4c01980ef1066178408540ef804600ec5e7803317a6027c07d8bd100ea08d45c380ef00462f4c04f803b179e03ec1898bd100ea198c5038a9d0736143c07b8441076e0c8c14a8c3d105e18cc06a84db0c6e2c14012862b0bbe21fc15d84ee81df03bc00b81af01fa301a077c02300762f3c019807517a613e408540a597a227f407780a4820710b4529409f8206027a093c8250809027e04f8014823700cc3964113905630e2085c24f06e22e9a081c0750d2a270207ec03b004620f403a8bd1166a2f4c3318a0b16262f4c5e7839b0a1e287c24380d5011e313c47f80510b5903565e9808f17f500ee03a80d500760c1c004403b81fa00540238bd1140e22b462a881b17a203f462a807517a6008c2d3803b190214cc07d40d597a201d406a86970aa9035607e804717a2035403a40a5816602945358c22813f008c03a8bd3169a238c04f40fd80ea011c07e8047106e01d45e98023169a238c04f40fd90660c1c00440f380ea2f4c0118b4d140e1812078ca07170e254a06ac313021600545038c1b170e254c1a883811082223a02ac4f900660d22023cbd300ea2f3402380550d2a1a5c314843907622f3a02ac0fd17a201d45038bcd153a090456c80d5150d011e03a804701e2015400a40f197a203c407e8a9d00ea2f3412080d507bd03c65e6807501fa090447a404797a201d40798697153a27f440980f1179e2f4c39f8103097e29ac023410380ea2f4c01186a5169903ce03a80fd01e22f3c5e98bd10e7e008c079881313fa2a745c5869f14d6011a079cbcd0cca09041508567179e0e0c19b80f717e614241db830501e60fbc13382a50aee015c0c285ee81e32f4403a810301e1042e07b8779112903c607e8bd3179a01d41208337183603dc182825b1219011e5e683370cca02dc24a804701e1040e34b855481fb01d45e880fd0d2e315207ecc5500ea2f345e9844106cd03c6575839e8157385c70c821b044101d603a80f10b3e02aa078c07501e2005407e8bd11402277c0558721116622d45c38bd114aa293452f863d02a6251207ec07517a228040788015170e02ac5048bcd107a03f44b985d881fb2f4c03a80ab01e200545e88b871402282441e80230ba21c8411b8bf3179e2f345c38a010b52008c56980f281e302ac03a8bd11402280a05dc8d105ad02ae03a80bb0156306c5e740ab81e2005405589c081e301d405d8bd11402222407840ab80ea02ec60d8bd110262f2c5008bd300460ee41e2811b179a0cdc11480fd02362f345e985f300460ee403a8c1b10262f2c5008b8b0b5225942878779006202ac155851f130503f600a8b870b520a8425a850f0a1902ee07e80bb00762f4400a807514021bac48a8bcc8177008c1db8bd101fa00545c3807514022f4c37580bb179a16a408180f70a120a8419b84b512e60b544478bf31102287c589410397a201d40cb8bca82032e2c44e854a81fb040407b80fd179e2f4403a89dd179a28045e98b8b00461fcc45382370b2a23d45a28155119e00044c58139098e049c1e181b882032f4403a8197179503f65e8807517a628043bf81410a2d03ce2b38c5880eb2f44080801517161cfc5e98075004603cc21c8a07153a2f3c4e6810301fa281c5c5871281fb2f3405b84c50d3e12a425780fc82072f445038a9d0d662f2a07ecbcd016e0cdc575866f179e08a462d8543076a0144359810281e7040400a80f317a2281c50140f382262f4c01180fd179e0e6c085803301e5042e01180fd179e044c5e6810117a600545e88bcb0d0e042a07ecbd30202044c00a80fd17a2278c5e5407787362ebc1c1807704a5050601189ab112d04f644288cc8227046c5e8410b8bc60aa44778bb90215040603a89c081ff283c45340fd979a0cdc05b866f01ee14145f58229036624342cd826312c103ce2828bcd016e0cdc5758c4281af0e6c280880680eb03f45e88bd300ea03f45e88bd30046141434c83c1140e2a7406b80fd17a22f4c0808bcd076202dc19b8443087e2bac21281d313c6011a06bcbcf02262f3433780b701e61cfc5c586a50d3e03fc23f85d50a3e15bc2e681c50eae1f144f180d680eb281c54e811b179a19bc05b833704522434493806f179e03cc4f18a870e7e2e2c4b68c730ef21a7c4b48ae508fe01d208dca07145e1c4c5c580148227281c08d8a9d140e1a94089411b8dd60052089c02307821a6428f81b503f904065e880fd17a604041cd802307821a6454e8a0717161a9444e87d90a3e15bc0fe875716f62342080ca2f002903f65e58bd101fa278c5e740fd97a208045e940fb8772176a079cbcd007608a42e240c78a6e060c1188194815f238c5f84081816e2f12023c0f31795008e0118235008d00d64be8034808f008c11b804717a20f52029c5d70a3e216a023c015004608dc5e882351615008e0298c3b004600544e0402380a6008c62a8bd08047) (ReplayFast.packedGroup 6 0x17b445e80b112861b0c07a40a7814e08d406240a7814e03cc00380eb06320c1419d86c70eca031402a8bd317a21104280839b0a42198c2bc8b8b105e122450383290f5e02e416782550006039c2438b12814f001c0758319060a04340d980c500aa0c4419c844101d601cc0538ab081e703cc5e88bcd13b503ce00380eb021a06cc36380c5088201545e881311716044c00180f28263001c07580c517622f2c5c58a9911ca1e343c487b302b61cfc46a40a789ba09e45e980a70f4613a431a88eb0c56086413440a789ba09e412080eb17a6199429084e9039a18ac0eb8617014e0e543de40f381d609043b28bd30cca1e8c2908b13143e075c05386c303e61ef2062cbd1018a2f3444e83d4818b03145e88a0714050316003805517a203cc0628a4b01d60c6423081af05d2281c54c807317a6035c29186a5169d03ce18c8bcb04522232062ca13012f2f4404b83d907c502ee5e985ed0b120fd204bcbd115322e2c3e58979105a2924232405597a6001c0828bd100aa22741ea4055979a08a45e68319000e03ac04b80c500aa001c0758bcf02621d945e68b4516ce062405d8bcf00aa04c45a2800701d61d9417c40c59796196c28281af03660ba43aa891681770cdc2e58bd280ab001c07581310eca2f3418c88f5060a0cec5e88b8b17a22f2c5e78ac3140e015204bc00701d62f3418c80971796223432d81b5179e1d0a04bc00701d61d945e68bcf0632052c05d80970cb606d43a140bb82622f3c5a28707000e03ac3b2814b03a22b2c1c488f50189025e5e78acb02622d143c1819e80ab2f3c3838b4515d22f2c38381ab14fa071a019c6990eae1c9a003c00718aa2f42003c1b901ba03cc5e98171000e04c405d8b3303a613e4331839b0a1e0c64019872d00aa06e40b880f317a6074c27c8007006602ec59583b280ab01540ae8143076614c40d7816b1132058c5d6882b109606241c2861d0676025c31d893505de10120e9c007037203cc5e9817103a62ca405d41d383a6148406e8241066e2ec4314861d070e2eb405380b10932143c5da41d3979a2f4441340bb8176145a0dccbd1140e2a7c5e540f3979e10e405dcbd1140e2f4c0798007077205c434a81b90176074c27c8a9f1795074e0798bd113b601bc5e641b9888e0dc440b40f397a605c400381b901e602120dccbcb17a2281c49f8bce836321041844171800e05c40d88bcb0372074c5e88a0717162f4c28780dd0e262dc40f68bcd046e145c56f80b715ca249c1d0847f135618f20e9c1b900de2f345e8889d07a906961bf87a5034906e65e7843917a206c45038b8b17961c4c2368bcc83632f445038a9e81f3129c6028f6b048622dc40e895501f603e41bf81a593e601d207ccf6b0f4a1b8c3fa887d1ee6085c07c407597a63f5c21b807482e3284c4168a5512d904ee05b813a82a7238c0e540858d2a2b9c04288d0828700cc0a94113834a2f42079c3bf028502461e2850c800f001c5e88a070121002e5e583370a1e0e840fd400797a206e45038b8b0362001c7b58e7f1eaa3c147c981311c0a002c5e88a0703622a64359846d1795002e4e08b0317422a7c7e4844d179636045728337016e129c0898137026a002c2d2836503a62f4c7eb866f098a1ebc194873d0d1e318c6f98c0501e622dc47480091e3620744aa80fb06fe01d44f987a5111605c40bf823f0e260a720e9c439179d06e60d8800717a206e45038ba1153e2f2c19b8009179e26245d684f917a506e60d88bd1030e11b45e541b197a22f340d8889d07a906c65e9852117a2281c44b8b9f132906466208a630ee1001e5e8800718d22954416400797a62f440dc8bcf13fa2a640c88ba118d22a7c2268bcb0a42001c33289bd1602248c19b876104a62ec4314886711c60db457e8245175906465e98bd103722f3c4fe8a990322074a023c5d702ea19ac2fc4007979a01dc5cd889d142614e402387a112da1e6c28b8b79156a2c8c2f387a9128e001c0d8885d10ae2c4a0ebc9830ec1074e34a805318a21b1a0dccabb153227f454741b795860fc451c871106a905c618c8bd3130605c43608b9f097906ae5e58ac317ed06a65e985f30bed069654c845c834717cc1cd8a8a815f1a9c05788c0832f106c132419581ba1e4c6328bca83272fe456e870c832303743c988c31795061e5038b9080730aec01c400b913e002a089c113113d061611a8aaa82f71e941bf89f300e9057e559856282bb14bc223893681f303e408c40fd88a2101207bc0f715aa03f203ac9bf12b601d20a9c24704920d2208acf19022901d608181110779005603a8bd3020a00545e5824d17a1052e19d89510ed903c630480f082931ddc4b24143888e0da20a0c15f17a504e62fd833906b5046e00b81af11b9044e2538bf5152904467f481f682173c3c4e541039fde1b5207ec2390dd103ee22d86e881ef08e438540f396da182a078cba51ec1025e19d81ff012d00c60188bce81df175c08840d5847a2ee2052c347179d027e4be8c0680ef2d0c336404795460f7a01dc80f1151005601d801500ee011c5e88a011716252a01dc07500462f4c04f807700762f3c11a80330a761cb41cf80a4813f2f4404f807500762f4c0118235008e01dc5038bcf073600cc18980fb01e22a6c5138b13035e287c1cf80a512fa0eec5d3800115160f7408187271111)))) (q (q (ReplayFast.packedGroup 6 0xbe5a2804d17a2061c026801501a601c45e88a070bae2f4c28f8b9b005e031c06b81b5062a019c64a8adf010e2f2c1cb85d70a3e06d409a80ad0df204b4244848b065e032c06784a309562f9c6494087810e05d4471837106da094c53a88da810f29c45b8407197a200540388c95010e1d2c4084087940e005407c404d818e01c40178adf009a00540ba81b5062a0f4c1e885bb012e0ba43b380871796253c071883d168a175c00a89f1161206243ff803d043e0782026c01517a61dfc2eb851f005e031c0da86830b9a287c061883d009a08cc046844318a60be2026c0d7005e031c0618bd30d06175c00a8315036a0c0c28f85cd143e05d441e804d173601c456f80ff17a600bc06185d7036a147c2e68a1f168103fe3a588db072e10fc1c5825304be01b416387b881c7175c5e9851f002a25c42428584818700540da802f062a031c1808233087a034c5e985d70a3e1734193817500e22e6c56f80e30ca617e420f858b0ad61d2c0ee8047087e030c03684f70bd1038e5e88067192a281c5b840d380ce28bc5e840c7802a03ac0ca8bd080e300545e8807101d62e82038cc9517a6005403381b5005e001c0638537023606240698315046205a45a280e3007a01c43298bd104ba0c0c3b288710e0a22fc5b840d3968a08c412e8b0f165203fc58380dd12d62f2c612833b01a503fe3b28b1e81a7055c06940e3836a0c542eb88c503c220ac442846f10f22f2c06e8068805f06d400a8007062a019c5e98c950d3216c42e08bd1140e06545178175005e08c4063811b031201a407f88c503c220ac5b5402f8d322f44634844d030e00540ca8a070b8216e4344869117362f4c64a8adf005e00f401b80f9049e0e5c30b85890226039a017c015000e1a645e8817518d211340c38bcb032a281c2e085b10b7217243448691036a0c545cd8c9515be23140f080e3002a2f4c1cb87cd0c2e06242c68589029e044c0738729005e087c5a2812b0f7d038e0718233011a24cc3a040ff807a01c43a040f9800e08cc04689330e81038e12780e30e6601745a2882b0279021e3e1808681af2f4400f801b00ce2f4c64a8a2f140e30b43a040c5940e2a64404409787a60f443e1871f05d2023410e408f917e1c82034c33b129a285a033cb5b16d2019c2908bd280cf01a400a80070642019a034c71917a22e7c4ca4067846a1f5202ac783105100d61c680c4804b10440bd400b9796037c3ee4007800e015434b869917a601a41cd850102320c645e8800b143e019c29180ff178600d404b8a0d004a22745cf8547179a12f4384406780162f4408c806708a2238c519889680cf2f4406b800700d2019c1a980550d2e2f4404740d7940e0464005800700aa2f4434c802511c6225a033cbd100aa001c0338bcd0016287c44e809681a704fc59b40978d2e1a6407f8bc3141a1c02033c00b143e015400386970d322f445c58119063201a42808bd307361a4c34580eb0cde03545ff8097097628cc21f844305d225f401b873f03b22304252803500ce131407387f1051a0a4c1848a02812f0154003869917a22f4c337806907362ffc08c800b143e1404069800700aa1a2c3498bd300d20e6c280800b0bda1a5c5e8866f17fe025c04740d380da243c1298b05141e28345e1409781d62f2c48480b70742242c481408f9402025a01ac0ff178600d452d87ca806b2c4c0f6883f01a5002e047800717a2015434b800b179a22741ea400b80aa001c34c806917a60e6c00580eb0cde03542be8035000e015434b8bd100d203e41a94035806a19bc18c8501073603ac24480b5051a0a4c3618c6d168a035a01ac4c9087e110c01a82e881af1d0c0d88b128017002c047c00700aa1a5c5e880ff17a614945c5808f14660ba41ec82570e7e28da047c00700aa1a5c5e88b9f02022f4c02a80070d2e2f442928c610a46046418c80690a020e6c337857f0312023c06b848904ae06cc25e828d052605dc46b88a30cd21b4a080cbcd113a0f52047cb8b14021fcc0f68a4d14b623043e582970db22a0a005c055000e1a5c5e88b8b00d214045e9839b0d261a2c075813900162f3444e810114661f6404786170ec21624089400b97a60e6c337899d0c862ffc005413980aa001c34b8bd1171604e40a184bb146610fc221815d0e262f320a1c00700aa1a5c09c8bd100d22f4c1cd850102862f3444e814b187a2b7c508415d800e2f445c5831900d214045e9839b01d619bc3de81d7006e019c568414b979a001c02a8697113a2f440348bd30736039c30b8adf1421050e5e9866f17fe285209cc055000e1a5c07c8bd08263020c0bc8be103b1046602a80070d32218a089cbcb122602b419784e4821b2d7c0af8b3d023103e650083d9171610ec3b9863904a207b40f38a49189101a603480f9107e20e41f840f9800e015434c8bcf168a2c4a040c50501aa0202034c06900aa001c34c8009179d03ce7028c4506ca1bec07c40c597a619bc1c8848b160a190a034c00700aa1a5c5e88b8b179e2ff4034883f051e2a0c39b8b73149a2302034c00700aa1a645e785d880cf12bc245806900ce043a058c41112aa0692053cb33166212f202ac0a700aa20f4451892880ab03140038055014e25444a68bcd0676090413c8bcb17aa0c642f581af074e14241a989bd01d62f4c5808665027214843b082530cae) (q (ReplayFast.packedGroup 6 0x1aca001c015000e32543a0806d1866325402487410006015c00a8bcb173601345e7850f000e3254024874100062f4c1cd8adf18c2025c030405797a6145c02c85250fd5000e00a8007062a01b40138bd3173601345e7839b192a2b7c2f983b9079e0f24037851f18be21240d481890b1a01f412788d100f62f4450389a9030e2a643a087931796015c27d849d00d20e843b0800300a227a461581290ff602e43dd840112fe022203ecbd3009a2f3c56f8b9b0a3e06a42c68c5f002a001c18a80270736020c5e5850f074201f2041c18717a101f65e5808d01660364316848b00a2026a03cca0717a101b6024804d179e325411982310ca20162030cc95009201345e7865100b3005418a8bd30b66318c0ba84bd0d82093c0648bd10ab2281c3a0404980ce28bc5e84027804e019c64a8bd1140e2e1c5b84027802a001c0138233192a30cc5e88a070e81009e0308015062a01e4024804d179e2e6c2808bd307362b7c0418adf1736013403c805900c2005400380eb17a62f3c1cd850100da12240248027192a0a6c05e80c1017e06341a7818b04ba003c00b852500f608c403e8bd1010e2f4c5e7839b00da287c2438761106216cc28b8b310635021e589883d107e1d9452e88bf0d260d343a0809d063d020e0a08b13105621040ba808718c223fc08d87c70df9018600a831515be2f4c5cd804d179e0e6c28080790912012464a858f02e6018404381790f8e022c041882b108203bc604408b9626287c24384030a461b040148c630261021e00a831517a60e6c2bf87f102821b045898257105620e425e853f190a2f42030c00702e60c5412c823300c209d44838bd101161d045068141178501665e98bcf0532060c0be85fd0a020e6c02c87c7106101e600a8b9b17a211145c5831515be0134329843f08862f3c2808bd3073601e40248c6280f325f40ba8079099603bc37e84bd01ce2bc203fc31512fa010a024c69917362b7c0268bcf0a022f4c2f9851f18be0f2c1cd861710622f442228b8b0ca60544424808718da1d8400a85cd0a9a0c5403c402797a601345e78b9b0092009c56f839b0a0201fc244811f05c6287c0a88015011e031c589408f97a601345cd8049004e2b7c5e7839b0a0201fc244811f05c6287c0a88a6700da0054589882b10820c645e880a5009a2e6c5e9802715be2f3c1cd850100fe122408f815100920b8c50f8b13107a0054415884101be048418c83090f8629ec41c883f00ce32540478451117e03343a080d6814b094c0ba86fc80ff2b7c5cd8bd3009a2f3c1cd80ad00fe032c007817917d20292065c015009a2f3c5cd843f15be2f4c1cd80ad049e012421280c70a06287c589407f973610fc5e9804d00922b7c5e7839b015a00540658b9b17a2009c026804915be11143298b8b02da02940078bd3179e0e6c05685010be605445f48a8b18da047c03f898f0915032e12784250a06287c0638b12814b2e6c5e88445170e2e2c5e98adf009a2f3c1cd80ad001e1b043298501002a025e0b68517062a1fac5998b310b1a01e404c884100fa0504589407980d62e8a024c02715be2e6c5e9804d179e0e6c056801507960f341e387c7170a16cc28b8b310d8205ac024844517a2194c5c5855f0b1a0c544be87c311c101265e98bcf073602b403c8121179e0f2c5e9839b015a1f1c1e383cd002a037c2d9851716621b040b58049143e2b4c589884114b901265e98bcf0736005430b857d009201f40ed4079979e1f1c1e68bd302f2163c36087f0804f2f440268bcf012e2b7c5cd8bd3073602b43e383cd01a6032c00a8067170a16cc28b8b310d8205ac0138ad30c2e15f403e807f03b6012451984451406194c49981070e4501265e7850111fe24ec02880a4804f0e6c05687c702d60f3436083c70a0201e418c897d0092301c01384c912b211ea04bc0d3002a01345e78bd30736025c28180c7143e2c4a04bcb9b17a6013456f8bcf073602b43608b9b17a601340698bcf0a020e6c00a8adf012e287c06d8653162620ac420831917a22e1c0ba80790dfa039c077855e812f032c00a80df009a2f3c5cd850117a60e6c56f8403151631b430b857d021220c45e8809704a60ba408e807b00fe122c067844481b7287c0698067192a2c4c41f88391849034e0658adf17362f4c0268bcf073602b400a80df0a0217cc1e581511516140c636853517d2185c5e881091062025c12982e9023a01ec03f848b088a033e3298b8b0a31032e56f8b9b17a601345e7839b015a032c2f98c5f0796140c29a40cb95be01345e98b9b179e0e6c05680d3019e032a069cbd117a6163c56f804d17362f3c1cd80ad002a3254503874101ae149436087c7018e034c58940d797a603bc56b40d3979e0e6c0a340cf809a2f3c5ea801481972f4c2c7804d179e019c56f86c10fe2121c0bc824f00022f0c5e88a0f0dd501665e98bcf0736016424140c79082036a056c44316f501ae035846280af2f2c06e850f000e0c54049806d025e02b4067805680f32f2c06e850f000e0c54049806d025e02b421f805780ae122c3e180790c59030e5e7805118da0fb450f804b00be1a6c0ec8175108216d40ea40259796143c7b582531116066c09780ad0406015c46f84b91f26009204bcbcf1796143c168891304a5021e03e802905d101c601e820b03bd01360178b9b0011) (ReplayFast.packedGroup 6 0x15400a806f1796037404583a117a6018418a82350c7e05d40d781b3030a2a2412982e518c603bc5e44097988e015457b801500c20c5431f8175030a02645998b14812b015400a8061062a18fc4e08841105605d40c28099173d022e02a863f17a614842c687eb0a2d022600c801d0a1902165e580dd0742143c2294077802a0c54035406f940e016454f406b802a2104415804280ab2f4c02a8bd080c3001c00a405580b208d434a80611796005431f83ab088e0154042406180b2009a025c6d106ed01165198045002a06d402c8511179a000c34c80eb11262dba022cbd30efe013c5e589510f1e0184035804f179601145e789510f1e06ac4828181009501ae5e58bcf0e0e2b0c34086a103de0672030cb45179d013e519805912e62f340018be4809725445a2883d02c1011602c8015008a000c4568bd10a3501162f28bcc8077012c027810e805f0cec4a68a5c801302344b04005802a01bc0028bd11c32385c107864d00c211cc2708997008a00ec0178df30cc200245e88a07005e2a6470c8e1700c211cc01d81750cc201dc0468517173e01240358bd280ef00140018bd1140e018a004ca99000e05d47aa8229140e3f2428b8009173e012478d8bd300d6023461987510ca61d047c98829004e072c48d8d81135639fc78280f280df2f445038e191c2e0184239803b02ea00bc3308a9900de023428b8b9f009201ac5e9406f800a2f445038bcd0006018a035c0e70d8201aa036c1bd039d01ae2af855d0ca6054a031c00701062ddc329893280c300145e88a07000e05d44368bcd00060c4c029c08309a62dda023c62d04d6194c11b8b72808b2f4454e8bd114021f943e080630ca6193401d8175000e0c4c0228bc70bc62f4c0e488f912ea085a022c653007605d402280470c9a05d41898045097a2f445c18b7d0ca61f943e083a5000e238c2a28297126608a43e18bcd06da2d643d389b913de01dc3c840478ab2155c6308bd2808b00bc5998516807700bc4e04005805e00145948516800b001c18982350faa024c0ba802f00b200ec5e78bd10cc22f4c11280050cc22f4c0738a1f0d89001658b883f1072022406e8bd30a4218fc3308007062608d43ea809301ce158447188f30fca085c00280611c32385c2398bd115320c4c11a87d5052e20fc41c885710b20b5413d86a7037a100201dc02f0c9a0c4c01d806d008500ee5e880590dde001c5e8802f02ea1984189805915320554502897900d62f4c112879f136500be003864d0076011401781e4808b2f44503803b179e19343e087e50cc20114029804700a61a645e8803b179e281c49f40479796011c5178bd0808f011c5e640458bae011428f8bd2808f1a645e8803b179e0654348868900de06d435d83370cba319c09d80aa808b06d418988c50086011454c873104aa097c02386530396238c3208bd280a7022c037803b179e06d45e88313012a00ec5e78b45011601bc0da87c117da014c5e686cd0b0d02560c380c517960c041858337179a014a045ca0717a101be5e88235010500ee5e8803b046a020a01dcbd1012a01bc045806f00b21a5418981b5007602545ec8bd081172f2c18380590f062f62037c0950c9a06d4003831301162f44037809513bd022e0ba8845012e194c61989750115025e0378b76812b281c5e8408f92ba0fa2037c00300de2f32045c52b008d01f611a8237045201f45b7408990a22f2a043c1e303d6160a041c2370452146c03ec003179901ee456800316e501e618a82c480d72f645e8403b8f261e3c180402f802a2f3c215806b005e01e40da893d02ee2f444488bcd060e2f3c02c803b12c6195203ccbd10d2a08d406e89f911222f34183894d179e016454c8985140e2e1c56381cb04fa1d945a289c9106900be03d8bcb005e08d403c806b0d2a01f419d89510a1501f65e78157027e2f2c3838ac3035a206203dc015179e01ac5e5807b046a1a5402c81b5036d01ee5e58bcf005e1c1c0358015062a08d434a815902b606d403d807d10a501e600a8bcb00d608d434a87930f1e1b1a017cbcf00b22f2c017814502ae2f4450382ca805f01ac34a8bcf00b22f2c5618015046a01e45e6802f115a22bc51c86b0805f1a5411a8079179a00bc5e88a07170e2de203ecbcb158616040d68793060101ee19d895112d501e618a80950b3101b6420888e80d72ca428b4067800e30cc4be4061856602245e64059820a2f4a02bc09d024604945ee405380062f92024c315014d009e5038a9e8007000c0138bd10f0620a2001c0150006012463180370366145c012cb330e5d000e0128003004e2a7c5e8404d953e2f42012ca0717a1000e0248e7f002a000c5e98b9b009a019c64a8adf1796014c5e88a070e820094049808d0d820182012c02504660162012cbd3002a2f2c7aa84371f92001c71f8d8117ea03845ab84a7154e1f5c45b8bdb01ba2f3c18a8f1b1fae1b0406b8057002e01641148e530f0e018400c8021004901865e98bcf0a1e005418a839b0186088c28b4059802a001c49940578f8624e41274053938201260248bd3009a2f3c001805280932f4c0268bcf004e0054003831517360e6c56f86910d1217040d4858917a201240138bd3009a2f3c2f98003073631b42268c688093039c0498049140e2732024c06b0c5a0bc40a48112800701e401380031546))) (q (ReplayFast.packedGroup 6 0x39c00b80ed0ac1015e5e680550189010e0218021179e2f4c291843f01ea0e5400a8021179e00345e68bd10a1205d418a80030186094c0294043802a00fc16f8009002a00845e78bcd17a200fc16f82e50a12217c0ba8bd3062a000c360824f165e062402184dd00a62f4c0108bcf00e200fc16f82e506762f4412981650836005c54583ef01da287c02e83fd08a1010e0068bcd17a2015401f80cb0d162f4c3e482df0086194c5e680550189010e0ba80ad0fd6157c2ee8057090e2c7201fc01517a20c545e6800302ea014c00a8bcd008605d4024803f00aa01a400a803f008605d40248bd30d822ca4599806d002a00340218b3117a600845e7839502ea2ccc02a8bd100c20c5401e847901860754064805f01f901b612980e706da28a2034c09f0171018622685091605010e0068516807f005404680d117a100ce5e7839b0a1e01440934021801a11640108bcd00aa00cc32980c4806700345a2803310822c4a019c015000e24cc0838b450e5e2ccc58e402197a2020a009cc0501363602007c56f01a500365e9801500aa004c0078033134a0034547844d17a22f3400185c90042003c021841e804302440498062801b003c021882b002a2f4c007804300662f4406e8315179a0184043800d00d2251c4ab823701990036019800f17a6010c03080871342269403e8055179a000c3fe800d075a08dc0d0806d0d4d003600a802901ba0c5450b8341065e003c0218bd300c2147c2ea8033134a01f402a8bcd13d627b44f287fd04aa097c0068371117628a415a858b0b1200fc047400d802a097c01480dd062a285c5e9851f0132003c2ea8033134226940068055049e023445d81cb0042194c27580d709da0f9456440878066003c5e78419010d018600a80dd005202640078033134a01f40068055062a2f341df83b907ae0f6c1d187c3179e023403489eb13ca02243fe8255004222ea009c505002a00a4009800d001e0f04273869901ba0ba426b403397a600a400a80610026147c34c800f001a037401982330f8610fc1b8873b037e2464226839d086900ce00a800f0782139c0198bec80c32f445e68003014601840078bd100862f34372842d12f22cc43514043802a0c54021406197a600545e6800f179e0ee45e88055000617cc581844d00c2024c03140d7863a005203ec015067a037401481c100f9033602a8bcd000603040668b8307f5034e00a87c30012093a007c045001d034600a8055179a000c031401180aa129c4d68d80801f2f4400a88290f3e01544448bcd0006003c02a8bcd0006034459882f30859003e462810700c5003600a81c5108a0044007800d17a6109462e4099802a0c5411881c30601005e0cb80148027005400980170462026203ec01500aa0c5403e830880ab281c5e840298f0600a2010c021003a0de415a402980aa00a2029c05500a5018e02a806280f7015403d40d180aa2dba023c055008d02c602a80b0819f0154389407580aa01d2066c055155d02e602a80b88197015437540c780aa28ba062c0550e25030602a8b72817b015406040a380aa146a045c05516dd00e601c8996810f068c5e7408183262f42038c42100a213fc1f7406f822e2f4a02cc0dd075d013e63b80f6807703ec56a8592804b2f4413d8bd9002a1bbc3cf8107004a028a016c03b005a1e0c040403b805a01643c18028805b015400a81a7005a2f2c03c8bd1010500b65e88027122a2f34001801517a205d41908053002a00ec0d3832111ae23f448a8bcd00062f44503802d0ca6270a016c01501d6069c1908095005a1b0426881e8805b05d400a807101ce2f44016856111c6013c54c8b8e809f069c00a832102ea022c0ec80d1010d00ee5e88082805b005459987eb00de039a015c31500760fbc016802b017900de2268abf0c6100d6430800516c500a600a8315006a05d401480c7002a2f4c040804f179e20f401e8bd1144611341cd807318da1bf450f85b508f200dc0ea402997a6013c5e7802915a500de02f83ee805300a4063804f179e00545e9839b0cde144c0538252806b03143e74029802a0c545e9858d009e2f3c1c780c7018a005404085010cde20f463180cb006a01cc5e785010a4614942a48ad308060394127803700521cba01ac487162e2ccc0038bd30cde16343f8865315c627045e88a291446238c3a28719148e0a0c01a40cb818e013c5e780c5010214045e9883d138201cc2c6838f01961524569840d01d205d42ab40cb818a20f40638bd30cde121c3f58b16818f2f3400188ad17a2146a062c045010320a45e8404f97a220a40638c5d018a013c5e68bd3107a2d1437f801501ca05d40598080809f031c45688fb17a220a45118a07009e2abc55b8ac1031e2982063cbcb10422f42062cabb14262a8c5484043836a010a011c9870322008a029ca07000e014a005c00b0029020e11a8082812f025c02a8102815f12fc05740c1800615ea05fc6650ce502f618a89d28173000c5f240b3862a12f2056c0070d9102ae0868114814f001c55040a5800e0ac204ec7d7154e2a9204dc7730b7a094204bc09704ed02664688bec800f001c00a409780aa1b5a04ac015000e08cc619408b8e52077a044c95f16fd015602a8bd080df00f4614406181120aaa02ac08b00aa18fc5e98521012a2bdc06b805501162f4c2908095012e) (q (ReplayFast.packedGroup 6 0x540008009089a00a40758229062a2f4c0088305099a00345618abb179619bc17380b7001605fc145400d802a0004014822901d60c54008830509a21a2c2668693098200345e98009002a00045e780eb002629e42268bd1140e001c1148175036625f43608395100a03d44718017052e1c643538653050209c401b8c6d121e17b457f4017802a00040758229062a001c01589e6802700540008229011a02d433f401180020024226800d066e2f2c55f8ac3179e01cc00a800101ca0b9419c832b17a603ac05280d503660ba43608bc514b20a4c05d400d802a00040028bd3001229e45e88a070052001c11483150d76235c5188bcb06560ce4266868b157e2b0c5e7866f11920e6c417829304fe01bc0a0862d0bda0a5c57f869b05fe1a9a004c001002a00240148229062a0034268888d0eee2f2a006c001002a00240148229062a0034263888d0eee2f2a006c015000200240148229062a0034266888d0eee2f2a006c01501d60032007c01500022f4c053800704520c5400185230d82019c046867f0ca6279c14180bf071e01ba001c00117a6039c0eb80030fd5003600a8001000a2f44503802915de2f2c35d88411626287c5a2801500022f3c0d98bd3014e2f2c018822d01ce1b0464b897c80132f445038a9d152100160008015005211b45e58bd1140e144402640038ca602fa000c001000a2f2c02a8aa30d6500065e6800300aa022c5e98001001a01140044001979a22bc5e880051796000404d400d802a2f3402a8007046e30cc32980ce801300545e68055018a194c5e883150006218c28b8b3312fa05d418d80530166039c57c400597a22f3400488b100aa00340638bd3046e22bc002800f0ca60312007c015000e05cc18a858f120e247c04685250a46147c127807f00ee095c52b854904a2287c2ab88e30d520e742ec8bcf0776140a002c015001208dc5e9800d000e2f340b98055062a001429285230a3e03143298907011a093c0248516800b00143298bcd00aa0312002c015000a003454c8829179a031c5e9858f0ab61fac471879f136500265e680550006022a002cbcd018e00545e98017179e2f5402e800d000a00646478bd30b1e01545e68b1d018a194c3f54005800a0054006801717a600745e78bd50a46034a002c015179a000c02a8021018208dc4568025000e00345158e531c7e0044702833310aa39fc45b856d05b2005c5ed88af00322f4c00e858f0036007c2d28fc9179e3d547eb8bd502de3c6c18a800500122ccc59887eb093637cc32588e3057225043c38203097200ec00780d31e0a00040098b6312ee02ac04083630e2a025c08889bf0096266c38c8039008d002600a800d179a000c02a80210182005c11b8bd3003a2f3c5ea82610012008a012c01501ba0d04349876c8047015412787c7087e20141c388e315320662010c015001a00645e9858f002e2f3c5ea8653012a1b043f58b148033003400f801b00aa2f3400185950182194c5c38c2d17a5005e0228b451626008c00a80291cfe001c0068a2b1ca6001471f80111c0a005c6f9801912ce2d8c4bb831500d6182415c89410f0e00d47828ab3066621543d88fc90ada0dac37b810b009e2f4c63b8021107220fc00e8bcd011a093c00080bc8047005402a8bcd0006018a010c01517aa302c078808106c601d47aa804a803b08c40d781668033031c5e64017808a1162008c055179a02e45168bcd00aa032c0088bd308b200b2008cbcf001a01545e680030032004431782da802300445e78017003317f45e94017802a2f3c03c800903761f1c0a688d880232f3402a80b8801b005406e805517a200845e7800d067a016c008806117a6005c35f83a108a604cc61f8026802f2f3402a80cb179e2f4c01685fd071e101453280a080232f4402a801700222a743594011802200340108bcf0a120edc2788bd2802f00540108bcf001a02142878015003a0084006833d01ba0a1c5e94011802a00340108059179d0036006801109a200fa008cbd1002200545e68055019605d45e9831500062a7444480630116014c06280ef011a22bc216825301ce194c000855711f225f447189e10049004600a8bd100aa00fc0ba8bd300422f3c06e8315026e00f40288a9d0a1e1acc07782e105ca0784397805f0065003600a801700220e84017801500422f3c0288019001a2f4402a803f02ea2f4c06e831500c2009c1f782e10ff6017c1728c63004500be00a801104a62f345e88175062a000c0294011802a005c0148e7f1f262f440068bcd00aa032c5e98021179e217c02e80071c7e38141998fc91e3631f443e858d00823c147aa8b0300222a6430f809d116e20740588f6b148e02bc14b80d0802f00545e8803f179a01540658bd300422f3c42f805d02ea037418a80030086005c034806d00ae024c046825300e225f412788d7005e2cbc456807b0312194c35780ad01520afc1648b1a80af005403480071266194c02b4071887e03d2036c015179a0154003806d00422f3c2848071002a00845e7800d17a60c541ca80c280e300540468055062a2f344be88d7017101b64998653019d01a65e88082802f2f44041801509ba2f4c0108bcf00e214245e8885f002e017600a8055179a000c360808d00c5005e00a8bcd17a20154065800702ea2f4c0108bcf062a015c329897504a6) (ReplayFast.packedGroup 2 0x200240028438800300245e880010f262592000c015000200a4003800517a62f3c0048bd1140e08a418a80a7004e2c0c4148a991796113435d892310821e7428b8b13143e06cc001800f0a461b040328067011a194c03189e70cde1a7c52a847e8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408084408002400000080002000000000000020009000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408084408002400000080002000000000000020009000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408084408002400000080002000000000000020009000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 84, 87, 101, 157, 175, 202, 205, 219, 226, 230, 235, 243, 250] 0x408084408002400000080002000000000000020009000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)

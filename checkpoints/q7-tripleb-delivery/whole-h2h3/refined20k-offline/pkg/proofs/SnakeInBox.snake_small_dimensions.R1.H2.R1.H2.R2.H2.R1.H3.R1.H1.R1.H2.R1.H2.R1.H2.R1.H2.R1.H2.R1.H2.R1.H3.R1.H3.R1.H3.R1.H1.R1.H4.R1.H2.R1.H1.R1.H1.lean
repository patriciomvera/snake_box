import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c63867)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1822c4568a9) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc728e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5)) (.fork (leaf 0x1822c4578a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45a899) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b897) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644a889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18628c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a895) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a453889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x112a23)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb355f2bc)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744d81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023e470881)) (.fork (leaf 0x1822c4578ad) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45a899) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2944682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x73066)) (.fork (leaf 0x1622b448831) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12689c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3346288d)) (.fork (leaf 0xe21bc3584f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xda19416825)) (.fork (leaf 0x1ee2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb155b2b4)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x4e01c)) (.fork (leaf 0x1822c457831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x10d1e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d45689d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43b839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10ea1b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb5563234)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa33462845)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea35462855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1a228448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19626c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x15222414809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45288d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x6a054)) (.fork (leaf 0x1822c456891) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822f45d8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da3446688d)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee3cc738e3)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x102139) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0x12c828))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7)) (.fork (leaf 0x1622bc54831) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd219c32863)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b435865) (leaf 0x121812))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44888d) (leaf 0x130830))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2e45b837) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e63ac71863)) (.fork (leaf 0x1722844c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b43582b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45a8ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12223c46889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x106a0b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3446784f)) (.fork (leaf 0x10616f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4778e9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1da2f45682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2844f897) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x14624c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2102202402803004)) (.fork (leaf 0x1101b1) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1822844e821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb255d2b8)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5602c)) (.fork (leaf 0x1622bc48831) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023c440871)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1d239c728e3)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61b43582b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0xe618c29833) (leaf 0x12781e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d45683d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce38c63867)) (.fork (leaf 0x17626c4581b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb6565234)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c53867)) (.fork (leaf 0x10f19b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc54839) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232462889)) (.fork (leaf 0xe21a432849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2444788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2fc588af) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1de3ac738e3)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x85)) (.fork (leaf 0x1e22c4578a9) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a626c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861)) (.fork (leaf 0x1722d44c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744888d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x13683c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5783f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c63897)) (.fork (leaf 0x13224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x1b627c4d893) (leaf 0x138840))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc56891) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2b452825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba3546685d)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a839) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1d639c71863)) (.fork (leaf 0x1722644b889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d236464889)) (.fork (leaf 0xf21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c69897)) (.fork (leaf 0x18622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x79072)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1101a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227448821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21c434867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1e22c457891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf61cc35863)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc53837) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x10f1e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224447889) (leaf 0x132834))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb215429845) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb5d64234)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422744d88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc568a9) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec35863) (leaf 0x120810))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x14227c4d88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x6b056)) (.fork (leaf 0x1e22c456891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61d439833) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744c895) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc35867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14227c1081f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62744d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x87)) (.fork (leaf 0x1822c457891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1b22844c889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc29833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45a89d) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3ac738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43b869) (leaf 0x12a824))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb4d62234)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a26c4681d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x20238460881)) (.fork (leaf 0x1622bc56831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c4784f)) (.fork (leaf 0x10a16f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778d1)) (.fork (leaf 0x10e1a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d454839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1111f5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc29833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d81b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb2d5e2ba)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232463889)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5a034)) (.fork (leaf 0x1e22c457831) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10218428821) (leaf 0x2023e440879)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac2682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235464859)) (.fork (leaf 0x11218d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1da3ac728e3)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xda19426845)) (.fork (leaf 0x1722dc5a839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43a839) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6d66234)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3eba1aac1dd1f590d4626b84ca8627282c594418183020c4a0b0cb1d0f622c7436981610da10ce6575833886430c7c5c08320869b29f452143459ea210547a943419f32137c7cd433d915e2ebc456433b90f22f4c43b41dd9f5207747d543398d461daa19bc81103350cc6593899912790c9e09f8163036d0c5645a88b7166d0c4e0a1819a86232044452430b87d62e041f643099b4e082c6d4430782ae11dc0d54305914e2f4c452430394ba0c0653e82ff9066290a04cc0991642171459342f1963a1ec417842fd898a2caa17dcb1912fe17b430c42f1963a155c52e86d085cf06dc168880b11590b961f383ef00da10440d042e182ae0ffa16fc1cf0cfe19da16bc93d17a224ea16acb27128e2b5449b42d38f0e0b4645c88b3036d0b2e4258a7511490b1630e8b1885870edc15cc4eb09810ade2778aef16410ac64a282b085670bd417b8188856325240db42ad8c422c62152ca350df90a8e59084eb012e07ea150c4eb09da1dba14fc10f02220682149c8d511b2066a146c2ed05d20622144c4eb16510a1e16982d5034109fe7e58fda843b0874706427d843a382a13cc21d1c1109de10e8e0684eb087470241e183c23482139c1e11a3d09c60f08d1c84df078468d426d83c234620f5c1eb1a2509ae0f58d1084d307ac687426783d63432132c1eb1a1507b60f68cf484c707b4679426183da33c212ac1ed19dd094e0f68cec8493002c672424784123232120c209191508e61048c88846f0824643423583e631aa0fcc1f918b508c60fc8c5883ff07fc626421383fe312a0f7cc3d042607bc617422f842630aa116cb130ab9018658a80608457205c502422786da0d6a112c7070d0a1b5a033c0670311087e0828b1a843b38040008e02840333dc3458cf883ef1ddc3bc877b0efa06dc46488cd166d07d66318c6503e316b458f41ed99d2073c67541eb9a0e34240acc6a50d4e2c840ac8b2883cf33dc5b58cf883c334540eb8d1681f717bc59140f399aa334c6538b651951002e0058ccf197d002e10e80f30412323c1028c81040231c40fc8c6101f6079c0f581ed03e207840058fd91fae2fc2005c00b17fd07860f08c0c83e307d460b41ed83e230920f5c1ed1869079e0f38c4481f707dc62940f3841208140f981f903fe328c6528c911926323463e8c7f18e631b462d8c4d01f607bc0f58c2d185e30a460e80f3183503ee61e8c3701f62c6a10ec209040a07cc65c8cbb194e32a410a8c9f191a31fc6358c6316aa319210acca9194e32445af8c928427084c60c81bd1835084e0f58c1c8413320c0e98c84840b07cc1008c6e83e7081410481f303de07ac61f8c41187230b46178c29183a038c60d420983fe313a102c1f918b9080610081ff03ee3142100c1f918bd07fe6238003189107e662a81c318ad07de0f381f31885079e0f681e7186507b60f881ed184507c60fa81f1182907d60fa81f71fae3f545f741f780162ff20fac1e1181507ce0f381ef1861079e0f681e7184107b60f881ed182507c60f881f31faa3f4c5f641f380162fea0f8c1e1181107be0f381eb183d079e0f681e7182107b60f681ef1fa63f445f541ef80162fe20f6c1e1180d07ae0f38c0f03d607b47e78fcd17cd07b60058bf483d7078460141e783ce07ac7e88fcf17d107ae0058bf683cf30140f0cb151801002e5888bf2801300245d1800a83bf00245d0800a83bb00245cf800a83b700245ce800a83b300245c9800a800f00245be800a800b00145a3800683af00145a2800683a700145a18006800700145a080068003000459f8002839f000459e80028387000459d8002837b000459c8002836f2c5c5898b3283432c545888b3083372c4c58b8b2e83132c4458a8b2c830f2bcc0054185904e001a0c1c81f000d06063f8800282ff1f7c005417d8fba002a0bcc6bf000d059635d800682c71adc00341618d6a001a0afc6b3000d0576358800682b71abc003414b8d5a001a0a1c673000504fe2ea8006827b1744003413b8b9a001a09cc5cb000d04de2c98002826b164400141338b1a000a092c587000d046e2c08006823315fc003410d8af6001a07fc579000d03f62bb800681f315d400340f58a86000a079c5410005038e29f800281c3001c29e800481bf001c29d800481bb001c29c800481b3001c29b800481af001c29a8004818f001c2998004818b000c2988000816f000c2978000815f000c2968000815b000c29580008157000c29480008153000c2938000814f146c00440a58a020022051c4fd0011028627d8008813f13dc004409d8926002204dc491001102461cf800881170e74004408787360022040c399001101fe1cb800880fb09d4002407984de001203bc26d000901d6135800480e70994002407184720002037c163000901b60b0800480d705740024069827e0002033c13d0001018e09c800080a302ac002404f814e0012022c0a5000900fe0518004807702840024039813e001201bc09d000900d604d800480630204000402f80fe0002016c079000900ae03b8004805301d4002402780da0012012c0310001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3c6a13bc27707223c2a13bc37b1e3109c6138827708e638b213bc4911c7509c62448e4884df09bc13884731c5509c62488e3884df1224723426984d209bc2398e2884df124471b426989123912133c26704d211cc7134269892238d2133c4891c85087610e8267094a37c2133c4931bfd095613e8255094a37ba12ac4931bf908de13c8237094a37b211bc4931bf508c613b8231094a37aa118c4931bf108be117827103fe33fc134422f9a4634a2109c21304de099c12a8cfc8427348c69341f5846e11740fa8231042608bc24b44ef934e2c9a1eec94712860f7415843f789d613bc1fb8b28892b297417f4083838602c404b808287372cac26b839a87b3104c1ec44179332269c1f1836085b314445214225844a2c72161c2c31655076e23681db082e0b6424a44c9963e1d2c5d9874882cf075c209814d035a051c0b344c5965613245c884c4820b041408444c189822caa265c4cb16550ffe1ff8b288a7b1dc4590453b8eda2c8229cc747163d14de3a28b1e8a6b1d2c58f45338ede2c82298c6d9163914be00087f28a5b281c594452b941e2ca2294c0051059149e5028b288a4b2834594451983be1462074c0e91631148e30c8b188a43185c58c451f8f3a2c8a28ec7991645146e0e985da8a2f24f45934515926e2c9a289c93f164d08ee000823a8a1f07644d84141839e0502285c1c3010503b60768b1881cb039458c40e781ce2c62075c0eb163100ce0de803288031004594440988122ca2203c407165110162028b288a13076c24a4197832e2c720c8c191163901ee001807a831b063458e419383262c720cac195163914160e7867683fb07f45904233800e08ca101c2031641140e36b8b1c8a031b4458e44ff83be2bfa27ec93b164d13ee49a8b268013002458144f98f3e2c8a27bc743163d040e0818b1a8203040458d44c389862caa16bc2d7164d13c60e1859489db1e8459144e58f362c8a20ec7971645098600485228473105c20e8b348097012c2ad8b1c83ff098411c8cdd19be335466980f309ca08e466e80f319be32fc6618cad03fe324407d8c9289cb2c6408b8cbd198632b40ff8c91017a324a11cc239197d0f1e76383c71d9113763cc8b22831f063c58e40bf818202fc0c444db96321eac2d582c489b32c6c111805902010ebe6aa870f1aad0c1e1d78188805b00b40138306820f041c58d44d194ee131e5238bd5147d125e24b8c3a847308e4663434186823e7a25fc3411f3907d60fa8c6688bb117463b44bb963e16a425d44bd947e290c1e188650a8d12ee58f877b0e8d12e6240846d166912de6d3877f1b5112d658f8b210ef21d2c0a5877089633b1c4a58ec8895f0a341b8836089571c740e081b7094f00140d044a59bce08146f244a39b6a36dc6d38da91b362dec6c944a19ce622ec73a449d8ed62c8224cc35916ba0d8a23cca8508f22ca2228c157080d100e1688451036d0ae61af8b8506b1092653e83e5147d09064a38943166d08d615c8b2a842b093c26b83e6841311fc0b68452840b1f4c59141f38d461bea0f6c403165107ae0de854683cf20cc52a888083c32c7c3a58bc10e8d03c6341874281872c8434d87790ed9002e0f3849903c207ac0fc8d0503da090411a800b03e608141048ce519ce08540788c93192233546698c6318ca030c3028b1881e331ac63f82491922334c63980f1163509266468c7b1916328465a8cbf199508d611a8c9b049203cc6584241849203cc1208cb5199a002c67344999a4634b20f3cd411a7e126469781e71a6112660fc8d0104d609cc131cd231a5507e61318499047233340fc8241196d12666718239198e32fa11cc1f9196632c410a81ff83de325a0fcc1ef046a32720f7c239093212740fc81ff092e07ba24ec1f518d1126622e8c78892f30dc2b98c38892737cc0038df4892338bc0028e30891338f441b8e3e87232c6c78083911e05121e7b88a5f1ee511ee7dd81df1f79091e7e180091f89090611a8ca1048e11741028c7c846b090423d81f5046911ee22e8c7a83eb318c63281f5011e2c62239cb271c42206471141fb83f62c82234c6890e85119e59086a30f921dc222ecc73013231d222bccd319aa19ac33281b688ab39b47408e831ce639d47338b8b1cbd11463ff8880889f1dec3bc82d0889b000414082430475112e3a48b1e884f3d442138f52888f20cc52a8a44887b1bf40ad8125036d10d621987890629056e37d815b0df910ce3c6879105a1108e2638b2a884326f44df819a88371b4c58e43fd8f561ea43d78b19163a012407343f7902e24fa1f2c8431092066a1f1c0b516350f86208841303410f7e7a88a1b1ea50f7638b8b3687b7295441d8a4087b3051c18543d78826051c1f543d58826051c1f643d188122dbc20142119b4e08446d443cd8cda19bc59b43cb8f621e621e3c95712a206da1e2c939164d0f0e4e489c703350f066ad8d6e8213042458d43b9902e2a0c1824351874a0d421d8c93f176e24f209fcb19027e04f430b43a1885a2cd21cfc69f14090e767c181db1f090e6e1d584ca87333d447a98a29145606da1cbcb1b0217088c085439382162c6a1c6c7b11645041658d8b5702090e261ae8b8d06b1026604c8b1a870f3a5c756438394fa20cc521437b9e1e076478843559f4a0d521bbcb8f09910dce3b98b2086d30eac26141dd83ba)) (q (ReplayFast.packedGroup 6 0x8ec336825f0cf329f44524677807a00ca33ac47708a519ce52e8a4a8ce3297c43d466f848a19b20b1c4f702c614e2336c25d0475199e02080328307060c293461d85a218740db466585a206dc4008880899b13ac2664093963a1c1c3428225175214c2042c0930109061638381b6827713ec0c28513027606da331cf5b1eba0d1479f8f4487a33d147ab42139b4e1e0c6d441ef8c020f42079c1ef01e6084a330c27f009607d232fce531ccd06d66aa81b51aad197658e81a10b82010c0cb465b9172179a2f7cb2903da2e0c20345db8aaa176c2f746599e663d1207fc1f30d4603fa32bcd550e3a355a32acd7d1b09194e59086970e0205941b9465196421a5c29e81650e01193e0888b1a8c9b369c3c28da88c9704b40d046498ff214ba323c29105160622322c02f0311190e4f284f68c8322a45e688aa870729741c1463f9d3a3a9231ecd550e2a355a31dcb291e820d142cb8f491eb6180a31cce0f04a238422efc5df164d0e0677883811de5180620786008c6f144c09d84fa8c6b369c3c78da88c671a8c53b81f301ff03fc380462d8eee18b22e9cb210ef2174a098c08f0b560392095ccd519a604ac09881a08c631084223462f90162502316c77d166d142e75f8ed4810b0214285462b9daa3ba221ec0d9018e043421e462987162c6a313c1c30311017602e85ca830b2c9c4058513030a22ba2efc5df056213f204dc09b1669189616881b70c43202c45745df964e2edc2dc85de8c3f0dc41ad461d900221f208cc5010232140a30dca5114b62cda30cca7703e5185e79b86159e923d6a309c38b0931182e40b8a75115d182619581a08c07156c1c881dd0aba098c1aa82728c03103459a45fd8ef606da237c46f165117de52e8a77148517d61af8b8706b517ce6c28d9a8bcf179c5e685f08bdf15542f745f18ad229f445545ef94ba17ae43d8bc910f9179e2b48a7d1151178e2d084f087ef04ec2dc83f71641079e16881b71002079a0a5c14b099111be206846f080d17863bd85b90a65177e59382b1036e202c28945dd8aaa21ec2edc125083505e659086970ef214f20afc17902be14f22ecc45b041104f627b813d089502e605c80bb0311175e23c847f114917560e381c50b6d174e34d853c8ba329e40044197963a06445b4819683d715340f5416f82de06221d4c3a9074e06221dfcb2b077e272c59445cf94fa28fa2e6c1b705a2203445743cb86e62f1c29943ad82da0f2c58e41f183e22c62183c3ad060d172e01e80bb02d600ca1a8c351165517260e381c50311171e10d851e8b8b05440a045c3877a0eec0c4418f831a2dcc0c745c1835a06c40d045bd89ae13321e8c3d1165116ee58e80470362064a2dbc295052e06222dac8110a5d16be59187a909f116b659185fb083903b658c80ed16a6039a2d3c08d01d109d613a8ebc8acf3a8475e454f9d423ada2a5ce791d1d15267278e628927393c7344489892612222a3cdad1b8515166d68dc88a87125c6cb45419b02365a29fcd811b39121e2438d6e84a7094c6a644a59a6a3532248c2531a8d11ce69a8d4684eb09d42a78ea284eb099c2a58e9084cf08c42528e7a846308c42488e64846311cc118826704ea385a239c4731ca108c629f82310a92376a29fc4f50a8e371227ac4ab0a8a36ba255c4970a86366224bc4970a82360a24bc4870a7e35c2243c26d092e3572136c25304da3522129c26504a634da23dc715037212aa1cec9b9039e1a7c341867683bf1eec0ef898714ce2b1c57f439595e22b3a032c39500c9072e27a81ca83df07bc2b3421383de330c109848719b509960f7826508f633121a0c39d068115861ce85608ab7156c2b045a39e9e3d822cdcf4d1ec116667a78f5e8b2f3d347af45959e563cf22c9cf2b1e75164677682788b1f3b1476d458d9d863b6a2c5cec51db116267618ed88b0f3a5c75745859cde3a122c1ce711d0916067378e868aff39c4743457d84e2396a10ecdcf043915ee6e8821c8af336946dc45779b4636e22bacda51b7515c66bb8d8c8adb35e46c7400b801635a22b5c00b1acd159e661826483df159c0f78c988acf325465742479f66091a139cfb1048d09ae7d98fb684c73ec47db41f983f23542117c1f91a9d002e0fc800b1aa507fe1178d3883f3159c131827304d607fc0fc8d028acf08bc69e4565845e34ea123cfb5048d07767d381dc86833e5c1a045619f2a0d0225fcf93097d15767c884be873b3dbc1ce455b9eda0e7222ecf6b08b90e467b4845c84fb3d9413e42799dfe09e213bcefd04ed0dee77d837b07223c221bdc37b1e2d153e746854b9cee1296730849188e63932138ce1f04e109be70e826e84d3386413444899c2a099a239c2750912124470984731c4912462488e3289131224720421d9bc6087212acde104a908de6ee82368927376411842758a9209d42498dd7094a37a2249c4931bed15266e085479b5615166ca85439afe15066b6853f9ab2125e6a2826d84a634ca132ccd90425094e243849704da099467d8cd704a5125e6918d24890f330423dcc95195507d661481f484ff309c0fa424784fe091c23d8fc0848f091c7e4427f84fe121c23d8fbe890f091c7e3439d873a3e042438f78873b0e747c5445d88ba3dfc2438f7688bb0e747c4427d84fa3df42438f7484fb0e747c3427984f20e44786427986f6) (ReplayFast.packedGroup 6 0x19423c1cb210f92066c34e83728f032c9c405894507611dce31a8b1e8ee339cc4608e748edf36cc6bd85408edb211c2b788a48ebf2ca42938bdd0a590fe679f83f91e811b7e7a88f5314561d7a298c5311752140a289c3e70293052458f406b80d6102216bcb270562144c2dc82d680db01b41f7415982b21b7a38fc0950e3d1dae10d84f88bcf1e943e284f8887b10f42f347698d4214123b3cb29090a0b8231ccdd50436374a0fcc63903f21d846a541f983f2358a3b0cd551aae2ddc6a1475f9ea21b447a9475b94ea2ca20f5c5e903d51d66288875585d6187a3a6c25904751d2e39f825d11490b8659484eb05c11d2641e89b314ee2954525459f836606bc59a44f18b3e13c23a3cb370efa2b0c29c4515964e13ec5ec85148e8b3afc7a48ed50e621ba23a1cd31094a2c746af8d61036a350c23947418716191c1c4473f90322c9a35dcb290d4629dc2934593902e2c9a289cb27056206dc40785128af33d5c22e45758af215d46d38da91b3e364c5bd8d908ab302f428e427984f21562134c2790b2508de11b8268845f08bc6b1463983f235922acc6bb0ab109c635d8f3884df09bc31c82711cb91cf61378e588e5f09bc72b42779dd609da279cb2715de13cc590421b8e5e2c7c3e0821b16311cbe58e87bd163d1c0e210872e8cdf02bc38142e985160ba4337472b8e562c7a115c22b16511b1e3d586c68e7713ac5954649905e192239cc3a70cdd114659484eb08a103ee26f8acc818b031407d467780b219da368c4310da11cde33f8504894b13d425245a78b4e2c6239acb1b012a041a399c23b03110ec61d88b268e633ba413b472f83361a74396440d88c210341f7472d8d06141227fcac709fd18ce4078633036d1cae33d87790a691ca607d819a8e4f0ecc1da81888c9b1684326436587160d9207dc0af01560b7a05ec0bd01f62c62391cb1b020e2d3408443818702164a33bc0b302d619da390c26d0b2a0f040da8d428e3f2c6c0838b4f07251af6768837b8d7a3b941bd41858e160612197cec7065e3b2208eccd519a6047458d462b9d7e18ac13b471b868a0e6459447179ce622ec73a47139ce62e2c73a471196461c3e3e484f88e1b17ec2fc83c28c4326643104709939228fa165c81705951c1e591841d177613e2382c533178614ea0a7cb290826053c2f7422b94ea08aa075c0eb16311c0e14985e282531804094812f07c11c065908d91096e1bfe6cd8db08d5b2c742ab86ac84cb2c6465482648c2f3ba42ae827707221aec30b46fd9eb60e4237bc0370b8108461088309166901d61ff8075080d0ce619c8b208d17239c475819a8c9b23ac2df84f08473044c08a8239053d128e6db84a31b22366a109c2130c9a06da1d0cf511ea6109c1d041bf9b4e1ad46d441bb837606fc59a414982921a2c58e46f1816202cc0c446d1882a10bc59481a114521b42374c6bb1e6d1b864f484f682ab05542f746df965211dc1ff46dd965211dc20346d98bf617e40cd46d7849a0c72081c10116b6040a36ac09909f50c761918b5306391b4e0ec8b3680ab015408241f18f5616ac291408f811e07c22d6c5ad16451b4600181b68d9f205429745ff8bfe193c075467394ee20f433946cd94ba292a2d7c5af16451b2e3d585ff0c9e1b1a2d6c7c90b59193e2f6864f163116be3e485ae8d8f2c643d487af163a010c07346c5963a05240c946c38f521ebc0c84037843e00dc0804661894239f20e0cb1b020e041404a805507c100fe072803f01cd06e66aa8d57037207040d0463b8226045459a460380fa06821b4cb2b09ae0da2132c0f304ca1a0465e428d851a187a2c8c0b5163203ec2764491930a263c59b4487964617b426e42018402350c58c8661195212441e0868d090d09fe13f863a8acb09fc30143818702164213ec27f04f90dee1c0837a89eb08042b244898c721222134c63904d107d610081f509ea3722137c63904dd15f631c857c845f080411741ff840207fa129c1f50402094a0fcc20103f108c6100863903ea08c22a1c20103ea150a255c20103ea12aa133c1f5040218e41338e8e8d8307d410084908d7f07d410084f51b85165610081f5090d09b610081f504d9099610081f504c903ce10081f501e5125e10081f5092e36722b8c00b0ae115b6005856c84eb080431c81f504e9156e13f855a868309fc1a0456184fe158222ec27f08b90e4613f83908ab315642ca45938ab2164a13bc38104ed09e61c08eef04f11af62ac8f268d77156479446b98bca17a40cd46b7894635ec6c246b58f261e3c0db40eb81d62d2407446499026192203bc07703411ace53b8b288d630a0414281888d5f16e41e245f194fa10f42f8432186e20c82356c7b90a011aae0fa820104da0ebc1e046a9933225c2353ce671c96394a352c27f1e96198c2d1856107221a660ee855d06aa1a6234fc82f106a066a349c833148915ae27789990711002e100856b0d3e350c34d869300151a7e117800a8d3706d469745599e3a0efc78f420199ee33e42ac8201163d15660a48b1c84ff29f47bd41f583ea198458c855904fd0e067798ef10702264458c46999f72091a349c1ff03f11a4601b803501d11a3e23a84528d1b0ebc698415b9156056c168468199aa045c66941838306149233ec37106c90b7e0cd83c30d420b7a2f0c5e1164119b657784ca84bf))) (q (q (ReplayFast.packedGroup 6 0x2c9c4cc88170c1615ac45c870d0db22c6c36681cf163a19dc58f82b30c660b44158833107ee0e6a0c8c2170321192e093864a8c93271c32446cf9656082458c8443163602d43ac46958442087a328c677056518ce33d86950a09186e45c82b08b8b07142e2443388660b4a293c06307cd0b7e591852708820b7c3e48b2110090b7e5938b2915160b7c220880485bf194416f870d083915ae4bb883d12e115463d283588a4f08245958b1908861d641048b19016a2c6a25ac147053d10de2a482ee871b1fe436742df96422ca419c85b916522bac31986ba854b040c58d4209887e10dc2208209163a1ff4595838d163e16ac59185e9164e0b7c15282f9052619fc23484f709be12d2152c2df08ee110422187fd017a2c8c1048b1d071a10fc21b85270f9215ac2a8870b0ad20a922b5cb1f0b560d6459385fd0f0215aa293c4411642201216fc4410ffa2cac5918b270bca17a458f85ab04122c741c6843f1652149c17c88d505260b7c33f8b21101213da293c437087e1ff41048b1d071a2c7c2d58359164617942f48b2907862c9c5458807018a2bac16f877d0eee205429383c509f6250c4d183e50c36292a404c4df0fdd201e2208b21100b2cac17587ae88d32c7c56484688fcb369c3f28da8900702ac22246cd90661b32400c1490a051fa627785de87d70fbc1f584df0fd11ff63cb8b1e8d5f2c9c4a486ae8aa32c74385855108351fee51485288e3b350c38e40f18b562b24078422b84562ca23c4c69d0f111c4e40b87128fef16fc278471d8d7e1c72381c56f0e051fb62f687ec8b6b1ff42da45798b2e1ba42bc47f58702165a3f9ca551066292a38ec3c10d1a1b02289c8d30a2515e67a48f331eb63d142bc85a48e2b1c5438e81b68fe3369c6d8422b95d608aa201c5eb0aa6100a3eaca21144e2cda222cb29088a066a104c20916451d7640b8aeb07861aea3abcb2b099e138426545278eba1d5c29347b78aba0d52390c4cf09a62cd2370c811067901862b98060894735ac3ea42658f6e099213fc4a304e209fa360cd6b0f6e1c82352c4a30d4908063db8d6b04011aae6b587b70d551596251827e8a97128c2b242ef85de152a0fac7b71ad607d22c3c2ef0b0d0e1e177838684a71edc12945438f6e35ac2a144ab8f6e35ac25546bf8f6e1b0231cc7b71ad61afa2cac7b71ad61652136c7b704d903ce3db80f2878335ac1e044979ad61edc24b45719ad615c2005cd6b001635dc6c7427585de35ac3db863904e9077625181dc86ab128c1aa469985de3a4a347cd6b1ae917c66b58d728a570bbc74a4513908a1a62104c20916421f24383444587861a84293420984122cac17c84410f5d10d6168864086b307842894209964e17c4595843f086e2a2c1048b2b05d6110459587ae84132c8410488330d322c7c3d585ab06b22c84595843f086e1104222868286b32ca421a88170a26113c45782eb09de110c220852b06b11a0e26b82eb0969082658f85ab041114ae05e851c886b2c7c56486e1086912d61f783f3099511163e48b1f0b561eac56484f70d061ae43d1420996422c7c3d5843f086e110c222844104121a3c59487c915d612d42f086330d76272435c87a2886b2ca457589b3102e14aa169c43505a60c523f7cb2b09962de426147ed96360e2c1ac42b5856a04123f5c35b06c72d841b145fd8ef217f23f3c14502811c4e57586ba8be310fc21b8443088a11042f886751652271c32445138a72132426f85128083010406045f18e26210c5938811163e1eac2218441151611d458d87e716421f242f886510b220ac41d8856a8fd3052427b47e79656110427582eb07351c4e59489c70c911a664bd85ed0d5118a62f687a281370fac04d80a187ce02841f542679656133c265809f07dd08c66b582ef0f6e08c42a5856d04cd169625185610d3115162a282368adb1c4c72f44a3964e128c5948fa115da3e8a251cfa109e63e8a177ce8905de3a2a193cd6b1aea15b2162cda109450ab658f88b311720b442d28327058a2e9c1564389817a18a41c447e58efe083c590432789ee0c9c29c45c5828a171235bcb211b26367c35b47e39656135c17584c286d32cac28882eb06d11eee055856f0f751e7e595879f098100a601481a08fc30dd43e047df8dd23d223eec841108e066a0b8ca5d148905be0b8816e8fb7151c24447d7849e135c1f747d58f6e0ebc58e81b9023a1c82106cda7041a36a23e9c49916311f3e1078d7b1b52361437f47cb963202341be80ea8f8f0d845c4835e86bb0e2c05a835c8f830e2c05a83608f7b1edc58d8cbf0d0209b2297c19b0d1614ba3ddc3e50c811e763ce87b7992202f464947b59b0e366c3b747b38e5e39aa3d7c4d707560da45bc84ca8c2f3b5430b47a786e202d41af47a1907620fc0cd479f972e108a3cec0f3197d1e6e0b9817505651e6658c81110f151e5e59187ab09b91e5611b8db11b8d1e460a283e6809f0c6c0278322846f18e411b44898c72122212ac63904a915ee31c857a843b18e410e42318c7208c2133c63904cd1e3626b83a507dd030606080590065135626a85188f172c6402180ec8817055c2054789937e1cb232acdb5094612dc32a4787963e113c264455585a2100c2aa85ea8f0b297c4f083bf07cd0ade15b84eb0a591ad635a8b1e8ca72c9c57585bf0a2919465908653176e) (ReplayFast.packedGroup 6 0x15d465f8b1d02962c6c3408ca90d82361c162857b1066290c6bd853f111a373412a826f0b0a296409a81c3102e19bc05e8f3f1b7a371c11b873d1cd63a0429585870a2e0d54277860b114a0b5427d86f515ce157427c43558a52205c41984a10cb60d5228bcdbd1f1e2c6c3408cbf038614a479688171066128476e8d430cb60d5427786170c16145c31e861a85a722a4277860b05aa13ec57382d30aa20c52454cb1b0c9115763d2831486ab2cac5c884c71cbe3e3c7968edd09623d8c758858907020dc41b088a90b2e156c0ee88cf06aa15741c88f5b1e921ba43988ed51d7e3aac34c84d71cfa208c73381451ca61ac472548a99ea60e644f789490789185e72f8817106612842588f6309de182c32985171d6222e46c989490b1222841cc83810912165c72a855b1cce077473e88cf0d320d547558ebf0c2d1fee5938b23165212f4545814b0cde02f4595817f164612f40a58b1b15162c9c594866f16560afc5c887c106e10af6214842b053d026e58d838b151620dc15e8647148604140a28a5f0226045404d47218786131a353c3c3115119be41e870d0bf617e438488a8897b12f458f46198ade1f2430c464985d61e9a25eca8b164e2c8c594872102962c6c05a84bc895f1fec18a4103963602d476e8f63020a040c01b8111012e3ac441481890b120e042cb855b03ba233c1aa855d07223d6c7a486e90e623b5475f8eab0d3212bc73e82810d4d12f641987091486192405481bd0f7615bc25e4649949e2964419864903361684337841d013208143e287d111ca090418a885f10b21fee56189128e430b3415f8b27165620cc0a585b30e4220cc2d98b2b17222c6c3e083708e43126417546958192020a2d9c9770d51154e58d863b0d2a2cd226dc7a114850ce608981150c762174390842907d10b1e59085bf0f920ce202acb1b0222015215bc09b0106210212bcb1b071602d40e381c50c8e062411d82c704ae2174082417f85d60dc42fa415d816a2c6a0a5cb2316522a2c58c814b0bca17a41e184c682972a2c58e8b271646236c5948529102e2c644c488ed11de0efc5958b1f03e2136c2a9854d09ae0f0c1f484f10b661fec58d8099163e16ac5958b29102e20cc54581631456052c5618ac70a5a0adc5738931098a0714276820502fe0c54458860b0ae60afc16482cd11d208ec0ae47fb85620b440db87ff0ff5057605f8100829705740a548ef9516131a470cad511c123b65918b190f562c7a46dcb290c92205c58c89891642236c2a681f1163d23a658d838b05ea23a415948eb8c8e1cca3eac7d51ea523a605f805b0202081427648e784ae08ea472c6410c1615cc277810080830a1402048e3838a071c35848e1966e265428b48db96522bac46d48df82d605a40c446398c7212223f0c27b06ea1f8446ecb9106b901060b58040905320a47a848db8fee111246bc845147d23466de8806919f3ee412346d396422bac3e486d284070bdc467403983f600e410148cf85661c9c2e245e396422bac3e486a30c3212742b785bf078516ce2d985e28e271c4c594481596422bac3e486a3102a1272466c7c90839232e04c8102919336c42a248c785d61f3a446c88d0f6923067588eba844f0bac11341f583ea08da0f8c1f1163121de43f8bd510ed1a8659086a10a7522fe4cc860a915b22e42b488b091531e841c6819a8f7f262452c87be914f1c9c3f748a3878214fa450cd7b0c711efe3df84fe902b16fc43746bb96522bac40a89c70d751b4e351849c87931b4c1084195963a0f241e78193832a2d240c9489f8e8617c244ece7f0d31226e1bd8277113309a479982710d49225e1fe84f8912b081427c45658dd21592269c60109a5224e1d28b2a91230454447c3a50e420b92446c86d1b61222e1ba82a88f9f0db41b0451988ca0dd4024827b07ae0a1c15444d38e420fa2231c3c1000a1f3c0dc412199aa048466943e987de2da41f4437988c6134c1bc82190a3122261da87270c8e172a443c04908ca0dd435882a890bb044c08a885d053d22163d586b90a39220e08881b100f521ee2508e7c90e71eac27648718786131a437c19b01ea1bea3a3c747163d21b625b8d928b8b05a42e2486b84460402430cd931b621dbc43081be90d3364c6988b1d1b621dbc31a84570d811c2e21783ee87bf3d2435285a31e663cb41ef870a90c721144244191835e0642420c1450311128e6538d3110820f0400284a290c3195c1e0485d828e026a330c6610d31216e01e8b1890af399c4174855816a2c6a429c1a71a8504b6096812890a3372c12a451f8f56147a425cd5f0be121265218bdf147d211e2108a469083329c58c8d31163a0f04360863d08ad20e623d8d56905f39f434c482d88e60f02201c989080520ae52a89b3148920a63678f52904f163c76a83810e621852412c3c11b0d208e26388218f0a290a40fc3c10a81207652f8a42897f12fc1aa481b9caa399a40cc5410fb5204e73e86991d49203e591880d8f921c1a3bbc6e91f1e1dda404cebb0d79201e6e382368ffb0f046c38d9a8eef3d24385cf5b0722169230ac5970dd218542a546cf885e10c40d046339366111a201c2d1080518862a9887a8a5326cc53a844687ef0ac431281b705a22f343ff8528866322f431042df96520b7c23f86490d9e21145918b2b04122c6422184411516)) (q (ReplayFast.packedGroup 6 0x35ec6c48d931b7a392c2588cbf01e6129407488330f5616ac383851d09ee14d4561817d13121f442198241166e2654287860710fe2412074cb19195204ac3de86c105d21ed435b8255100e1cbc72984550942397c6de8d3103fe07e40058d7b1b1215d4135858506aa399c41783270b162c6c58c8411163a0e944198a4314be0f5c14f8a591f1e0d147968f6301f22c6c58c80b5038a2e441a4833f027e0414075821b0ae6023c27c80e90a6903e676e83810b2e156c0ee82470f6e0e447ad8f490dd21cc476a8eb11d7d03a63e884330c81018603084d6814f190407c85ea80cb1b642d94061813e03f41d28b91163a0fa41f982fd081a03a45918b1f010e20cc5458823028a2c6420984110a0e029c58d8239034e2a2c58e8b190826029c2838b1b0472215424587c9091e123427c80650396086c1b880eb0d8e039c01783e1007a072404a806102f5069e58c885503521f240d281a7043e0e4c27c833304361a4432e417b83c60e4a074cb23163e021c419809f01fa0e940488a8b164e1eac2d587bf01d2137c25d816308060b4452f8a4f097903a65918b1f010e2c9c3df87ab013e03f45458833074a290c4118a5f149e052404dc7870979021e074809f163a2c8c07e8b1f010e2c8458c846d0a0e029c58d838b016a026c267863b059e041204dcb1b016a0e2c2758b831722141c1d280a707d20bf42098239038a071c082809b00b61cca074cb23013e2a2c4198a4301fa2c7458f80870f9213e410d8b1910aa131c26b8b1d074a297c1eb8b1917062e4428380a707d21e141f98411028a0bf41b880e90c9604a2074cb1901ce03a401e802f11d505de24984a1105d04fe58c8353067e08ec07380e9007a1912043ca8b098e2e44283880d164220cc5218a5f16360e2c2d587ab074a1c1c3cb83eb040a17b405e840f0382135c52f84eb16360e2c5c183a50f0a0bf40a281c70c8e08ec1b08189010e016c25c8037023e0b92091c5f90b6503f65458833109102465918b27013e2c740488a8b14aa20cc5214091951612241d28465163e2e442838a8b014e26243d585ab0f7e20cc5218a4f10ce21d40488b1f0f56029c13d8b1b0716203459082b50a460bec05e88c6812319042898573097a2c8427584d7081a0fa41f384c507ea05240a281c711c6113426487070312081407e80b9110e199c1ba8b1b012205ec0bb836107260e140e8851681fb10542b985ab1312148c2908b1b017a03f41b68361027e199c1c283f702f605dc300878f024608ca244c8331486219c28c86410ae6147c0538b1b16322c7c42a8375074a11941eb8507091208e43c6451f96422c641ba804908ca141c05384d716322c6c05a83a5081a0fa4238840f01ce041410b851e8547071c151451f870a2cd228ccb1906ea01241d280a70a32147c59082b48a3f2c6442a87c9007e086c27c45178466180225ecb1f0b561eac4c483eb0e0e0d6420a87c30f9a1df43bd8779166e09041fb89950cd2143a15acb1b071609ec236846500920dd423880b5056a0aa2257cae90ba112263e4889688e3043c08981111121118e10b86008123043c01580910226223a151cb2104460a8a214cd9316422184231876e87bb17943fb43a7907235521c4c3451e5a0c9c1c4858b0fe90e261a28f8f0ab6077412387b707223d6c7a486e90e623b547588ebe84df15ec137421d843a09ba1bcc57b0af909ae10e857c83bb0774135426383ba098a1aac52b0b0d0c9e2958eaa85df14ac754422f845e1a3a0fcc1f90d1d09566e6825485d335842f842ad855a2c6216ac0bd0fd90b264668b22856f147c591427590e62c8a132c8d50b69095e2f68388815302a43dd42378f5e2caa0a5c5ed0bfe2c62099c3a302da116c33a4103876a1712064c50706f102b61d382e88157010c08881b100a601ea04fcb2701922a2c25e813301ea2ca440b8305134613bc41f8641116622e42508e5f013e34c40ff81f9064e1a3c59185e904ca1d0c2f88d8b0aea32fc58e8ca902962c6c34086c11b0e0b142bd882b1e5a06f405480ab0cde3b745958f3f096236f426d84c71b96219c1df82551c963e3c137872f163e35ec2c28e6b037e14fc7408db10a56371c2c38237015a088c2e281a9020502b645988b9015202ac26d883f10562c7c0df8f8f10b2217c52c88b7094212c46a186191b2602b46aa8d570c7a1c5438c83dd0b5212ba064c4bd164604cc58e814b15162c9c594866f165602f404f883f037a02a4055817f16360e2c545882b017a029c2838b9109b6131c52f83bf04ae0afc16482cf04760d84082836b0226032415b409f897a2c8c0998a8b164e09d40a58a8b164e2ca459184bd0cde02f45958133013e05fa13acb1f01ea2ca441f864116422bac2278466815b150c7968f631b7a136c2a388670912392c72a84930a9221ec6bd82ef0d323a9c7558ec104ea162c76a8ed11135028658d885311961b4a04fcb1d16360e2c545883f105606f405680a9015602f405385071722136c2638a5f077e20542388b51057e0b2411d836106d6154c26780a107d2051404f84290312131442e803102110b4e450848882672c7c59184bd15162c9c5948721029604d40998817106619bc59587fb098e290c1df8a5f14b20b4c3fd8e5f094234c40ff81f9064e1a3c59184bd15162c9c59487210bca09943a185f11b16) (q (ReplayFast.packedGroup 6 0x1efc3d58b2711b2111442483a5148628fc52f8a4f0302026a07cca8b00ca110407c8a5f148503e65908b1f096e364469881ff03f235ec6c48d9f1b6a002c2bb8a8b16461284595806100ca11047c78f631cbe2c7407f81b503823b746de885104de161415384a51096361438088070e7a39ac7408355164e3ac4258858910923cb41c080f9057e20bc7338e531c9601240d2819f0f92120207cce5f09422c8458f84b71b2234c40ff81f91af636246cf8db5001615dc6de885104de161415384a51096361438088070e7a39ac74083551d622c9c258858910923cb41c08a431f1e3d8c2228b1b197e1a0410480f91caa399c41783271d7e3b5439886e90d4a3ccc1bd8ed11d763a9c0af8e4b10ce02a215fc3451e5a0c9c75f8ed50e621ba42cc855b03ba1edc1c88f5b1e920fe43c642a781e632fa104cd31163a1b044068ca8838301844698b2680c30184032c83300c903c6078829d054e0d8a078c29d054e0d6a04fc72f03810196545820900ca297c5214065857e027c58c806504122a2c5918b2711b203c41f28848857f2c7c5958b231642027c0328b2703e22a2c22282ce83e32c642f481f0813f2a2c104809f1066212204fcb2b059e027c595806505f22c6c5458b23163e0f2c1c582bf09310f2e5938b2116520be405a8833088a1f245908aeb0bc2174c16886410c16038c2b184ef036e0ae41af87ff131621fa19cc3cb1641027e03288d3164d019604f8b2b00ca0b3a104cb1d08b60822133c50f163d082607f848b04122c6407f8833087e2c84595847905f22c7413380c906722cac23c88d3164d0ce622184ef08ee2ca423e846b163602d419c8385164e2cd457588170442175c26a8514891711dc5948a8b13661fca240c6c309f111d658c8ca90f79111659488d511b22bac40b844487133a041aa42df8fb612dc58f409f85be027a0adcb1f0a86056a030c0611655056e25b87da8213208451f40ff8212056c5948a8716422c8c3e48b2711aa236457580ff139207ca07fcb2116521a8c07f8139893a04e429e434b8b7214ea0afce5f094210da09cc13902bd056e5908b231656056c1a5880d16320e243f08b1a87132c6c0ad8b230696392c59384b116423b746de8d431a6211d458f823b08e62a2c2638d7b03fe352c1748d850e02201c72984b71b2207e46c48d9f1b6a214439e8455001615dc1378e6d0afe0d542408b27101a2c643408ca91ec6178c65f8f410b2a03e40bb838889032a2c4198848869704244698b2682b72c840848a8b16461f2427c8b1f0f5a1e9458f8b2110662c9c0ad892d15d224a456c834a88db1f2410d84f8848f0dd43f5415b9642091c2f089271256056c24e856f0d3a0a4a221c20908861f4a1b5c36b070a0d7a20acd850e0104265908b2b164620340848b1886671f2428f42cf874a1a0a166c99b15d21f640044247867e12320c1c6b90f2d057e292818302be06da07ccd9101f22c820eec1dd048d048e41e8a42821311e40848a5f151620cc5214109964620cc58e806100ca11e4593809f066611b424083a5163e133c59080c91516122c16782cd0a4226642b58123163617ec19c810901321e0420a89990f9222b42b488110a2e1bea20ac2b10bfa10541d84521891605fa28bc69d0db110f627e8bcd07890cce23c8b27013e0e9458f84cf16421f245458333133210a42b58a43024616a43bd85b90bc217ec52c835915d22b643c187a510220d2a199c48b066601843aa434b862a22ba199c479164e027c1d28b1f099e2c843e48a8b00c20afc199834b1332145a199c479164e2a2c04f83a5057e2c6c59087c9087a2c7c267806105d6135c19986488a3f1eac3144519841608ca23cc479164512f658f87790cf614da23cc061097a2c9c40282eb163e2c843e484cf05be2c841d5847908ea20c44cc85178852135c33685e082c7058c58f450f8b561eac1ac44bd897a0b7a276c4df0fdd12f62768b23097a0baa276c2091631133e59087c9067d12f60308b1b016a11e458f8475099e13ac25e44d58ae602641c944cf964e2c843e48833067e2c841d587a709ae13bc336848c897b0eac3aa85d50b7912e62a2886d03e9123e024888a891315bc0f5413f902e2c9a032c48900ca04fc030848b08861d52246c5e10851122e05a8b1a891304fc1048b1884ef3b4413b4365816a0d92243c73d1cd5020e0e3808282c716ac3d5816280cb04fc591847900c910ce10c84d4867f2c8434b8779067d10a616886250ad219021b9cbb706e51056408878280cb20c452a8a4b137a26fc0328b26879b33541e68cd2881f17f426444038a7e22320f9c1f303350b0e0e282c283e715bc3e481f284e70594158426384c609ca048cb290d4602421fbc6c509ed0fd659187ab090d0fce59187c909d90f5e21487f0867f0dcc5db8178866719b43f442fb8e02201a0f8cb19131215340f842b59732130a078cb1f0f5603c2132c9bd04c908ee0798cbe8397045c1fe41c981e611ca0e0ce6b034f3a04177417d9d62153a0bdc2eb06da1faa09fca8b1066212207ec0b50ca20d6a07ccb1f1af612dc40c406188820182074ce4b02ed02465948aeb102e1d7a043cec11da9018626b809f01fa021c0488061163e2c8c5938a8b1066208c0a48b21074a2e4427582fd163a0fa41fc841107ea290c52f83d7149e296469881ff03f2) (ReplayFast.packedGroup 6 0x66c34f848888f7355c6aa8da71b521f943c9847a8c37135c367861b0616051c0d0461b849a1c2a24ccf490b32126230bc3d90bba0084287438d8f921072037c9c7071900a603780288c2716e44a489408a5b2ca457588170a5918261c7863a857b0af431d4415963e35ec20a452f8336204429746079632043c3e5443d887a2c9a2ffc3c700060e7a292cb270562202c46985248be3178416845eb93c6190a2f3ca7d08421fca2f1c3710a1d17761ec83ce80f70a5c33b402d8362014c0888043005a01ea183c189060e1f9a2ecc2eb0a2214da2ebcb2b09ae0e94204454b965213ac1d2814e8a8f3a94760858f0702165c2a3854a8ba329d451f417d82fa3b4a2e3c511051e16d22e2c205083909964218264856b2cac15a84228b7b0e941e7c1a107c20f3a2dac2eb06c916ce111805f0355165622d83d88a1f2c6414f850f034115f62be8880835b2c740a381ad0325164e0b6867487ff1e741ff44f38d561b0458e441389e62ca45768b26845f1a0458d422d845e35540fc81ff1a6234bc5ba8d5680972c64025822c8433104c10c405180a22c62245c48b163d11b62368b2283eb05cc0fa4497871613bc2c98304863f0c7c58d41738b2a125a060c173018110ce2ee8b1c881f103c58f418383062c8a1e9c99907a505c61d583bf074a1acc0b842f591a60bd207fc0ff16450dfe1bf843285870b0c595453d919a2c8a260c80d16450e3646a838c86ef2cac1bb84c085e71c14590408385e6020a1b9cb2106e614f222ec20508b90176148805c87bb23641ee439f873e3b1a109c213113d169e288828302f5168600e80190371161e4338e4a8acb3cb42b2407194ea1fca033c5e716450096038802500cd12762688b28831f063c58e42a7854e2c8a231c1d7078d0ffe38e83fe8677094419d431f8716127210ccb1908220a7c18f821908c510ee2db875887c70eac2ec4161963a29742ab816080ef2c7452e8076806b011401a81fc86cf0dbc1b3860087a713bc1f187c6879f09341f4439f9d920cbc304430f873e2ca2096c30d061e0fba094c3d3028e0f3c18e804f0c05049e094812d024e0f8218fc78b0b4e0f8203bc67f0d5900de58d838b00be00da028c37101121604075831f00a201da21ccf63087610e430f443594fa10d22c0c37101120c6a11ec23d0e9915f65d3887c83d720fc0f5425b84b62ca22bdca750e1a235a205c40b148515ae1df83ab074a1d6c34940e38c82038c2f54563817a17b41b0455d86e21f02041c0890105154653a82d88a9f2ca42e1825b84b61d9a2a6cec10b1e0e042cb855b03ba1edc1c885479eb63d2437487310a87230476b444388862c7a29bc4df0fdd14ae42583af113d0ffe6a18b1d1a5e0ebc416406b80d60ffa1cfc9c914ee0e7a1aec94f12aa2cda0aacb2909d6055217bc29f04720bda172cb2906ba0682125c1a104960b92292cb2713320ec2291c6d507250c464cc83108a43062412283e6840f055c11182068a2f18dc1684515963206b42e0829f0a1f02340754509811203aa27ec2050b8d10262048b2a88172f8c52041f78816230c0fb44d59b0a1adc6d0865481232ca454180908973266442288171149127658d8189017e016c01b44978f3a13d46a5884b1b0e125c4468b1e8323064458e44999eb612361c885a486cb0dc41b2448b895612e2240cd930c7111fe3ea8f5088fb2c6c04b886a8327064c58e40c1831216dc0604479849a1702235cb1b197e1a0435f411789de026458d80b5022e1c8a0afce4b02bd06e60dc83af1639117604c810084af0a3c12b4033851e00ca205c62d118a07da204c4eb05f900ce0198b2a86bb0f8417bc25b08110bd641885b285ab155c20d42cf8a220b3a0a0c2930d4d00ce019814116321ec42f6851c80db01b41f3415184360eb20a0c2eb0a222c6c05a838b0cf900ce288840b08fe0eac28882d508a6297c2ec8b1b00be0b3c1ae838b016a0bdc17a8b1f0f520eb40668033031213e43888b2102a2071437288010281102e58c87b108160baa1d6cb1b00be225410f42d58a222c6c3cd82d5059e2c62019c0b300650b563cd82d5075911561c3858884c308a413044458b8206aa1adc0b906b5110e2d0846888832c9c57586ae887f1a14207440b85aa1472201cb2902ae1b721fcc24109f90f962fc864c87a305d422e42738992140c08c82728797142431d417596523d041a283d082e705d40b941fb9642088c0fd43638d36212a17cc7c309f10b3e147861282b31cfc0ac412f825e01ea0fdcb2109d6055c0fd42bf89d6102a153c7a90a3908c66c286ff100d084e25283af1095082658d810f0e3d07c6594814d082617ba0b9c173031107066bd8d8508062c7a0c0cb1b021e1cd20bbc3750d62105a07fc7ab0bda147207cce5f0b0a16047398e750ee239ac45e872f042602866d8825480c320cc030406582ce0682030cb1f164212dc6c88d3103fe07e46bd8d891b3e36d45958dbd10a22c7407f81b5054e12944258d850e02201c39e800b0aee09bc5458b2300ca11fc2428b290e1201847c78f6316a220ac7968b271d6212c446988d505263b740f8888519522c6c65f838b0fc21a040508e4b0c7208c472981771d4e115473683271d823aec2bf8ed51da20d54398837b0b12226204dc3bf147d019607c8b1900ca1104595806115162c8c5908b1f03e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c65f84150d0214ac2298481043a214423984f30b5e34c2253c8310d51128e52e840a893312642f68b2b163632fc07985a70606128a0c2c1850d0a1b6a251c4f503f236f444f84c1090112663d584dc8903114c24041e38aea078a240c21d0902214224bc8510439078e0f1821c888f29f422344819b161ada23cc0f309e911ce6c58d870589118e1db859288af2c846c884b70c6d03be087808d01dd114e0058d8b0ae9105658d8cbf0d02094a16fc4ab05bd0ffe72f8e670cc10fce796858b070218ac2b243c18f5214721d9c53116390c9658d838b06490e7e2ea84cc873b1f24383438d8206191a1b7c27b118d0d7609a83c4827709d409d4329843e13bc29142df85be1202192cb1b00be11f2189cb1d028a05a43c88479032505ae58e84d7035a05ac3938520860f141c1b7835e83e72a0c0f9416f82de0c1a187c053072d013658d81a1053e013408242e1884a0af20bece9d0ace05f215fcb190172142213ac62d114909764188428814f16a43bd89490a3500ae45c80a6804f009c015810484b320bc44e856d0a9102de594825d0ecd02be05b80af16461b641c64249906e0a3c168860b164d08ee19483250b3d08d6141851108a508c605e841c8457038435a420d8dd21262100cd43075e192a0f1c4d510a107363d487ab10b62c720e0c61110f106fe2e4823483530ffc2a041a588c60e7a0d1c81715061db209fc35d1d8d01ce59582b509862ca41df83ab0ba1005e2bf85830ada39aa002cb1b1a622c7465f80f3113e07045918005002e06d41e084750bda1e5c58f40699af6135200bccbf01e6227c0e080051646350c03987c91a6211cc251868109b20802002ccbf01e6227c0e080051a6206a46988005197e03cc44f8b2303822c740da83c1165201a423a813f002e329c3608cd519a619ac0908b1f023a068c3e486a3034906a66a1807308e6128c58f8cbf03821a041008b230f922ca430c82750bca1d7459341a588ea2ca413a85e90bca0f0c1158b26827f2c8c5948a83093e1444383880f0dda2c7c11887e50f2e04fc6d38da90ee617a42f28793078609245238313073a141452f81490da20fb200bccbf01e6227c0e08005002e34c458e81b5078211d43248b2915062c8c2778b27102e06a43e486a315d61aec18781bf106e22bc30f85bf034a1dd20dfc0b50ea906a659384ef0462369c6d48773163e1e4c06041a5889e2c7a09cc3dd0281005e58f8cbf01e6227c59181c100be0e2c6988b1d036a0f0423a80050f5604e41c58017016a017432682b305160d8406a83ac8273329c3608cd519a60474090866b03461f242c881a516462ca435187c90f5629dc1f985e90bca0f0c09c8aeb164d06960f181e90201068e59081bf046101ce58f8d31163a227c239823108f60f02002c005164236f44038b231af62c7c6c981a500e601a46988b1d0476227c0e082311b0a369c106847b0fca190c6cd81cd078211cc6a1816b0346193453e8cbf08ea1eac0d48559194e0e5c08082bf04b20a7a0d4cd3109e621a409084a6800b01cc6988b1d03522c64653879d113e070459187c91b7a201c65f84a309e611cc66a811d0242350c0b58b1f0c9a1eac13a80010d7218143958457000a06840b381d5082906ce3ce8472835306a4654879d113e070458e86811a621b0465f41a9963e2c8c3e487ab09f1069665f80f3113e07046988073034a350c23983c1163a2c7c23d823109461a0410081a9164506ae175863c80e71e7444f8b23038234c40398d4308e60f0458f8cbf09461a041008b1d08f608c40d4c7ab0f9213e20cfc5070a1a2cd200bc00f002e1932039c89f00e636f420a8806820f1de422783b281ef0a5414b864c818320cc214407590661892039c89f038234c43108cbf05c2227c3108dbd100e35ec6c2864304462c7453e8069016a041c03981a90726033c069819f032d01ce1118dbd100e35ec6c28643054a02d427782bf0e7e125c1c2838f0446055c0e281c709d6043c08980f7019e06ac0d985c104b201cc03a80c10c6603242694497872e15cc18241078202041c0ce80d3019e065a170cca709e62c8c58f8cd5023a0484669866b037e08c43e487ab09f10afe11180b5057e15cc0d4849705c10afe1c98111021e0f8415f42a580be0e2c1524621913e070458e81b5078234c458c8ca90f79147e2f682b689b3147c58f43b38c4219920e8c2eb06a101a603483a5165101a658f8a77197e03cc44f81c116360ecc00880691a622c740e883a5077e1c4c59341d1964208c46d38da90c6a11ec0e88793078211cc6a180bf10661364277838b08522c9a118cd931af636f411843d787ae201a1d9c3b30c9a08ec44f46518f2e2c7a326c64d11a106660cc86f68c9b172420a464b9a96212a1adc6b106ea0d6a322cdbd10a1190e0f481d11b26369c37f41c1838236f4403463d8c8e1572011c0210046007426b85bc8c7329f443146379b3e36d216aca5d05a9188e72f84a110ad16ae2d586228363015c0d881aa847f08fc58e462d821a22ba314c08f0a690dde59584eb06ed151642285ce891735ec245435d86ba3b22280ca7511ad06fe10684a7037d110e53b8a3e883f135c595423f8aae1402109c23f11cd07d62798d7b0a821e7410981c1163e15140fa87e5037e00140dc4419963e1ea422142398472106420f863a8c3f) (ReplayFast.packedGroup 6 0xab42be412f85b604ba085c9bd07b500861368548803f148408583268033008400f8019163202d42f1428788861c3429e40b3802e08ac1c380b284ff29f442442798f52035c070843e84cb119430385dc8457397c24380c2834f39547338660834b1e9417c41938206159a0c5cb1d08ca010412782810326160442041318b760f82078cda90456369a061c4a1034d02460248b2a80e30d8c0d940699c9603a4249832680c716c422e80c28093012458e87a90d12295c143404980e20122030c4f300d21912024c2eb1652117c0248b7906a10126030818b16362c9c0248b1905d62ca41db8b21016a05fc26b866d05d20242024c56900c23e3c7b184a100923a747258b1903162c6c05a817f1cbe32a415f8415197e0f7c27984570c8a1ecc0d384d90aea0de428d838706e23ac475f858f16422c9c76e8d7b1b0a018c76a873104f209fc1bd8ed11d763a944178e671ca636f417d4063963206941e381110d0e1de407586c70c51018658c804903162c6c05a8649071e0dc4175836b0fd62ca422f8b19016a0dc417583a508ca159410c84d7049e1ac403183f08093117c0248b7916520742024c833164e062c58c8b1b00920bac167837107a60e6c20982e90dea1be419f842880932c640c58b271642012458d8eb10962128465482bf09b2364425b85771c96105465f83df09e601a41bc86450a3602d40bf8e5f0f660e242c48f631f1e099476e8d7b083236146cd88c91ca6399c41783271d7e3b54398827904fe0dec7688ebb1d4e057c6de87da8093062c5948b1906ea012422f8573163602d4175836b0fd60ae4140838f0c0e03c414c829b06fe220c1d284d70eae0f842cf83f100c604c41ad80610796005220ccd7b16322c6c3408cbf1b222c8465484a51a62106438144698e623e3c30a418b907a295437c8a4b137e26f437a86d9083904c63d484690316057409840fd86ea159c07e4635891616bc6984633810a1702316c477076e1112312c09905e50ba659085b90ef60ba222fc45f00e22ca207ac0f50f45117e1d287e288b31b6417a4365851e0d92222c16d08bd08d61d2879b08ee116411a403980721112310c0051ca5072e45181ca84b30964752461f810618f22e9cd4b07bd16c65908aeb0ba508366c9820c8a07122c34d882488fb017410143e3820611f40c443398dea1c1a154c77b0b620ce2143c6e70a0508ee147851107c502fe58d80bf064a0622036c36d0475011e26b8465049e0db4191837d04f601b4143853f008e0aa230ec07d07d1181644289c7098d180e53a88708bff20bc19345d194ba290a1c6c325071913c60a0829309e116ae59584d7114d108652a8421148107c60f882e489cf35ec26a40fb8efa03ea1b7c38b06dd09566c98d9b0b560952130c4e7071e09821bec24f09ae013a044c37d011215fa177ce5305dd08ee12784d70646013c11d420d904a0832195c32b03710bbe28f82ee8a67262429945ab9af6207a2a3ce9d0a8d169e5358a51148508fe58e8689047d164e53a87088b230ed43c845838d8a14d2191c24f09ae0c8a0fbc7cd03ed15fe12784d706350e4e58d8095021e0e4a1f7c72707dd0c3e00e801b16360a7c05a830e85ff297c17f45718a222012106cd9b039502ce75f858b1daa0e04398820c814b139c2708b348147028c05283e8809b2c6c059804c8adb2c7422d81ac897329d425c453b88ae35f426a45099ca61422299c7ab0b55079e26b87ee81232cac53e809114aa20cc32d82eb03ce2c7c3e48b2b05d60cfc275835083cf03040f3861d09de2e9c299419b8ed2066a004ca7315ce0022299c7a71631101672a849288032ca42008b990809091e14182468a5736f4428445f88be08d2282c38902160d52100c1b3040234c21cfcd430a550bbe0d382ef021715b473340b1894a1f6a02acb1b0716015204bcb1b012e017c14f80b102150ba629986ed0a7508fe58e8a65047d06ce1cf884b05d21d840d944bb8d6212ea097c5c1025e068225dcb1b0105092e1ea824a839735ec2828b1e814f2c7c25d81cb014d14163ca8505096e364c40f423b847617022b7c67f0991159e358828314ea070c438828304f629d441b840b10ce159c40b8b268acf15bc4554565849e135c2c042719d7e163c1c085431d7615343988f511ea609c4515837b0bfe3b421efc84b0d3603ca138c27107bd152640f869b094907ee59085c903f5150627986b684bb266412e453f8fae01b430145319b360282297c8450cf103ce079884b05d21d840e4452b88f2352c17482011a620722292c48b104a0ebc69841e38ae2078a24bc4d909e615d422b84968a47136427985750d6e125a17bc2f71651041e3bd810684a711e412942ef9d060bba193ce83064d0d5674183548a433a0419340178e7a005a28fc73d1cd9146e39780168a131cbc73642559b660952282cdb3100d08b61168d8889eb08b46c5400b845a002a0fcc1f91b1113ce0fc8d8a89b307e400544ab89e614fa252c4f30a81122e2798d86873f1e7425242bf8f3a13d2079c0f30949061606e8184837f2e241cf417382e6122a00ac015057d06760df8b2a833306740cc44998fba14ba152c2a51635122628f8b22890303842924071936601c21e0c3c11645029e2dc80a680df20ec0374473906a1222115c0d70455114e24c8ca9043b36f43ce84f503f2)) (q (ReplayFast.packedGroup 6 0x1b1c3e484f880db2c9c0178b2115d620cc06f860b089e119a035c3a5005e29d44198b27163a29742a886cd03ce037c4fd8075164100be036802f01f23ac465f847900d636f42888f63005a2ca41a283a51e8220cc26b82eb1d3a3b747968b27060629f46988a431f1e10240798a59149e001429180670e0e01843e8813f016503e6260806a80db01ac2608b2080d700b4035802f0a22143403680f79652055c27583a51066135c1b88b1b016a29f417f8617015622ec013808109de086419e80c38e7e07b2039ca7d092901b6590802f0a2201ac0168b29074a135c1b88b1b016a1f2453e84f905fe086c3cc8616805f0bac0368b2909ae00bc1d2806b026606fc2608b20805f2ca41d284d705d6030c594802d00d6008c1d284d705d60dc40ae802f099a07540f48b1b02ce0c3c14f83cf072e013c02c8072805f364425b8cbf08f205743aa802d1ec62c9c1818d3101e613cc31b802e81872c843f74073848a1722036c06b16520e9426b82eb00da2c8403981bf026501ce016806d164201ac5938b1b16520e9426b82eb099a071c0ab84eb004620cc1b880b506d6192406f838f0a2a08641f4845103da0914545873f0b92237c2e88305007a065c37a876a80db00b459483a500d6008c26b85af00da04cc2ca80b7163501b659482eb005a01b403583a509ae133401181d502ce07a442a8072816f116c1b88019053e0c4c00a85b680e70dc405b8b1a80db16bc7b1802d00d621541b882eb06be1d5465482bf1a6206cc27984571b2213642ba80c916520d141d28f410942397c26b8e9d1dba3cb458d8cbf08ea1a041b5838f0a0614ac0a982191d6201b46cd826f013e121c1f48e4b01f23afc1c48e530b1e188c1c08ea50b2e150c75d87310dd23d247ad83910682077425f827d02ea3ccc1bd8ed11d8e3b24186832d01d6044430484610c2d00be26c84f30aea2ca441984d705d63b74039802f000a0184725826f0a360be2049cb29074a135c17587ee80d72c740358511060501d658e87a91066024c3e4865b14fa178403a406b963a1ea40168b29074a15643aa8d2f03fe136452e883309ae0bac74e8b2703ce01cc7588b211b2201ac25b8e4b0aee030c17881610aae052465f80f309e60184273826f013e146c1c380f708720f9c12881c10a3903de58e8a5d0aae106c7258f8f165220cc76e82f907e603dc7638ec9078e12542d3895508661c940cc40c3963a1ea42ac8d2f01862c6a0ccca79092105f62c886b082ef20cc26b82eb08ca1594127859102ee221c45d860a818732a465f802d16520e9434082eb09ae0ad40bf875500d6392c6de8e9d03fe06cc2798b2909ce0e940f38b21096e364426c857700c209bc72f84a10b0a0e1c2458eb1068a3d047c78edd1e5a0bec24380c31d7e163c1c085971ca6188c7528d7b0a86008439887db0dd210dc7a4817d1eb60dec2d28f3307a101ae26b824f053a149c035418b84a6212a09ec8dd0f8102fe044805d16522c6c09e80be82df2ca411c848505ee05342f7415182a2039a09ec0b5027905661c3858a82a706d44128dbd05f504f61de81988233135c00c82eb0aba2ca424282bb055602ac1f08401029a054c028863c805b00b4419827e816f0c3c287408996520eec05b406d85020bac26b808900da237c0c541079a6203cc65f40df89de266432440919c960a6a035c2eb050202241ad402d805a1444595402d805a2c6a024c20302dd00b6593802d1652037c595837105d60d940f083d3102e29d4452402d9656041c024802d00f611dc1b880b5164e0bac1db84eb06ca0f4c4198377033a04642ea823d0f5602442878a7d07721d2c035411985d60edc03d80b506ee0b0c2ea828d09ba17ec2fc85e6820f2cac58e86890f5201241b88b2705d60edc1b285d9027a112c1e9883314ca0462016c16d044600b2024c0490a222caa024c04916360a3c2da8b2a80932c9c1b8810716560bac024815883c320dc41887ea82b3205c1e98a750609041e58d8b21016a0c4419b88370506056404886f514aa041c15b4159965607845938b2106e202d41888337106e2ca417583b707a6133c21a8a7d0ef616e4182837305420562083c7ab020d07863e48b20820f1834308810703c10cde3aa8b2a86230c4404885ed0f561bd43d1431196422c9c188841d0bf20cda188c7c916410b9e5908aeb0b6217c2024c339009108fe377831082cb36f417d4119847e0ecc08c816501220b9a01cc05f1642088c594803905472c840ab82a28073153c5908b2906fe055c275848502d2071401c437f9652170c05b8188866f26643c485ad066e14ba1b1c7510ea613ea139c1191332234c2648273081e1d443a9862e86b314fc191427b84f61f3a098cb2716520ce425c402f85022c74232824f06da2cac1758b1d09ae0e943f1857f06fa00bc35888df028a04c41f843519642364425b853081eb1eac0f586f501e90cfe53e864086772ca419c81eb07850666594848516360e2c12d80b702ae0c940cc88df0b650be62508e5f0f660e247a083451e5a3e3c7298623003e151c2588eb107e5079e59582eb03cd0ab608e81210b790656277833c82df0e8c58e816d02ae1724266816f0c66065206fc3390121027e7258e5f0942027a063c2790f52155406380df0b521dec20783590d920cea14dce530c4502c6058815e8533) (q (ReplayFast.packedGroup 6 0x2c6c05a802f164e2c8403580cb15d601bc01580750716017c06f8b9100e200843d587bf01ea26241ee833b01c6066c27c851d075a052422e860f01aa034c06786a10f82063c0fb88370ce100860168f2d1dba364465f847909b22c8425b857700d6392c0158d3101e613cc22b83791636031403a8dbd10a2146c340809f05f6394c28f8505164e00bc258802100d2162c1c080711e7e037c286823b1ec60e2c0648f8f016a00640748597091a3d6c7a486e90e623b547588ebe81d32c6c02f8f511ea6109c414842d0232154a038c0c500ea08ec593802f01962c8403880f507ba180a038c02d00562c6c0628075019620cc00c807081bf2c6c05a807502fd00866de8b21096e36443ed8d7b004101d60178b210196037c28888330b26038c0168f2d1dba12846c88cbf08f2136425b857700d6392c0158d3101e613cc22b83791cbe16146de88510f660e2459384b116361a0404f82fb1ca6188c00f858b07023d8c7c780e902be32a403a40e99d4e3b042a187310dd21a94799837b1da23ac475d40e3964e03d409c40df964e032c4198b211636037c30587c905cd00ae065806b005600cc41984a2805700bc0ef802b164d0316065806b163a031401988330945031658e802f03be2c9c015ca7510662c840628a5d0f5209e4015829301c60b9c45a88b705a21f0c3e685a90e8d032e0358e4b1b2232fc23c84d9164212dc2bb8b1b0d022c9c01784b11dba00b47968b291e820d1406585111ec636f413580e91a62041c279845710a2146c04f82fb1ca6147c2828f8f01f2162c1c08597091a3d6c7a486e90e623b547588ebe82330b6c05540f99636392c729851f1b7a2c8425b8d910d0232fc03487db1af6008204fc09f091503a62d78b20819701ac7258d91197e11e426c8b21096e15dc0658b1d1a6203cc279845706f203e411d8e5f094216146de88510f660e240168b27005e12c476e8f2d1d6216241c08d7b1e8200b459483451c962c7411d8e5f197e11e469880f309e6115c58d8dbd10a21ecc59084b71b221a04593802f09623b747968d85004205943ed8e5302be03a40348ea71d7e3aec76a8ed10e620dec2bc8f8e81f32c6c05a817f00d6032c76e8d7b1b2232fc23c84d9164212dc2bb8e4b1a6203cc279845706f2128472f85851ec600b45948b271b0a0d440b282f8819716bc59040b3965212140f8406b964212dc6c88cbf08f22c6c3408b27005e12c476e802d1e5a114c3f08e5f094216140358b1d1a6203cc6bd8dbd09e613546c2885105f6121c1c480210fb639540d3801f0b160e0405980cb0a222e442868eb10fc220cc2c98f63005e2c9c7c78a75005a03241ba80b509623b747968ebf1daa1cc437484d7049e03e4016846509ae093c2c8804101920dd459383a50f1a0fec11c844d0312070c00a80f5028103e679f8f490b4612347ad8f511ea6109c15e8a29085e10c41fe80f90292042207ccb27081e1e1c00186410672143a065c7e105d6205c53a8833016a091c15c859309de182c329886709b502ce58d806b163a36f465f8d3101e635ec6c282fb164212dc3408d9100421f6c72a847909e6135442887e11cbe121c0d3801f005e3b74594862d1d623d040168b29068a3cb425084531cbe161465f84791a6203cc2798d7b09aa21446c282fb090e0e2459384b10b160e042cb8f631d7e3b5439886e91e923d6c2468f8e8043008404fc4c1195101ae2d78b2080c72c845758062805720cc53a8a5d0056205c220806f15d60b4415883c501c616fc394402f805e0bac58d80b510660e2c02f855d059e05fc183850d00d60e3430f8105163a0ed4251815504722ca2035c2eb005e2c6c1c580b5059e20cc26b837100d6128c04f87ab163a2c6c20583ad14be032c06780d30636063c12684b4813f00b40178b1b05d620cc1c5803b00d60b3c251807116422c742ae8b270816297c1558a750156131c1df861b0d4614b2046c61d0dad01d659084b71b2236f43ed8d7b004101c617582cf00e2297c2054071963a008c1d284d706e20f54189829f00e101ae590802f00d6130458d80b5023100ee58d80b5021e0234391803b064101c600a81aa80d72c842d78b1c805f00bc53a8833163602d403a808301662c74081843b0e12181458d80b500ea020c016802f01662c74081843b1ec636f459381771c9606d46988cbf08f21a040358f3f0942397c74e8ca9082a01c4279847509160874162858510a20e1c04f8d7b0396394c3118ea51f1e3b74796854d1ea23d4c2188eb104e102ce53a8571092901d658d802f14ea20cc03a806d0a221c243024075963601d400c8ca9197e11e420a8071164e00b401781770d0201ac79f8a751d3a3e3c05984a11cbe2c8425b847909b236442bb84f308ae392c1bc8585070e2bac76e8f2d0a223d8c2638dbd0c6a214417d809f1ca6188c752854d1ea61b7c4f8877b069502ce593802f16362c8441980df0c161f241734075964e00bc5908aeb102e29d441982eb06e22c743d48a5d092a0f4c13a82e9044a1732035c02f00d62c6c0368a7510661444384860480db0bac1b88b2701be0ce416587ea80d700b41d28b27005e205c53a883309ae0dc458d80b500d601b4081808308760bfc30b80ab11760654013406d805a00bc58d806b016a29d41b88b2100da144401183a509ae0bfc1ea8617053e) (ReplayFast.packedGroup 6 0xe2c05a803b06e2008441e805d005a045c58e8b2b09ae0bac02880c9163602d41b88021009620f400181690816297c01882050452171427c86cb0a1e051c0b5830b05c2004a02ec05d0e1a01cc0d0829f00860542039c1ad14be290202ec02d05d6012c58d838b0076045c58e84d700a202d402f805d0042045c41e8003035a297c205405d853e197427e821e80632cac1758b1b016a0e2c26b805f163a0a9410f8113022a0a7c0a3816b061600c42158425033e130a028c24d0119012e08b802100062c9c40b8845133229d445784b90ae62c74016804b16362cac26b837105d6032405a81e706a60d2428688bb0b96041405583e3048a0fa415e8129013a0f9a025c02d1656135c58d8021009604c40018b27102e21144cc8a75115e045c58e82eb003202d402e816d08b615b403d88bb01560684028824d0dae01f41f7405d8006008442282871641012e58d8b2b022e2c740018a7500420dc405a80ff002a01ca001cb290042000c1df83a30a8900e605281ee80072c6c0018b29090a045c58e802d16560dc417580c900ba02d41c580a9017e00e401d804102221b1c1d6404196362ca401184d7016617740d0841309c211840b3863b0efe18943914003804200b408b800316522cac58d80ff163a165422d816d0046135c28880b70ce9000e0108117163a00b407f80031656079c28680f680072c84001896d0a79000e58d8117163a02d41b88021108a2c9c4cc8b2b005a05744b380030d9605345458160800700844b38b211636045c58e802d16522cac01180b506e21454175884509ae2c9c0208a8b09060584001864f0156010c0a580131176022c198808f04a2093c12285fd0a6a220446f8a5f0d89010601089670bf6045c58e802d16522cac01180b506e214541758845164e266426b80a9029a000c32780ab0086052c00988bb011e01040458251048a220443b88df14b2012c2af839514be0fdc07d858282c32ca426b8b1b002a185a045c3e9063a022c10c4041815602d41b882e3043201020a6c019016a0dc4594802309ae068430b826507c2075c0a68a5f07d2100420382510e7e104c28b888082bb14f45904155849e0d620a9cb1b044607142e486f100b20e4a0a0c69b0c9503667968ebb01aa1cc406c87df1e66166c35e80cf1d92098c4ab80cb0dbe1bf209cc0cb03b904ce758811981a63aec1c080d5023103ce079869b031504662cb87310eed045e18180750b5e2c8207ec5890a160e0423440f98a3214d207ac0df0eed036679680d90cc60e440658263068203a62cd80df068a3cfa071cf3301b1038672f84a10b09037e374859881b31ba47a540d59d823b5a069cebf0b19034626c85748017002c2ba40cf9f1e156a066cf8f0ac1032e7c787b6818b03840c240c383a22caa054c50d04c1027e1d58b2a802b116c17f401380260052049c279163d01d62b88b2a80e30e74591406d80d212aa035c0d9090101a60d9848a804300845954053965202d41b888330432030c457404188ca010412783eb0752107c176858080930b5458e402f94ba176a015cb1d165213ac1d2840302660a5c14a8411009100963d68a5909fd00264d187d1001100860108b1b044602d4012820900be0e2c10f8325005600bc1c6847d047601744448a750f820f8c06680d104260a7c2e081471066014a017c833005d014e251881d031900be0128b1d0066128c0154025805e00ac0128053106614442c9840b067201aa029cd7b00560094288883300a60efc221405380d22c6c00c802d06e22c9c010802b005e3e3c0128511172201b42508e5f195208742c28dbd197e11e441984a31a6203cc279868109160b144288e4b0f660e247968edd096206d423a81cb1ca6188c00f858b070201c452f8f630b2614340648a75044602d40398f3f0886014c2cb848d1eb63d2437487311daa3ac475f406b964e01bc35c881714ea20cc0f58641114a219403584f080a7205c53a8b1b1ea23d4c213882913de10b431d80ab00a60ca445d80a9052501ce58d802d09ae20cc593802307aa185c14f80ab0d8e13e445d86f50c8101c6419840a80db20cc2c9810314ea0dd40c984650082105c30588bb10ce123c26d82430c4d00960158b1b00da0084012857080d7045c299402599522c6c016802100d2040c01580fd005e2c9c2588f2d1ec601ac698847500e2297c6bd84a11cbe36f47258cbf08f2136420a83df09e615d4135858516361a04698848b058a21443d98389019206d47c780b51dba072c729862305d61d5432481e7010616ac00f836b1d620e3c1d28025007a3afc79f81910742209a038c021005629d44198a45077e079a035c02114ba15ac0f34069804200ac58e8a5d106615442b581e680572c6c0108223016a2ca41d284eb0056015410480b2805700b40108b29005601ac2868eb10a223d8c5c880691b7a128472f83451e8232fc23c8b1b164e00bc2588edd1e5a3e3c6bd81f900e2144403940719a6203cc26a81e310a216140388103019202d41ba84bb06c20e142328b2909d60e940ab846f0446093c2698471035e085c119820b04cd01c672587b3071216241c08597091a3d6c7a486e90e623b5475f85210c4618842eb406b80422ca41d281e680d30084015802d00d2144428680f680d3008459483a503cd00ae58e802b0a220c0a015c0930043)))) (q (q (ReplayFast.packedGroup 6 0x2cac2888d7b1ec6016441980ff04d63b742c28303101e01b41a68d31000a32fc6c98a4f14b213e40d98e5301221c6c3e880611cce1ecc19383890082058c00e8ac31d4e0f3405840419e5a3d0474e8ea5026500e64d18038804f007c06e80d7164e2c6458f8b230f5600c42508e5f00f2392c15f8b2b1b7a35ec02c826b0b0a01041cc80931ec614a407f8edd004e34c400281b31ca6024403087b3071201c4758804a80e301e40388b2b16f2030a049c07116560eac0f3404196562ca403c807116f2030a013c55714ba031200fc01f16322c7c03d8b2b0a220bac03c807116f20e6a00fcb2900e201e44198b2b16f229f400f8b1d14ba0b64061401f96322cac03c8cbf16362c7c0188b2701fe3b74419865b078e2ca453e83a50942397c6de8e4b194e0afc6bd805904d616140fc82eb012a3d8c00f8b2300e220cc58c8b1f0f5601b4020844714aa14dc2f2859d0bd60a6200fcf2d09ae203c18180151a6200141ec81b31ca602441568d8509aa09b404987b30712007c0328381004e1cc4758850a812b0bac0388511046d01de6de815a80e32c840388b1880db14440364031963e2c6404a8b230f2e1c1c2f280311632025458f809700f22c8c03680ff0f2e17a42f28051165202b458d838b0e0e08144078b210f56156459582eb0966127c254850d038e07142e4854b0c8e0c7c02d85bd06c2087c080811f03ca0d9c2f74031963a01dc0188a5d0f421b8c521409796322c7c03c8b1b1656025c0e381c501fe1d0405e8796812f2c642608b20812b2c645918b2b0a22095c58c8797163d01e603c8b2a8127364c6cd80a108f60952047c1f50cae05ca046c0691b35022e3ed847b05a500be0e583af08f634c40174089964216e43bd82f280f32c7c58c8079172214442608b2100f62ca42eb407b9066173c2c989c7030501e61b4883314fa026c3f1406d821629543d5806d0bd207ac41f88490de61392036c7ab0f2e13e40c185e5137e1cb4375884680d7230406a40659d62034a031c12100e5001e1d0800708fd017e23083e707da01e421281a080bb0e2c13d405983f2034202bc3bf1736014e1d2849c80a30f0c268404b9e7e3cb400f80d301fa0e0479f8b291d8e0cbc258863f01b101265278a6d02450116419827e808329f423986308077069c75240378506089a01ac2bf040100ce27a86b68027121c0094031963a1ee4024402f80da1e5200ecb29068a3cb47a081191d6612c42c58087003900ae0a081b280433d8c1c8401b89421482009c4a10711000e009807500562c9c5908aeb000600841f28b2b1636004c46980b5005e2c7422d823b0972266440b8a750ae6184c00d851108c60d1c0318248803701bc401801a805f00ac5938b2115d6004c010800311a600cc02b88bf09722664086809305ad00ae0178b1b002600c405a8b2b0a2200aa018c00300422c9c59083e5165600bc58e801304760bd42fd807a805f2ca458d8013005e116c018801308b6008400188450f5211dc4498b2b0a3a11144b38a5d018d00c65908b2b0206144415185b708c500be58d8013165200bc5908074805f008400188450f5200bc0018021164e004c449803316560bd428887a9046a0dd427c803707ca104c01a85fb108a266446986d91022024c09d8a3b006100de4cc88d30f020f942fd8845016a1ea426584df012600d405381b70db220441d8836304ea14e451d8901093100be01780131656144401b80c280731f34257403780422c9c001899911a6104c04985de806b19fc3d48273099228dc3a7873680631fe424c402d8c56009a00ec3810e62009a009cb1b0042004c00e80b5006e0814244802d163a0062016c7a900b9007600e8b1b004221145938003016a144c009810f03a600b404a8223072e1c8c2b9834306920cd425c80eb1652023c022889302ae13b439d8207006a2cac19f815305a20bd400084bd0db100b60018021164e2c841f282f50bf601ea013cf2d16523d041a280f4803b008458e801d0af6014200ecb2b000600845938b29163a21142d387a9163602d4009810f03a600ec04a822302ae13ac1cb857300b20cfc00e8b1d0f5226640358093036e046c092841b14b6012a00ec1fb03fa000428e820f0ade1b62009cb2b00262c9c0108003108a164c00dc06f08b1004e0098b1b1652224c00d822302ae13ac00e84850112152c12d82e5012e237c0d8401d80422c9c4cc801b00062ca44498b1b016a144c2758157002600740558a7d004e22ec1c2838f00a500760108003005a004c594801b164e224c28983e108a2120c07b401b9652224c0098b1b016a032404584850152017c11080410036007402180ab05ba00c4157803880832c6c01680131652224c59080b501161214054838b0192010202fcb2916361214054838b00be032459082a5043e02640888113022a05bc20984e1014a0bcc2cf84610efe076c032408b964e000c0108b2107ca0bd42fd807b964e266441e8b21099e1f2453e84290b721dec3c1823f06e501ce232824a80bb081427c4057909e21341f2872880ab2c6c05a805480a31ea428e404b91a6069427c87cd0ec61d941fc403b964216bc58e4013963a29f424a40038026027c009802100060efc28040318342015c09740139656045c58e804b0476008407f802d022e2c7459584d705d601440018b1b0096) (ReplayFast.packedGroup 6 0x85446380730146103406d814900fe06ec07c8b3480232cac58f8303000a34c400180951af62c8c0338013001e00340198edd1a863cb46de8e9d195200d40f184d510a200fc0618b2b01822c7c00980bb007a00440078b2300ae135c17583710b5e1f2427c821b010a039407680c50052297c180403f9b26005c01f821b09f22c6c65f87d10d0220cc0d5809f0116397c115803b00c6206c1a6806b00962964527873104d20084593813f0d7a3ac475d403f965603041818013017600f402b84d705d60dc4072803f01da031c52f8300818f016c0148147053e2c6a062c013007a02ec076837101ca2cac060805709ae0bac0a38b6900b60a7c58d40c39656030458f8013017600f4591805709ae0bac1b88b210b5e1f2427c821b01ca00fc07680c314be0c02061c05b0052051c14f8b1a80530fb40c6805b0051030659584d705d620cc0608b210fde0efc2e740c196362cac58f80b996461f2453e8013016a135c17580330f4e05fc59384ef016e0efc1d28712816f1fbc33681790bc2030202ece5f00ba392a032c26900c902c65958033163d028600180a10039021658c80b9010900964c38024815f000c06340ab843a0072053c0b1163101260248b18803f007c58f4053814e014a054c5c7006d0266064803680cb1f7c030c59700c2019406581dc812b35ec58f80031a8608b2044c37510662e44180841710ce182a03ec07d164d0216591821b007e07342e4821b164600fc0e682b3010a062203eceb109622022019c0330039016e36b807d0259000e001801c80a7007458f400380062c8a01bcb1f003b2cac02d80bd00a6004c00e8511006d016e5918b190f561472029c3f5163100ce0198b26809302d402d4033964600cc5908053058e022458d80490b8d022626885ad0785014e0198b23164216bc58e87c91652014c0248b1b0b8d014e41e80af08da08c42d68b1b0842014c590833314fa005402dc799009901260198b2316421f2453e802709f210743d68048809b0f6426b80ce809317ec2fc89991062133c590825d059a02242dc877b15b21e0c18a86e080672c9c03a803305ea0c0c4cc80bd019a0bac58e834906a60132019cb27019a3a74591800300ea32fc1cf847916361a0441e80491a8636f41a7834906ae0dc41a98053012a015402d853d083a364c0198523040a1f143e88851041220a405480c301561d242058d31008e297c52c81c91c96034409f851b1e7e3ac404c80b700f632a205bcf2d1d3a2c8c001808f016e2c8c0018dbd1af6028205bc2ef012e142c05b40a9907a2c7406282890151025603a8053019a0d4c1b8835706920d3c58d883d060609fc1a68a7d13322c7452f804d083a08140c080d11652025430587090d16217c25340b79d7609a413b80b68187135c594854b0c7216f202dcb2300ea015426b8b1b107a17b42fc85fb00a21084594854b09d6030c067805b163a041408780a881a3135c59180a70bba1b1c28e404d80ea2c8c41e834d14be09fc02984d7163617b42bd80191652175c01183d5014e013408285c90ae6091412f40cf803216f2066c07503ce014e1df8052818f0e7c65f40c596462c74339870d054d030e2eb87390b9102fe6988b23000636f46bd80a0810f056404383810e6202de2cb87df00c2019406581dc81672c8c0018d4308d62c6c3408cbf1b7a35ec00f40b181ca039c18c8317024e0fa2056c2a9164102ae41e85f681233aec796804101aa0e0404840a994ba05c42fb8a431516053c17240a78222043c2ee408f9a86023a052c05f0c7502866a1809f0115023665f839f1a8611ac046868d0ff9027e0d4822e813b11fc0ec83a0813717cc1eb400b89ea002a015c02b09e901b603684f480272c7c59180131632026c2f485e514ea21c204dcb2316321eac28e40959332068a018c4a1006101c672f881b012901662ff805900d20e0474e8597096201c204cc04108aa0bbc7638ec9065e0cac1064097880a0962048c7310043038c07480610042077201dce5f00750086065806500420d1479f865880f31ecc32f85ff00b201e41c08e9d0b2e12c404840799026012c03580788027004c58d4095894217fa034c5ff1026012c035806880973ac402540939af6135203cc3810b2e01e2034c3810e6201a2038c50b00c21cc403881dc80d31f7c06f806900ca04e2048c50b00f30184398826300e31f7c03280ca80570afc015803480db0e7c23c85d280433d7401040699eb60332032cf5b0041018e72a851e80c33d8c06740598712034a025c35501a501061c380d280630e242c4402f80d20b12016c82f1d4d007e00f802e804f0694591401f803e149200dc1e301c1004e58f801316562ca400e8b1900362c8427580ff02f60bac471879e8037130458c40139656004c288830280272cac58c82eb1b7a2c7c2608ca7057e34c40d984f30d6e21442918b1d164632fc6c98b210f562ca400e85110a0e14341b68f6300262cac58c8b1f00da2c8a009cf2d09ae093c1a283a50bae35ec013840d0ca2001447184a501fe15642b180171dba0dbc59383851d62397c0098211090e1f6c72a83ff003601940208381096200b2013c11d00c5007e07980348027397c009401d96322c7c013801d1656144403d401d963200c4591802700f236f400f80f101ba035c58f87ab0942397c7258ca7057e)) (q (ReplayFast.packedGroup 6 0x2ca45908033000a0002001c00316350016175861f038a175a001c0b1000a2cac0018b21163e0004148828b0b92002c5958003164202c40028b1f00020a2c14885c905820e2c00980b5020a001c02b8727095a1a541af40079656135c0018b21165614a40588005163e004c0008055016a0e2c160810500122c7427184e90522001c0a282b30c3d002e00583b5172e015c15984228017131426b40098022005a003c099021e0292002c01316562c7c000813d06e1000e0028003163d00165918619163e2c9c01c800f004a14f41808051149e2c9c40b8137026a019c12088e108790006595800b1b7a2c8c25080031a86007472f80331dba0bac00f8a7d106600045948f41074a001c283850d060601141808d311e5a297c26b834507aa00245908d93081235ec04a8005015e024c00d8851090e2c6c65f80b5039200341028b27002a1e5c01084d7164e0bac20481c71af607141a28f2d06e2168440f8eb100b2197c40d8e4b0fb6093c3eb86b1110e0c2430080810ac500862de83930ae63ac432080590b0e197a00ac033003a135c1ea8b27197e35ec011812b068a3cb476e8dbd1952028440d8eb100b1003626b8053003a02d41b88b2309f21c1c363804c8013002c00f8b2300022ca41d280450602297c387880f0436012458d4007803e00040068b2880032c8c00f800b00020094001883300660bac00e8edd1b7a12846a18e5f0a523cb404c8b271d62002458d8cbf016a11e41cf80070006350c5938cbf00da007458d86810016007c00084b11d6214a426b8f2d106629f40198edd1b7a128472f8303060200542c9807b1a62293c654802f015621442c280271642364c041808f090e00c41c0802900e2206c2858731004201f4016815f049e05f40444007801a192400b836b01723cfc277838f0ad605c46c985410a46182c69888510b0a161c45a81c9000e01e46bd809a805336f46bd80a0804f2c9c03780031646002440b80250c320b2401381f315d60a4c120835c803f007c591807516421f240198511003a20cc58d8649164e13bc173860a803f2c9c5918b29076e29f403a8b210f92144400e82eb06e20f4c26b80b680172c741e08b1d003a02f4595803300221d5441b8b1b14fa297400f8b2b003a00cc58e801106e22c9c1758b23017a0d7c277875508920da4005839a803f29141df801783ce02e459040118a220c0a007c00106062c72006c2eb09ae0e943f78b2101722c6a005ca7d16f2126c59087c9016d00060228b2b1b7a0bac591801306e23a7479680c1163e000c0198d431dba015c0008b211b2212dc29e85af09821f24083870f10aa34c465484f50a76086c0ff8851092e2c6c340883300321e64414800b16562c8c060800116421c3c10d84c11636015c0248a5f0601002e5948f3f09a229dc4e389c908161a8c52f886f197e023400f80ad0f2a392c1d380170a120bbc03b8e9d012e1014035804b0e620192000cb1b16560bac0608b1f0006015c00080471c9600cc76e8d430a1a135c04c8f2d1b7a004c1b88e9d0d0220cc05a80830356073c0e2814505fa10242718b291e7e134453b89c70bee042469880af0306093465f805503fe13cc0058ca9003202cc135802f002100060068b2b01822c8c58f800300ae00cc76e8d430a1a135c04c8f2d1b7a0bac00983711d3a397c41984a1069a0c0c2e78a59149e34c40ff8b1b197e003c1cf81c90f56130403d803f1b26148c2a08b291e82172426e80050b0a2144011834500ce1c1c00082451af61ae430684870fa2013c206814300d206e429a84f71036207c0c383c90fb5003e0608b1f00060c0c6988d43195200ac53e8b2b002a128472f800f00ae00cc76e8f2d1b7a0bac00983711d3a1a0405a804900321e6479f8829197e02ac017858510a2007c72587b300d202cc32f401f89ae0552008c05f105206e46bd8851002e0bbc31d82df01d6025c1868ec7010d003e59580c1163e015c286800f16562c8c58f800304361c3c6c98013012a35ec00680331dba350c26b8dbd05d60dc474e81c7038a172403384f9048a2c6c65f87d106361a0441981ab073e036c00d84d519520d34181885108d6007c52c8a4f017e08ac01d8b27027e3ac475d86bd0121003e591800304361c3c6c98013012a35ec10b80331dba135c04c8f2d1b7a0bac2048b291e7e2c9c7588b1b197e1c5c2688a77138e27243408833016a11e41cf8a43030617dc29184d500ce13e452c8ca91a6221443e8808f0142027400b806300b2101402e881a801b2cac0608b23163e015c26b82eb002200a410d870f007e2c846548013005202545958dbd1af62c7c0018035006600340078b2305d6135c060805700222c6c0d5801b1a8611ac26a885110660d345278a590d0232fc10b8edd0a1a02647968e9d0812007c5948f3f164e3ac4115800900820e04033809d027e1d1403040299636004400980bb007a2cac0608b1f00ae135c1758371106603bc1a6830314be00fc07280ed00b612d4014403f898201ec59084091651004600980bb001e06f40068b2b01822c8c58f805700663b7428684d701323cb46de82eb06e23a746bd80950606001400880af0f5613043cb870703c613545908b1b0bca18341028851106606ac02880171cbe2ca47a084a1069a121c1a28a5f00d2014c32f8e4b049e0a141be83230afe) (q (ReplayFast.packedGroup 2 0xdc00080b5163500060048b1f1646000c59483a50002001c002800f05d600dc1b885f50a1a141c181804506022c7452f84d70bba010c0058b2100a9002e591870f0982086c0534009963602a40008b1e800f2cac0198b1e800b00141c18b1c800b2c7c58d80050f9200643d584f8800b2cac58d80130006) (ReplayFast.packedGroup 0 0x1656))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40408000000a000000484004000000000000020086000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40408000000a000000484004000000000000020086000000410000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408000000a000000484004000000000000020086000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 85, 86, 91, 101, 158, 170, 175, 178, 205, 207, 235, 242, 250] 0x40408000000a000000484004000000000000020086000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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

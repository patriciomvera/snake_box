import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2744688b) (leaf 0x152874))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x105603262)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd1d9c244)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x139e6c280)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xb1d5c2b6)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xc214427811) (leaf 0x11de34270)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe95cb252)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x15369f28e)) (leaf 0x1f23d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023e440879)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x110e1a432)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x145683286)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xc2d7e23c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12d653278)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12e82c)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x164ec2298)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 51 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xde1ac1782b)) (.fork (leaf 0x12223c46889) (leaf 0x185703604))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x133836)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd8daa248)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xda19431845) (leaf 0x13f677282)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x125643484)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xf15db256)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x15d6b3294)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba354668c5)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1458da)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc9d8c240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1346614c0)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xffdf825e)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x16ced229c)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 53 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1422741081d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x154878))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xd55a3246)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13be704de)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb5d64234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe214426811) (leaf 0x121e3c272)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xed5d3254)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x157ea8290)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2ec4e89b)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x113e2043e)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12781e)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x148689288)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xc658523e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b27a)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x168eca29a)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2744a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10de14426)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xdc5b124a)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x14267d284)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x11d88a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12964b276)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xf55e3258)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x160eba296)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1378be)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe6dc6250)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x1468dc)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xcdd94242)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13766727e)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x19226444809) (leaf 0x172ede2a0)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 50 4 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2444788b) (leaf 0x153876))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x106e06262)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x123816)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13ae6e4da)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11a804)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11fe38270)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1488e0)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c4f88f)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x111e1c436)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xe05b924c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x146685286)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc4581300)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12f65727a)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xfb5ef3dc)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x165ec4298)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 36 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x20230440841)) (.fork (leaf 0x16228448889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10ce12422)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12589a)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14167b284)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xbcd722e2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13b846)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12c8a8)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x15e6b5568)) (leaf 0x1ee39c6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c668cb)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x117e2826c)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1288a0)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x14ce92522)) (leaf 0x1ea3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xcbd9031e)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13f8ce)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1308b0)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x16fed829e)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xea1941a825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15587a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x124818)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13de74282)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb7d68236)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a844)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12b826)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x15a6ad292)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc5a8b3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x114e22442)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14968b288)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xc7d8830e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13365f4bc)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xfedf625e)) (leaf 0x1a23346584d)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14e86c)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xba16c2a853)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b7))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10fe18268)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xdd5b324a)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x143856)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xc0d7a2f2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x13c8c8)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1626bd296)) (leaf 0x2023f470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de3ac738e3)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11be3026e)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe7dc8250)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x150e9a28c)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x122814)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13866927e)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x103e00260)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x176ee62a2)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19a2744680d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x105e04406)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xd259d338)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a66d4d8)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb2d5e2ba)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe214427811) (leaf 0x11ee36270)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1546a128e)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023fc4087f)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11161b434)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x145e84286)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc357f2fc)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13d84a)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xfadee25c)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x1656c3298)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x720dc1a833)) (.fork (leaf 0x1a224447889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10c611266)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd9dac248)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1428d4)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbbd702de)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x126645274)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xf25dd256)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x15deb4566)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de39c678c7)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11762726c)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe45c1380)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14c69128a)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xcad8e240)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x134e624c2)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1005f93f0)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14f8ee)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x7a0d416825)) (.fork (leaf 0x19e27c4788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd5da4346)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1418d2)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x122e3e272)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee5d53a8)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1498e2)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de39c578a7)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x114621440)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xc758723e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x132e5e27c)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12f8ae)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x1696cb29a)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x134838)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xdcdb224a)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xbfd782ee)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12a64d276)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x161ebc296)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c728e3)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe75c7250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x14fe9828c)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xced96242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x137e6827e)) (leaf 0x1ea3b4728a5))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x173ee02a0)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e27c4888f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd45a1246)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13b66f4dc)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb4d62234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe214426849) (leaf 0x1398c2)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x12a8a4)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x156ea6290)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3544e895)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11361f26a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe0dba24c)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x144858)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x11f80e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13065927a)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xfbdf03de)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14d86a)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xea1942a845)) (.fork (leaf 0x16625c49883) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10d613424)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdbdb024a)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x141e7c284)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xbdd742e6)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x128649276)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf45e1258)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x15eeb656a)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3ac678cb)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x118e2a26c)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe65c5250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14d693524)) (leaf 0x1ea3cc698b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x121892)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x136e6627e)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x19224444809) (leaf 0x150870)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 49 7 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee19c1b827)) (.fork (leaf 0x19e27c4780f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xd7da8248)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13e675282)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb8d6a236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xba15422815) (leaf 0x124e42274)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf05d9256)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x15b6af292)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x149e8c288)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x120810)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x133e604be)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xff5f725e)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x16bed029c)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 53 5 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xd219c32863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2bb))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110619430)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12681c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x144e82286)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x11e80c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12c651278)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf8dea25a)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x14c868)) (leaf 0x2023c470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xb0d5a2b2)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xe214427849) (leaf 0x138840)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x129822)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1478de)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xd0d9a244)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x140850)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x131832)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x1776e72a2)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xea1541a815)) (.fork (leaf 0x19a2744888d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x105e04262)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd1d9c336)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x13a66d280)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb255d2b8)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11e635270)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xe9dcc252)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x153ea028e)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x63e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11161b268)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x145683504)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc357f23c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12de54278)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12e8ac)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x164ec2582)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 51 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x14224447889) (leaf 0x15687c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1338b6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd95ab248)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x142854)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba56d236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xf1ddc256)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x15deb4294)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x116e2626c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14be9028a)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xca58d240)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x134e6227c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xffdf83ee)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14f86e)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14227c1081f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd5da4246)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x141852)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb6565234)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x12263d272)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xeddd4254)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x149862)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec4f89b)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11462126a)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12789e)) (leaf 0x17e2f45d8b3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x148689510)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc6d8623e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13e84c)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12f82e)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x168eca592)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1aa2744a893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10e615428)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xdc5b1360)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xbf57723a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x129e4c276)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf5de4258)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1616bb296)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11a62d26e)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe6dc638a)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x14f69728c)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xce595242)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1376674cc)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1736df2a0)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 50 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19e2444788b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x107607262)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x123896)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13b66f280)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc214426849) (leaf 0x139842)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x12a824)) (leaf 0x19a31461845)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1566a5290)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de33c5788f)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13583a)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xe05b9370)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x146685508)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xc4d82302)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12fe5827a)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x165ec4586)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xba15426845)) (.fork (leaf 0x1a22c448889) (leaf 0x15787e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10d613266)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14167b4f4)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xbd5732e4)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13b8c6)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xf3de0258)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x15eeb6294)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3ac668cb)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11862926c)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x14d69328a)) (leaf 0x1ea3cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x121812)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13666527e)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x101dfc260)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1706d929e)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 49 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e27c4780f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10a60d418)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x124898)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13de744e6)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb8569236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a8c4)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12b8a6)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15aeae292)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8b3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11562326a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14968b514)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xc8589310)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x133e6027c)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xfedf63ea)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x20220438861) (leaf 0x14e8ec)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x20238440861)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b9))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x110619268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xdd5b3364)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x144681286)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xc157b2f4)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12be50278)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf85e925a)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1626bd578)) (leaf 0x2023e470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3cc738e3)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x11c63126e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x14785e)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x122894)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1386694d0)) (leaf 0x1ea39452865))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x103e003fe)) (leaf 0x1de37c688cf)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee65ca)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 50 7 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2444788b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xca12422843) (leaf 0x106605262)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xd2d9e33a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xb355f2bc)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11f637270)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xeadce252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x148860)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3344e88d)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x111e1c268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xdfdb836e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x145e84506)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc3d802fe)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13d8ca)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xfb5ef25c)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x1656c3584)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc1c837)) (.fork (leaf 0x14224446889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ce12266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x12581a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x140e7a284)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x126e46274)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12c828)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x15e6b5294)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c6b8c7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11762744c)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x128820)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x14ce9228a)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xcb58f240)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13f84e)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x130830)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x16f6d729e)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 44 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd65a5348)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13d673282)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x11b806)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12363f272)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x159eac292)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee39c5b8a7)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x148e8a512)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc758730c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13365f27c)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1696cb594)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 52 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2744c895) (leaf 0x2b5))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1348b8)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xdcdb2362)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xc05792f0)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13c848)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf75e725a)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x161ebc576)) (leaf 0x2023fc60881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc728e3)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11b62f26e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x15069928c)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xcf597242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x137e684ce)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x13623445883) (leaf 0x151872)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 50 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e27c4888f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd4da2246)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13be70280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb5563234)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12163b272)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xecdd2254)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1576a7290)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be35c4f897)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x113e2026a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe0dba372)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1448d8)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x11f88e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x130e5a27a)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xfc5f13e0)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1686c929a)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xde19c27847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10de14266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xdbdb035e)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x141e7c4f6)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x11d80a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x128e4a276)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xf4de2258)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14b866)) (leaf 0x2023e47a8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a8d3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13783e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe65c5388)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14685c)) (leaf 0x1e638c698b3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xcd593242)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x136e664ca)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1508f0)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x620bc1682b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd85a9248)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13ee76282)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb956b236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x125643274)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf0dda256)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14a8e4)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5b8b3)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13683c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x149e8c516)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x120890)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13466127c)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xff5f73ec)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x16c6d129c)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 53 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023c440871)) (.fork (leaf 0x1aa2744a815) (leaf 0x2bd))) (.fork (.fork (leaf 0xb613425843) (leaf 0x110e1a268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdedb624c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x144e82502)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11e88c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12ce52278)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xf95eb25a)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14c8e8)) (leaf 0x20238460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xb155b2b4)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1298a2)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x152e9e28e)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd159b244)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1408d0)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1318b2)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1776e75cc)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37b60af87cc9bd71b943738d469bd3188430d8d4a9bcf1e7c3ea4de58d5e1adc3f04de38d06378a692cd250cba378e3438d4a9bc3134c37384c09bbf1f3427e885509f1377606f80e11a91376e31986371a8d37663e781bd103a06e26ebc0850f461f3a6eac6130fa134963e986591a4a19726e9c295052635126cbc2411b2d374613882771a91373e6198c429b23364454b4dcd9b222a526e5cd91152537266c88a909b8f36445474d7b9af626ca6e2cd7b1361370e6bd89ae9b8335ec4d64dbf9af626aa6b8cd71134936f66b889a29b7735c44d04db99ae2267a6dbcd71133935d66ba89889b6b35d44c34db39aea26126d8cd75130536be6ba89809b5b36344bc4dab9aee248a6d4cd771241369e6bb891e9b4b35dc48e4da39b0624026becd7d11e136866be88ee9aff35fc4714d739afe23826c3c8d31b0e35cc4624d9f9b0e23026cec79f1b37168c3824d998f3e1dc26cbc2ef05bd365606a87c89b272aa42d28aaa9b232a2c6a98a8c9b1f056c3e64cf98f92034463180d69adf1d5c3aa87cd00961f426b4c6e90dd6351a6b5c8f911f635e621f807f0fa535d64be8d5112fd35c64cc899b1adb13643e6812109b61f3a6bdc9a71ab226a26c5c96912ce204449e4cf792a2031c4a94d8d9b1a258c4a889531b0236346c28d7712c633dc4898923126a36346bb8d8312c633dc4b28949129624f449889211b1624426c0c927101e24a267bc95312a22424403890a9b1b363467b8d77124a361448b8d81120e35f447b8d7b1ada35c46ba8d791ad635a46208c3f110d35a66b488949ad735ac4514d799af222b26bacd75117535c66b888ca9adb35b446d4d7b9af623a267bcd771b0a360c6be8d7f127224ec49389291246244c48a89091216240c47888e319ee35cc6b788c3118a22fc4598cf9116133de46988cd119e032467b4d8d9aee36146c1894d129e24f46c48935124624546c5c90111f2200447d4d89927a249c40589289b0f361c4578d4d1161361e6b788b299ef12543e44d779232355c48d4d859b0636044824d839b0636146bb8d731ade235446b88cf1186231445f88b319ee22c26c2cd7f11c9360e6be88f29b0336046bf8d7b11cd36066be88f49aff23746aa88de9afb23ac6a788ec9af735b46bb88d89adb35c46b688c89ae335d46b888b89aeb35e46ba88aa9af335e46bd8c3f187a22126bdcd69112535e66b588a09aef35b46b988c69adb35c46b688b69ae335d46b888a89aeb35d46bb8c3d1876220a6bbcd69112135d66b5889e9ae735b46b788b49adb35c46b688a69ae335c46b98c3b187222026b9cd69111d35c66b5889c9adf35b44528d6f1ae230dc61a887c9ae335a44454d6f9ad622626b6cd6d1ade30e461b887e9adf35a44464d6d913635ae3e288969ad31f044444d67801221140054d658012210c0054d63801221040054d61801220fc0054d5f801220ec0054d5d801220a40054d5b800a1fc40034d59800a1fbc0034d57800a1fb40034d55800a1fac0034d5380021fa40014d5180021f9c0014d4f80021f940014d4d80021f8c0014d4b8f8e1f0c3ee4d498f8a1f043ed4d478f861f1c3ec4d458f821f143eb4d4380161efc0044d4180161ef40044d3f80161eec0044d3d80161ee40044d3b80161edc0044d398f62002a69bc7af001534d63d6800a9a671eac0054d318ece002a697c6c7001534b62d980069a5716c40034d298b5e001a693c5ad000d34962d580069a4716a40034d218b4e001a68fc5830005347627380069a3713940034d1989c6001a68bc4e1000d345626f80069a2713740034d11897e000a687c453000d343622880069a17113c0034d09885a000a683c42b000d341621480069a07109c0034d01884a001a67fc423000d33f6210800699f70fe40014cf987ee000a67bc3f5000533d600383f3000933ce00383f1000933c600383ef000933be00383ed000933b600383eb000933ae00383e9000933a600183e70001339e00183e50001339600183e30001338e00183e10001338600183df0001337e00183dd0001337600483db0015336e1ea800899b30f4c0044cd78796002266ac3c90011334e1e3800899a30f140044ccf87860022666c3ad0011332e185800899930c240044cc7846a0012662c2330009330e1188004998308bc0024cbf845a001265ec22b000932ee11480049973089c0024cb7844a001265ac223000932ce1008000996307fc0004caf83fa0002656c1fb000132ae0fb8008995304d40024ca782660012652c1310009328e0978004994304b40024c9f8256001264ec1290009326e0938004993304940024c978246001264ac0fd0001324e07d8000992303e40004c8f81ee0002646c09b0009322e04c80049913025c0024c87812a0012642c0930009320e04880049903023c0024c7f811a001263ec08b000931ee044800498f301b40004c7780d6000263ac069000131ce032800498e3018c0024c6f80c20012636c05f000931ae02e800498d3016c0024c6780b20012632c0570009318e02a800498c3014c0024c5f804e000262ec0250001316e0028023000d31660028021000d315e002801f000d3156002801d000d314e002801b000d31460028019000d313e00080170005313600080150005312e00080130005312600080110005311e000800f00053116000800d0005) (q (ReplayFast.packedGroup 6 0x4540b48e209eb30c5c6a24e1398e6319c7094f5781ae1f227aac7571ea71ccc435872c9e2f3c5c4684d7d9afa256a71cce39180d3d4671c8c049e9f35f44ae4d6b9ad623f277ecefd12193d363a487329e97066440c819c9e93164c3304f4797c61d645f24f4595fa09e457f4f43946a151451b4f41969a1a245a74f3f9ba60bcc1724f3d8a0205ec6a58d5b1a913cee5388d8514dd3ce65218a45146a28dc515882714453cde57e862315fd3cd629d87ce9e670b7440482e69e6315e42aa4f2f874a1d943e84f2d842a1f4a795cea3083a1f22794c1630f993c9e6c285730aea1f343e483a70096363a792c11d02361f3c2b987cc9e471e243c187e09e431e3c3c987d3042a0c9276cc7d104720bfc76c4f1f842a0ee41924f1d8d0a1a043f04f1b84220d3c1944dad8eee33de31a87d29b130bac17c82e69beb1f3c2248df49aef0e8c09e83829b0b36140fa857d0f9936162c087c89b07112424e4d8d8f9a1d5c6f84da985661a243e94dab84d21f426bacd4d07f535c61a68e1a9af716ec39f85f69b0f2bf41448afe9e2b3c546c38d7b1ae236d44cb8d751b5636a46c68d831b0a35dc4bc896712f6249c6c48cf7125225a423888fa99ef240448a8cf71252249c4b489671212242c06284910f9133de4918911124224dc4a48cf712bd36a66d489311b5a362c4a24dab9b5a362c6d5894912c236344bd4d87936a26fa78ac9c313a135fe4da89bc9b6b36d46bf8d7d12c23c546d5894a9aff25dc6be895b12a2254c4ba89691026259a6becf15128e25146c48f199b4e24b278acda71b5224ca6d3cda71e2a3c646be8d7f1e2e361a78ccd6b11fd3c5677e890e9e2f3c5c78a87c9119a10744674f178fa23c5c78a87c9119e106c4664f178f9a233c02888cc9e2b233475188ce9e2729f46ae8a7e9e232adc6ad8ab89e1f2b147878ac5049e2b1a787c7d10b7e2b1a786cf0d0f922dec1818b7c9e1b2dec3618b7c9e172f643a18bda9c7338e43ea4da3984635946124f099856359c6164dab9b5224dc6d58efd1b0a244a6d4cda91e1235ac6d14f099dfa2442783c1b30f9d3c161878df89e07045c0b481629e031f340b6803f1bd93bfe51a81d9146d3bf64848dff12153bee4b38969097212d46a54ef98c0217e43874e0d8f9e135c2b98e0c9def171c35284010bdd3bd63e6815b1932057a779cd571a913bc618a820d065d3bbe3ea878d0a121de2776c73310da1cba775c71d0e1d3ba65de8359177d3b9e31f8433085d3b966f88d469a0f1f3427c8d131a0e352a771c7d31dc221c432f4ee18cae1f4a689c7cd1d4e344c27c4edf8faa1dc443887789dbb06f43e74edb98f631fc0cb4ed98fa237446a480411c113b5e3ea879f0dba1dc276ac6d50dae351a769c04704c5342e3e4849f1a163b462558d4a9d9f05f40bf8d449d9b1e2c366877a9d9707843e54ec99006066a763c7cb027a1f2c084816902a93b160e0810903393b0e1d881c503313b060bf806e9d7f17342e98d469d7b028c3e44ea39d4601343e64ebb87120c541924eb9869e0d446a44eb78c4e18bc6a54eb58fa6164c350863b0f163aca685c7c9093e342c24e4eb38cb21f4a70bc67d1c2e19ca758c1c103753abe0e18d489d5b2ef438c8bbe9d57065c3ff819a9d53042c70d4ea789ee1f32752c35102160caa751c04f083e1f42750ca35039628da74fc4bb097a1f8274ec433090d3a6e3e687d11ca20e8c71e826302b632dc74ccc991a913a5e01587ca9d2b17046a34e9388b61a7271ccc01180638e43c887d29d2315d428c855a9d1f1a5c3488d4a9d1b170c374872e9d1715e42ac4e898b163a1e1dc82a29d0b206c0b04e838a9e1f82740ce230ee139fe37086df1a8d39f613387d09cf727b45014e79946a071c51b4e6b89aa39aa73bc67d109e19da73ac0d90f9139ce33087d29ce3168c3b18e109cdf0ebc0cd4e6d86be1f7a735c7a11bd639a638488650e19399e70f85f09ccb134c3824e618c4a39826b0cbed1ac22fba70bcd0d1c2d398e5de8bbf0e3a1c7c6a54e61895e1b22721c5a30f3e390a72fc0db0f9139766a5858f0cc1396e3e4880501a93966170883905b937fe6ff844b0f91395e5908b349cab2e1c6af8b889ca71d7439b4e4d981a3932728c7d10746099a727c6430c960b726b1cd63182d39366b18c149c7f38fc3e94e4b8e361f82724c6070bfe17c2723c79b0afe1ed271ac79f1c6939163e883a304d1390e71186729c83142c2604e2d8f4e38b271fc2a7105a0aa271ec7cd074637b271dcbbd06a62efa71ccc010776300a71bc6171096185271ac5a30ce538ce2f788690bd938c634987e09ac730446b18c129c5f148c2908d469c5b135c29d4e238c92388a715c51f0a3a351a714c6dd0f3e1c12713c6dd0e69389636e8d9c9c47191c6a34e2182ca1f3270fc61d0c3e1f8270ec6ad0d4a0b8270dc329105a0caa70cc67b10e619d270bcd2d1a95385651a81c9146d384e08f839d02cd38463e8860f10d21832692cd250fa5383e6f58d9c9c1b1f3c28c87a10a75382e2dd87309c131f44703882f04cd381e13587d09c0b14643ea4e039ac60f32700c2ff04cd37fe043844d0f9d37f618c8d9d0fa937ee11e82371a8937e6192832d19460d3c6a44df78f9a047c1ce8d8e9beb1f3c3d1853a9be71f54288878f0ee537c63e684d309ed37be33d88670cf1) (ReplayFast.packedGroup 6 0xbc0a28fa2a097094c12a8d44a0931b6436d8d46a08f387c2a38de8a08b11bc2aa504397422ec26b5cb9716e635aa820cb5116c540fe5948b429c732ca459e4da396062c62787cf0f15d93c2e56b8aec9e232b5c5794f139e263c427fcca3b149d400651d8a549b933fdc5134dc79422289a6e1ca11145936be6d78a029feb3fd44ef4fff938e277a802cff513b140264e389d8a00f401c8048b52a00f400c8038b3ea007400c8028b2aa0073cec8018b1a9e77364c79d8b049b273c3c6c98aee9e1f3c3c7ff8dc31b8e2a82787cf0f15b13ffe7ff8dc92002299a7ffcffd1ffe29427fecffb1ffa28f27fdcff71ff628a27fbcff71ff2284a7fbcdaf1fee28126d7cdb71b5e27ba6dbcff51b6e276a7facdbf1fea27226fdcc47188a35340238dfb005139863538d5f1cc13cf627f81791e79369e2bc84690aa939063688d5109a6131c7204e6b99ca33847354db59b6a369a77ecdb512ae3bf4785896e9b7f36d46df8da312b135866b08e38a01f3584807500ba016403a81ecbbb179540ee5dc8bcaa0732eec5e4503797722f2281acb9d175940ce5ce8baaa0632dac6b9502f96962d7a816cb4916bd40ae5a58b5ca0532d245ae502796422cda812caf9161d408e57d8b0ea0432bec588501f9b622b8a6c8ca5b1b21407652e8d90a03728cc52350199466292280bca0b14393c5678a89faa02b3c544fc4da792ae36fa6dacdb51b4e24ba6dac92b1285373e60d8dce9b6730646e74dbd9836307a6e2cc19183d404e80989e29aff404c4f04f15a0263c544f24dc19b82272a809d0131afe37146de8db31b6a2652809cdc1139d40466e089cc9b9f30746e74d63981e358a71ccbff1c71403e5fe8e389ea32fec7a8500d97f23d426b0cbd71ac1402e5ea8d609e2f2f4c78b4f0d97a23c5a6cfcbcf1b3d35ce5bc8d729b432ddc6d04e5596ea39547868b809cab39545c650099676401e5939005962e400e5808f3b95d6364e7878ad49b632a9c6d84db9954a36e26ddcaa31b753c4654f8dc29e1f371c7878f11153a364c5564f119e222aea787cf0f159136465368d909b9b29ac6e64dcb94d2372a789ca651b91371e8008dc71e26298c79d8a729e273c4c5405001949a3ffe51c8ffd944a3fee5078ff994023fde4f58daf93ae36de7fa89c49b7f25b477e4ff59e163fd46df8db7131e25ac6d74ff5936a26da785c9551b4724ac49f4da5917e3692784c8bd1b49373e6e78f091b4630a2784cf091861373e6e78f0b1b46309a785cf09185d35866b08beb1e162f826b0cd6117e93c5e78b8be91e162f7a78bcd6117e5367e6cf8be71e162f726cfcd6117e135ce6b98f0d170935ce72a8b909b4336847868b829b4339545c74d6b9ad63c345bf4d6b9caa2e2a6d8cdb11ad6364c55a4d6b9e222b0a6d8cf0f15a136e66dc8db11b262aca6d8cf11158136e67878ace9b7736ec6dc8d93156136e67888abe9b773c3c5664dc39b8636ec6c98aae9b773c4455e4dc39e1e2b2a6c8cd911b863cec53d4dc39e262a226e6cdcd1b863cec53c4dc39e262a1a6e5cdcb1b863cec53b4dc39e262a126e4cdc91b863cec53a4dc39e262a0a6e0cdc11b8636cc4c98dba9b8326d44dd4efd9dfa37046dc8db113213bf64da89b89b4b369477e8d6b1b4235cc6cf8f169fe71b6c26385111f1d3fc636187c9060e1afc3e84dad877a0ee46d64ec19a9e02147604fef9aa2050c08c80fe9dd716647754d659aca1eca7f6cd4f00e601ba796c78d0f261e3c796832c9fd73544189810501fd3fa66a7809f010a01ba790c78d1e413b9e6a78ee69d9307040848ec91d893aa61a88ea89d9b3b343ea4eb18f9e04547584d679ace1ed274ec45d1d3939c673887d09bfb0c3c6fe4e479ace391a6f0cd511bc13f9e1cf8d6705fa0f441ec4fe58f9231bc63280da9fc71224426848e9fc332f466283289fbf35641a8811702d2042c09b4fdd8f96054440a81529cb7396c73a4e379c6e1f427edcd5701393f6627c87cc9faf150c3e74fd58a7e1f3a7e9c5410f9d3f4629e87ce9f9f13ec3e64fcd85461f4a7e5cd530b093f266ad85b49f8f18343e84fc59aca0f5a7e1cd5708a93f0632f87d29f7f196c3e94fbd9aa6080a7ddc65d0fa53ee66af86c89f6f185c3e84fb58c2a1f427d9c6110fa13ec66a880fe9f5f0a943e94fad854e1f4a7d5c2ab0fa53ea66af830c9f4f0aa43e94fa59a9e01ba7d1cd4d00513e860b087cc9f3f356409b4f9d82ba1f327cdc1570f953e660a887ca9f2f35540334f95829a1f2a7c9c1530f953e460aa87ca9f1f35442604f8d836e1f3a7c5c1b90f9d3e260da87ce9abb35740fc4f8783761f3a7c2c2650fa13e0e6b287b29f0309b43e84f7f84c61f427bec7750fa93dee3bc87d49ef3359c3da4f778ee21f527bac77b0fa93dce3bb87d49ee31dcc3ea4f6f81a61f227b6c0d10f913dae25087c89ed3353c2174f67894a1f226c0c4a30f9135f624f87c89e33359c1ec4f4f80721f2a6d9cdb31e9e25c46c5896712d225cc258895312ae250478c892708ca24a27a7cf4f1afa254c4a88d811afa25447a78f671e32250c4958da51dfa35ac6d08d731e2e367c45e87f5117d360649e89411b023c627b3c927014a24a2747cb4d1d1e2d3a7b2c14f0f953d8e12482511a893d863ea87a10a323b7a7afc0ab015235127aec7cd028604646c74f5b8f9a))) (q (ReplayFast.packedGroup 6 0x41c636c9070a2c345842ae85191f0f1f3c7c388051f19464e3e68fa10ff23ca28c8c103231f07740ca518d80963a6a838c5c120e1462e14287dea31307940ca4c6b98d631847d051879b0a07b48968554a30b1d8c6ce51839a8e37ac2d085c11f95460678087c8a2ff32e46a4517d83da363a822c573208945ee366879f0ef945de3e58ecb22ed45e66378c691f2545de081914ca2eb01e47d64c7d9b2a31f47b651738fa23cdc58351718f923d5c72d808300823ae28b7c7d50f3e190c7b9516d8f423dda8b5c9e713d205e40bd8d489da312a47684ca1832a32840cc516981c603943ef4f2b80a23cac3e85167870e3c7a8b2c2110645458e0c7818d064945866c285731f0d367e82490709f7f1a9c35587e0a1f71f4c3c790faa1f31f4c87c8fbe9ad7118c2ab503188b2157a6e0cfcf13aa1f343e589c321be37044ee89f0a21b44348184f099e1244346b54f479e8e367a72ad10d1ca940467e790109e2742f47894dbba17a36ea7fecfcf1b4a3ff452a4db9a17a36e280fd0bd203d457e7e78dc09feb36947e78ff4a0273f3c80950039b4a42f47e790031679364e7e790bd1b4a364a787cda51f9e42f47874dc99f9e36946e44ffb9f9e36947fd4f3b9b4a3f3c85e8f3b163140166d28fcf200945766d28fcf1ffa293a6d7cfcf1b4a36ba6dbcfcf1b4a36da6dfcfcf1b4a36fa6dacfcf1b4a36d27fbcfcf1b4a3fdc5165017a02a405a805cf47201535867a38d60a01f3d1c8074f179e8e3c5a786cf471e1940d67849034a0673c248194da1a21a36826b9d10d16da35ca8adcf09173145667848b9aa2af117422f8d469f071aac7c151558b2a085c3e9515387820e6418081f107a23c628a8c45d08be35a28a7c11d1f6145367b28c6b1f21452e3e98d472276161c759514988ae42128a3ce791485451639c873d0fc1342e3e48cef081a342a8a1c0471a8945062bc8560a27f167c863513d9f7e21847dd513b8c7a18fc6a35139873a046c6c751379f3a2084710505b8f9600dc0ee905aa26b1f4420c87631f8d44ce51a81d7146d44c611f82431a8944be3ea85190f463dda896c5190f9d44ae3e982f31c7d44a64b484b112cd449e13982750fbd44962e891238d6a1a72890c595054235e4759511f80f601f4759511d80ee070c0ce511b823e3ca2867c3b9219d44662ac855d08d238ba88bcf45222b2bc4889cad315b544465838b091e8a2b4c785503d9e8e2edc871903d201e3c34885cd63201a39348854fd19fa2216479a510f8e5a3c562db85bd1a8d442639f87349aff3fc435a8e58a02b3f3c80a8d7f13a642fc8848f149aff35fc78a50bfa1be2702784cb930dc62e526d2cda5080a3c2285ed0bd217e1f4a886cb710d5a2dba885cc211b9d44266e09012a20f1f2c0168389220b043c7b2506182d24182691cd230e19440e0239101805a3e8a87fc7d50f463dca87ec4ad095e1f8287dc7d30b2a10f475950f9909a39ca87bc7c91a96103c68550f59d2e00f47d150f3873a0e0a86bc73f21ad43c62fa85f7080a1d0c7b250ef8b461c426b2c7411ac943b610690eaa16f351c26490b6a1d7087c7de50e980623e8a691cd230e09439e6538d489a1b09fc6a44d678f3a359a694c6731a5219f46868d4aa1cb112433950e3978a2f1c71d8baf1765433e03d90ce9dfb28d42a68a369b170e441d98fc49b6b36d46c58efca1c32b6c57850df93ce05c44f450aba1561f42850c7d10c42428286dcde31cee37bc2cd90daa1bb378c73b50db8882352a86cc4451a8d3f3e4c68111131542de6b490b69a371f34267870d1a363f3a86bc74321921f2a86acdc51b65434e4f3850113d143465068a14a19f043c0ca50cd8dd2431a865ca350aa228da864c10f065534567e98d151e69359e3ad8d66a18f161c7e550c5849a091c6a24fb38fa23ecc4318dd4a1872c9459650c193ce13fc4f450bf9532085c54d50bd9532165454d50a7869a429a85dc67d1a1a19ca85ccf8f1a8d42de6a384c31f1d42d65a28b58a1670bfc3e450638092418a858c2211f7934a63e885970cfa34a47db50af8fa237a46a585971f6d428685087d0a15b2e9c5da8bc4a157168c3aa8fb6a15336a46a450a786961f7a852c2e310660b7a851ca151455428685088630fa210443ae8dd4a1431f44208875d1f65427e21a8f68a13b10647384d7b9bd2352c2c88d7aa13710c47b4509987fe35d268ecd1d1a2e3f5a6becf67109e35f272ec7d31a4a378c21d8e5ca12f1f2425484411ed542561c48d76a1271f4c2c987971d6542462068fd91a0a35f2847cd6d0e0942360d381ab1b1d422e79783a31f8d3e2e7c6881b1f1542266ba8d46a10f1cec39a4f998f963e6440b8f9aa08f37a42a59046a10b10046ba50839d96156a840c13f1a893a2674487d2a0ff1f4c1dc810f1f9a06541068ecea0fb0c4c1888d44a0f735147679079820604e47d850778eba1cb283acd4b1bd216647db50738d9e1b446a350718b123f2a837c13d0f9541b66c2855aa0d71f2c0b680351fb93a163e68e851bd93d6618a8f58a0d3079c0f787dea0cf043c1c982151e3e20f4191506584123ef2831c02d014e04ec7d1506182163e4282fc20d1f7941766c28554a0b71f2c1c9810f20b33e5440f8f64a0af05a40b68d48a0ab01ec7e6505383c23a42828c7cb006a05b47c9504f8faa1e2c3698f70a09b) (q (ReplayFast.packedGroup 6 0x4a2a965c4190d7a1862964d22315e93b863e986a9087a3b82856d20b215943261c490c8a58f170c2e48d46a58b35e40ca52c38a1614346a34dbf9b7e36d48948952a58310042e386a50be939ce3e986a11ce54afe20085f4a57b176c2ee8486a5771c2c433870ca5730be417682e0a56f1f2c0198c651f294ad66a482131bf14ace2309084a563159c2ab52af8a1e155a956cdcb147e294a955cc6f18ca3dba952d2a51eed4aa60828324990f3f346438faa9fd704747f54dcba026372a789d0131e2537368098dcca03b404c80e4d91a02636426c9d0131b253c3e8098f0e9e77404c79d52a78772043c191883d06494a9642e8f74a5471dfc87e52a188b61a9434e529f9a8a041494ed07d1d72386a94dc75d0e6d4a6636e87550e694a5e7ac83870705326664c8c971f214a5605580451f454a4e3ea878f0c6a3df2948c7d50c863dda947c4590ace1582902c6d7240943465218f391e864342946c3b903294a2e73c8a3ea513174420b8fc6a50f1c1443a8706a50b2f045e18ead173e410a92ecbbd177e1c7c92e528395fa2bfc6c38d0ca5031e2c8bd51b1a3621f4a93fc077018549f60e0819a9a4b066c0cb919d1af2121a8d8d1b11a4949ee0e281bf0fbd49e604191f4a4ef1f447c087fb1b5549d62b1856f0ab949ce39d874d0e6d49c628885131a8d49be57e8eb715fd49b63e883a700963dfa935c4d51f1d49a63a185c50e5d499e91083650e6549963ea864b1eed498e1de8f7aa4c312dc2018484a02729848ce8a5ea06b40d4809925f13b9404e80989f4a4bf279c4f489d51046274a92ecbbd23322efa910d2210eaa1f4292dc45f2109496682490b8a4af030405f8f94a4ab0ef43c58faca4a7084c191525188b21f22927c17d063a453a926c07b03ba0654925c82503253e6e6308f9aa49332fc7e6524784363ef2922c5c72131490e2e286cb0eae1cfc39b51038282440a920c7cd027a363a91fc46708d2351a91ec7d100960bfc7bf523b82de05ac3ef4f6988663da291ccff10d6a0b9a63dcd491d5e01e48f6d1ed23de31ec7ed4c6398c631bc7ce523785fe431472c5231847248c2751c57508b21582718c68d1c613cae7958ea30f9148d626b87570e0948ce6b78d8ea4630bbc173522f8336200c0ce522d946a075451b522b8fa63e9c4018faaa4530edc7e250198aea155280dd01b203228d451b8a2f1446209c51052278d4218ec34e4d0f8912343c2434dbb88ce11a46b4515988ca155a6b9cd7322b140ce6b990329b97372c6dd5035a02627da8acd159206936c68ac8ba89b7336e485e8db115c948966dc8ae0a44736e456f4da196d23682910c75707561f328cec1e10f953826704919ca0eb41d43e84e9ba34a3a6a7e5cce71f95427e672909e9b3f339c6cf50ed848e0a4c87650558fa60ee482a50318af240c2830d0610f95342e6768d0aa2070284881513f8b6e44fa89cc1432271487e18890eca19b170c8664e898b0e3a22826c245209943ae12490eaa29317248a45101808a4402838c64d20e146661b19198a27b44f43e95137a26e1f326b3c6bb1acd362e17b8d8a9fff40447ff521d8f92020c7ab4fd19fa21f3a90dc5d70baa351a90cc79f1ee9485e3c78f72a42b1e8c7b9521386360c746a252118a1e3dc2907c0491efd48360c9810f0f9543ae18d90eaa4172d9c6d04df38faa1bac6f94def8c6e11146f750ffa1fe1f52904c6d30f163dd287fc6350f1e142487f52078c6a1f52902c4c71f1d480e36e87d4a293104c8a452018e2a166c38451ff8dba1d546ce51fd808e39d26bac3fd1ae947ee17f82e8a3f31f247ab87f91ce944368869032a203028409d9100a3b7478c8ed87dea3ef36dc6d78e7b21be274a8f4d1e91e821f4a795cf2b08361f328fac7c91eae1fec72f4c7b98f631fc0cc4e5596aa456e8ad8b651ca947ce4f3817713d147c607584b10f913e2e7c587cea3df321c6468198a3db320c6448198a3d7145c28a8d46a3d32d3415b8b4ea3cf25a44b380eb22521f228ebcc8323ad3b2e76591e58ab2217c2ab51db95fa476c57f4fcb9daa16347e551e395fe2bf414191e19e6e1f428efcafd106e2bfa8eec283050e1f7a8edc623050e1f42820d0411e113a562e38e94a3b32e7c5d151d79912065a8eac56d0aca156a8e9c6e10e594746351869ca39f16ec3a18734a39b1f2c7cd87f71f21472e17787d2a3931554428855ca137141c223909a9b371d546cd509f9bb6427a8e3c24f0b7e1f428e2ccc31a9132160ca8c850335470e3e78a211e8628ac51f51c1877201ec0cf50ad9e1a45648564f039e061f3270ac03302da0562750cea11c2a1f7a757c1c11d5d38b671687ce9e4f19043228d469e4b3c9479351bf9a8e38bc23685549e0b0ee41098f049e73291479c8a2114553b363cf8ecca37b3bf48658d4a9dd32ef45df8ee91cd946ee04f80a11a8946661b08d490e3a46628dcd159174d46de1d18d8ea36b01ec75a51b390563eb28d8c4391a9546be237846d1a8d46b635a8672a35714643d1877c9e5f3cbc1cd879f0e1d3cd62ba8f34a353012c72851a78e1e2154384518d8f9a46348d2c7d10f9a010c1d18e7d18e638f28d1c389064946860208e5aa33f159c21e8486a33b39f47038f2f0b4a1c128cdc50f0f1e1df28cccd551a95465e6ff8e0ca32b16847e54f8d807e44da738c6b51ce1) (ReplayFast.packedGroup 6 0x351284cc40921313fa60398fe8a7cb48847a953e385f249ea9f0c04101e2365279ac7cf08923cd29efc4031fc53ef610c8fbca647090c9914ec180ea3b029eec4d51a094f6e09d81391a8945768ae8f12a64704ec9915395a72a2ef2993c7c923e24c9a7bcc7a51ef14b3651f9000a6434c843e453cda79a4b329ecc4d31c494e769ce8eae9b972ce45a052819c5e4a02685c7c919de342a7fecffd1b954f5e3e784d50a0a3f529b5c6b926d53b96963935f1a8d37be6f78ee49f831a1c7e053d59cf6370a7fccdc91cf23fe2753c4131d4d3dd63c38f74a1ab49c49494e938b8a1ae47494f479e1a3d1c86a53d39f221fcc7c94dc19b824cfa9a1cb0926854ea622c857527514f466c2855ca79f15cc8e453cda77628fa9e5c7cd13aa437c6c953c985de0b92726c7410ad63e0a7a8c96901e2259a6b0cd611e8e358c7a88dbd1c9a373a9e3c32d102e0c9a80cd23f20314f162c7861b0be94dee4b380f326f54f0e73f8f52a7831e3c3ea53bf9ab24a0a9ded0fd25f54eee7a18a22a7634ec47894ef3977a2efc731836306c23bca9dccefb1e1d4ede0f68f6c9d43478c7898ea11ff14a2e94587cea76b0d8419653b39b622ed29d8cda31ff1340e6818486a3331c7c8cc5173a686477c8b953af95e24e7a9d6d1c31cf228fa9d5ca571b994ea628185670ab54e9e8f5857523914e9676a8732a38b31cc8e253a393e24cfa9d0c103229d3cf679e89e8a73f2c1c9a1539d851649ea9cdcf4f006e17ba9cccb2d16814dbe2dd936ea72f20947c45395a6e62efa9c9c51923914e460cb881503314e3e73d8a16a71b1f244a891291fed368e73d8dc6a6234c443ea52e5a5ca368a9c5cadd15e14e26583934316594e1e57e827f15fd44468889342a68b1e2c9a25385a5f2356c8de538393ce27a48b58d572079470e50b91c2a70315cc8e4537f9ab63bea98dc0311ec9470e51091c314564c6a9beca531b954dee07a87dea6f31f2c0b68c6d98da3f729bbc3b50fbd44263659108a6eb1694703537386c20d8c6a45371880617c29b7c6cb0eaa4422826c045014241329b6c4c3099a3e3a922c40924894dae35085c50d394da62e48e2e9e1f3c3c6c98da326cf3d14569536585ea3f128cdc6dd0f3e466a9b1c10b1bb94d867858da2a6bf161c8ca4cfd99fa352a908c7d50f1e48427bcc57b1ef14d760418d48a6b71e647ba53598f424cca799cff10d723cca9abd2c325613da628b8f68a6ab133c38f92baa6a71c747e44d039a06122a7b4c4471ed1442e78b910aa12710f484953518d52164c2f75349815e4d2286acd611ea243529a7c73f0b761cda940c63525014d364e192f6a2232ba43e88add15e244429a5c6c11ef14d260568f64a68f355c82b53458b263aca81ec4ff0a02352a803c103249d3f3e3e4857921ed3d9e6e8931da33a4c7297cca3525f228da685ced11a1610344278f669aeb102c6ba8d469fb3040c7d84d058f4e366a67fccff1a0a3f626d2c10f23ed452e354914aa65712342028f649d2f3a5c99550bd9e1e368a999d3331a8d3c263e88dd510923eda809c415210943566b18e4d21a94a165d78bb3250940368068e4ca3ef0ef43c58324a59f46742ab52f7a5ee4b3c8fb5303a6064b3c97b90131e1242f46d28fcf200e2d8a982d3052079368e9818da29ffb4b3c97b8ffca04f4c0c8134e57a606395a7fad2cf1fe9400e98192cf25ee404c8014f0fa59e4bdc7874dc9a59e4bdc6e44ffba59e4bdc7fd5005a59e40128aed2cf25ee45726d7d2cf25ee36ba6dad2cf1b6939ee97b8e7a9fef4bdc9678ff6a02f4bdc80b5015a5ee40545058a1e9ac74c146b14e4da60a39329a1d30316394d0697b8a08a67f4bdc503533da6062c7a99dcf2b1cb54ce61de8f70a66f076c0b58f909ca71cfc36985bb1ca54cd629085231d7e1cda849c6a921254cce73f84d50e094cc66f48fb2a65f168c387532d9ada366a995c03b1f454ca616f880d05cd4c9e0418f6ea64b04147d852358f4e48d26fdc031015637ea991c03125294c860f480e724393cee7af82dca1ef1f2422c86bd212e43da6c9d2f726064b3c6c98da3260e3cea885d305201e442a98fce7914414c763e58109239a32940cd531b948228346e353198f1601ec3e9531783a21f7a98ac6dd1ea94c4e2039098a00340046e553118dba3d82987c5210dd64992986c73f0da61cba985ccc719523522984cc8b18e24712739c5931ce54a36087928ca60f2b9c8ef8ae8a60b30243d48c0aa6072c4c9818b130c722c52981c7d3052e2c5279cca311e714c063e48eb918fa0bec18090a6a35346a43e852ff9b0a156a97ec7d50dba3dea97dc48b108e123a859c46508b242cc72c52f983ae07546a452f793fa4bd44ff51478f9e288c5179146a5eb146c0c087cea5e72bf43138afea5e30cb440c8328a5df03c47b752ed9d5e3d2a95fc6a9257d377e79e8ddea15b2d6485652eba3722ed2974c5cb0ba2351a840c14121014b9e76492dea5cb3c2c971cff91e254b8671c9040a5bf3abc6a4807903394b766908d2b234d4b6e10a8322a5b3043c88ec1dd223939de172883505c534b62cd91a71a5a39da96bc2ff01460b8296ac2ff01460b928e5c64b0c8618d48e582e49fdf041c7f752d38d4a1ab41734db7a59e1f244a891291b6d4b467578edc9b7f36fc967c92708ca24a2966ca171456)))) (q (q (ReplayFast.packedGroup 6 0x3cbc38487cd1ada04f482b9192a9731f3409e83a323d952de0ed819aa96b134c85c54b3821e3aeaa58c7cd0746012ca3754af8fa248846b78f7f10623e12695c8790e5d34866908d2b0e1133267d68cc91fb546ce3e991b31f5d434650a914714624342a56d19d25ea155aa55d1c70b8a3962a54c46505b9529e3e58389021e415c09e93d2a94b0e2483054a38f9235147af804718f952863a18f90a79b471c9864e33a2aa38ca7fbcdbf202227749d18a171fee4f3473d51fb85e647ea9ddcffb27754576511915ca93f1af4220867ea76f1f2404293b6a7a74f4c3e5549d816602d47b2549b80e6463aa4ccecf0335525e18082fb24754a566a2904b25293a763548e9ca92b0c3c75c90c8a8c73d64a3154938a92411a8b5d16b0f9552463e5810f03be3e52a47cdff09323db2906c567077201e48ce920ca2db1f5428c916ca91b325c64f9192a9171f2c8ce810f1ec9522628c8f76a90f4bd42879390a90b148496754838faa190c76b531f8fa216ec3aa931e9d271a943218e92a9031f2402593d11cb644b2a3fc7d50f3e4a42882d1050f95441e3e581dd220d47b60b680431d0935962b487851ac94c7e3e885a30d7a3f1a7fec5bb0e860e2494c53ad849642ca73dcdbf202227749d190091cf64eb45068ffb1ffa4c7c8004ed998a2314c62a8ed8a12f3fc417f90969f974b1c7e58d46a8fb1f543c5947ca7d316e49f452a19d2a4a82a24c62b289150f6a1e91eca6cb0e141e781e326c9463e087918ea62f4c5c13d8efea8fb41247b854658faa37aca324ee5820e3aaa686c2891a19376e6ed8ee4a2d30d541ad9168a8f351e48d453d18f92012c9e88d94a8f739f4a3cccb71efd399e2dd8e66a8ef50d43e454758b4a182c7bf544d9b0a5132a39c11f0f9d51c672b90289b0f3abc140927aa70f04f482b8166a317440c6a24eff946a28dc77f92f903a20a048c55403a73e500c9c38d8725f24b8a739c6310f2a1a14739546f83da3d728c4d19d231139763c78e5ca8db35b4943546b8b4a168c91e54699aae3ae28f6ceaf23da3522a12c7c9264e509299ac7552669519e0d181a9033551963cf8ede9fdf05f47f754639a8a3b3c7f754619ebe31f290ac7d50a324852a2fd43f1a8a01246fb545da2ae155aa2cc46b0d725162a2dcf5f05c9516674a9226a42f1f542879216a313492c8c44ecd8faa18d47665209a4121f52a2bc3c103de3f9aa2acca30325514e9e88f6ca8a307b46fb543f828a50faa27cc9d194e464aa26cd6d09d6363a669c4d51f1d333e6678cd31f3d512e2b6855c9f5303947d454498c5a1f82a23c11702cd32f690d869c996b32d465e8daaa3db01dc8f64d838aea360aa22cdeb2329510e65a8cbd04dd49e63e480df24f1510665a8cbd1f0950f60e0943c9e770bfc79d543f82863512a1ec10d1d5546ae36991aaa87716eca1cc73f0d961cda89fc6e5227d50de7b9887b1ee150d62ab88530ab950ce2b384630aad50c651f8dcca85f1b8c396542d8e1e215c38553f7a4464fdaa15c4cb098a4962a14c403095612228cfc45f233d509e6428d48a84b03c46a45423a2d21f7c0f580dca84315b47eb541f88923f4aa0ed23b1fb9506e3ea85190f424bf2770c86f1dc15066585933c9e874b8c7a18db8a82f36e46e48f4325c537566ea87d0a82b432c8998f3ca8274a0c6ab926e9c671aa42008e32a1f343e48d854118fa22ba47a293aea7e3374c9f850f98b1e43e2882c1dd2209503e8ab92b0a81b254c6c94dcf8712043c1dc832ea37b46f46aa92f8a6cb0ed49b24d639ac6373a847c5a5211d37566f48dd4a6f74dec4b4509d8fa21af484e51358fa2168c35e9134a77740049dd8ffca817105c92d4d0b99da342a6d0cb551b413bf677e8efaa3f7028c8fd4ea78f9a15e47535409a44a2bd2a03cb571b414efe9df926e9bab10446ea50af8fa237a485784111f6550167af91fa9f8310e47e04e9f92d23a7c4b35007827e401aa01cae90fa22b749f58af115a63d149cf4db3898a3e3a997c79f265d37166e28db2a5cb39ec97254018a1e159c6b553ff899e1c1a972cdc725c94ff62198eb2a7f704447c7519f8d5210048cf50318ace40c29fccdb520114fde57a93f596164d029f9cb391c714fc61779328a51f140c94753ef95a64faa88ad115273d4eb65068a151b864eb2866c59d21994fb65a38b58a7d73c449cf93431e6e2ba47854d6197823582789c50f22a24ac2813c46d27d136e65068ffb25c64c7c8ae539da4f60a3c9ce4f6988ba3da298bca35146e3bfc98b4f3d9e7a279a6bac45f19be35d29b6c6e10a164db2809c5bd08ae404a80ed01d1b7136466c88db8a03f407480f4dbd9b22407a6b1cd631b7937166b18dc4a67b4cf481350b7a67a2cca9a0d33d166140d681a93409b9b29646e6533f93e64cfa86ad0d50fa949c693890b69eeb3dd43ea53a182fa4e829a2d3450fa542ce23190b2a61f4c3c3ea5337a66e1f2a944d2890fa13f2e6718fcaa13f337c84f4f0598b231547824d9f99c6367a8e1c30f027a0e248795093a1261f4a959c5c725654bfe23292fea4cf1d0c93350ed862243b289cd1390f99433631e90cca79b4f348e1530b991a4c2a7fccff91e2542b65a290ac9dcb39fc77253e98d42448a86ec6ff21b94f969f286dd0fa938b63e78517088e15cc71651a18f9203848d053e7810a) (q (ReplayFast.packedGroup 6 0x4f41ce8d851e061f24780950710e6190ca3085bb2272192c94f92490fa62f34187851924c64ad42dd813d239215d43e4856d0aee3614953810f22aa08347af920505e20bac78c87c91912073c63f950106023d5a78ccf19283a1f2463e80451a8a02047d281851ef61e0c3c48e1f21e13c6618790c9021e1f241ce819303b654041e88301066e3c62902c10f0fa62f34187851924c64ad46ab813d239215d43e48e3f1cee0abc64682b71fe20bfc180920d0cea479429b9157240a064c99b81df2a013f263318fc8a83b0ae415d91c299031f2417f804b18f949265e6830f0a3247243e6813d28c20e746c28f030aea1f2478087d30d5a38fca7f85bb227249249318fcd256a08346ab82af1916323464082b71ebe483473b91f523ca3fc418091570cea14dc9028f8f0222432499b819303be429a924d1c91b0a3c048a88557233a159c08783b91c364c2c0c954ff8fa608549535085979a48d47da851923921f3409e94610ada15dc43986d3210a3dec3bf94fea10b1b4ca838bcd1f6a1f3409e85190c92191c8e48d85246a0e742ba87c91e024a7c2b685770c8618d43e988730c9635949a785bb0e9644e484282ef04824c8c9f883d1079e3dec1de877f24aa3f343f0924904be357ca6182b52839421628c91c90b761b4c9a7874b1aca1cfc2b6857710e64214a159371088638c4724874b1c62110c70c86b10bf61f842f8854f08fa11fc7e14e49a3ca19d471884430d6217ec3f085f10a9e11cc23b8fc2a8c31f441259460a10b117c84284011c91541e1c48bcca8571924323942b1c455186a3087d0a53f19243238bcd246a3ed432186350fa621cc32587cb253e0e24a8351399aa244e46a391571e56421294fc0790fa5541e03a8bcd0f9a0e7409e8519239236142ba87c91e02530ca838d690da6353494f5507979a1f341ce813d0a3247246c285750f923c04a61856d0aee200ca4a95071aa244e47928d4722ae3cac3e885d32109541e39f8bcd209604f4a8386ad05de3594a8282ef0d5a2f34825839d06f60aec7bd8e4b0efe351494a8045080a399ca3c5505a1e60c6c7bd92951e761dfc2029504aa0f2f34825813d26520dec7bd8e4b0f0a1dfc6a2929528b600c420287d129fe399aa82ce670fa153fe9a7874b1f7d4a7e94f830f04a6392aa80c30f214e386a7d6c3cf1f8949263e98bcd1e0a1b4ca7292491f5933f66458fac9f6b14649e752058fa22f347c792050222130c70d8de924c60d4c7db8fb5064a1c848aa85f31f9233f26bdc079032d4dc66f485bb26e235ea68cc0790325392e10292469a43211c2f94f9ba0ae35247cd8deca6b305ac3e551758fa60ec415a9174a0332f348e187caaa07044470d525b8b92496a777cf7b1dde0ef495a54fd841243aa91ac6dd246a1f3431a87d30c9221cc3258647179a53f4a818ce10a3240643e49359106a0dcc1bf92fd077a472492d845f225a3cac2ab944d233a159c68287d1247a0bfc74d8c7d058247ba9acc6472a061924a7e86430c6a1f4c439864b0a32338480c87c90dba48d43e68bcd2392496c22f8401225a15b42bb8f2b0aae41bc3e5856929ca4d6491a87cd179a092c1d182ff289a48c49698d050e0a1c248d48e9b0e421d246ab8d210be23adc3158e4aa6b31f443aa8d9b269e1c3c39b944d0e860dd41b783a1072a043c99b932921920bc41758e6caa071b7432186350fa621cc3238e2b1c464f7426a87d11f1e1c24a8186dd10e6388c26a8709179a191c32493591c563e3c68c811127ba1d4c3a4872129fa48d4325950106f60dac1bf92fd077a1bc4699832b0e3a1f4412587cd274e47243e48d850ada012c17f8fbf29fd54063e8824b0f9a4e9c8e487c91b0a41bc02582ff25a65402a81c2ef179a092c715864b2a064ca49d387c8aa0704445e6837b06d64bf43788f1eaa033484a7f4d27841a0c9a690cd211a4e17daa7fc7cd1ca23a6c6ab8eb79a963adc9b854fd979a17243949358a8b70bfca2d54fb8ab2216c2aa54f98f9607740879105103e3e52695cd2b0e6153dea2694f5903e3e72a79c46508c60b928f7c079190e3eb46568c8d23de3d7c6488192a5ab0bcc96a54618f9a36142ba8f250f920bfc0258e9b26065182a77d4ef0fa93b1697a85190a1e3b143e751c5990e47147d552d1a5a21f3aa78c7d50c8653be90a8877225d3df6287878d1ef953b68b687cea9d71ad43cf85a30c8642ea982c5a50c0a3dfa8eccbf71b623b348ec9304a9d301e49c854e7968e40bc88690372016358c8068f0d178a2ed48dc920b1b962d6aa72c3bd1ef5538e7f1848f091235e43568fcca25b36140f6912d2391538639f872ea9bf116495854cda99a064c6528c9b226d399637087571cc9537634786950fc146562c491949dfb505c77e92e2a5971d8c96553038fa20e6c10f8f7ea007400c82093031e822c92a6dc5211bc153667fb937ca9af2d5c8ad54d58fa23dfc02390651a89534e93b8e7d0082011c6a482191a8953460f69278a99f31a46308f6ea99b325c64f9136a997070c7c354c99cd21c14699874f0fc13a668ce807521024532639cc731d314e760e081c3273a0a341488d48a98f09ec93d54c586923e1aa61c7cd20ae352408b9192a9830ce419554bfa0d635228c1c6432305462e7b1918aa97b04549c354a5827a5292a5dc169022a3ca2797c79f234e) (ReplayFast.packedGroup 6 0x1f2aa3bcf2b1bed422e28787cf211651dc784850f1b0a4722784cf090dba498a784cf090da61e347bd4f098f9e2f343e6813d1bee3cac0b4816d0fa216ec3e98389061e4ad46ab87551f6637a49b6925b1a8d51de3e6908b0a1e1f4491c85bb0fa61b743aa94391b364cbc93187cd0ace4c742b38d17179a1f442dd86dd0eaa1cdc3a187cd02d205b4287855708ca11643e49477179a0dd41b7837305be3964178949706be4322a3bd2411e563ecc6f48d57021e494aa30c2f105d648ea736c2f105d6429a75ecff10d7a3af473b54a984264f1a687c5e91bd2179c687508b979a1f3409e850f0fa248e42dd85a30ace4c747948e2106ea0dcc795908b1fe252a42ab544f8c6a1f4c4398647246a1f3ca2787d10f9639b43698755269d39b617582f10f9a1f4491c8bcd07720e240878e6d02da05aca3092a71e0a5254a80829d1d5e454c906948728ed518608783b90fa216ec36e87550b46366c9978d1728c2355c0e180791bd24834a4390ab1e123ecc98e85571fe23cac2328c7ca8c30ee49b9946124a539b60878bcd07120ee43e6813d1cda043c1c483b90f9a04f41ce830f1ae23ca4864834b20d139b636e8755265e3e4499b919d263a3ca41b78395074239b4864544f8f9648d43e788730f9a1f4491c944f0c8e48d43e787cd233a4c745e6813d0fa216ec321864b210a521492d90131e561f246c7837506e64ca2a42c14b179a0e2431a87d3077220540ef919d027a191c91a87cf0c86192c7118e2f1aa25214a1a84650f9239dc7609295292e08347788cd52455513e5e687cd027a1f442dd92350f9e18d43e983b90712043c68c944f021e0e243e6813d023e0e746358fdf22fd513e3aa9439294a45346a482130dba513c9975239979a35b408f8e250e4e366a842cbcd0f9a04f43e88f291c4248841ba836f06e63cac84292391f8d4c766c281ed22321f22a30c1c102d23e7a929d37324a63522a27c36106453f7e0e08fde98d71f340b68c6b02b1492608783b924964a3268cc1c31a3145fe1878d491d72084c6e750a9969e47a48544d97997236aa9acc3d105fa0b9a6c0c66f0ce23602996d32d0f92191c9ac87cd08b23cc48a48e2ea6b3191c31a864b10e64cb43e493591b2e1b4c91a917f1a9a1f4c10a8bcd070e090417787cf24924bd428783b924563f346438d7900ea3d64a3190651972513ca30931ca89f52fc88c52498fa608541c3906f24c650d47e68fab190e1f2ca45919d006a41846a4810f00ea331c7789462a2ff18d49ac932d246a1f3c439864b0c8e2f3436987c904821f4c17787d3042a2f341c38e2f24c650d48378fcd1f56321c3e5948b233a01d401a803128c63b1c7ac917f20c9518609e87caa97f115c92d849325f54c7698e94be9b2f1f4c10a82ef20a94d6632386350fa608545e68387265a1f2432182ef0c9611649ac83b906f60df47e68d9700ea3d646a68c5f1c5e522c2ab532d8c862f34120864b0c6a1f4c177932906f621cc9ac86d3273a190c5e682410c9618d43e982ef26520dfc1b9836b06f648d43e788730da608541dc922b1f9a321c996919d031606440c19461065e1f34924944f198e07b48e594f31a9237642ac91a5289a366a996c6430c6a1f4c17783b90c9608546438fcd24562f34120932906fe0dac1bd932d030e0cbc66390e723994e76287878d1ef54d663e98bcd22ce043c3e550e7a29a439a996c6490c8e190c5e682410c9618d43e982ef265248d4439932d179a0dcc1e783d104821f4c3e782cb01524d649ce8f670382070c3e88e7d29a63cac6a8925b1a8d4d661658bcd06fe0dcc1bd83cf07a209043e7935905962f341bf83730f9e01e4401819b192e35743698bcd1ada366c7298dd89abb35740f68e530f99357603c88030336325c76e80c91ca6363a9accec3033a4d643698bcd0f9e35740f68e530f9935767298dd91b3635b43e58edd019249029acc7d126b235743e880a9179a09046b68c8f1ebe5354a7e85a50eae4a1a6aecd5d03d2032c9c04d5d8fa21f3c76e80c50192020c73e91271aba37429acc7d1179a09043e787cd03da46a4025912726b237b2996d1cb05fe1f447b3c6d30eaa4d3a9c0d1271cf9357664f8d5c992f02a45e68241192e4e043e884651b0a032c2ac8f671cf94e063e88edd019239f46e881090f95325e3e88c8f192e3744a694dd98f9e1f340f6945101923762a26c7cf03da35b4a2680c91db949263e787cd03da2f3417f924927021f449968d8ea8c346743698643179a090432586350fa60bbc99492350f9e21cca30864710e63cac92491cb22b2496c7175461a8c22f341bf837306f60f3c1e882cb1ca62f3412087d11efe39f42d28dd122c24c0c9278f5ea2c3467436987d305de469c3ab8719250e35b48b08fb11f3e3d7c6558209224e33449155461a3960bfc72987d0a4930bfc06780cd0fa237649968edca9ff51346cd53818f9e1f340f69451019a376291ad2350f9a14649c05235979a48d42d285a31f6a1f242ba9392a10b42542d187d09f6b1f441258fb4aa0f010c6f65181a70247246c2857523014a7e8aa85f29f6b0e8c91e52358f96191c31a864b10e6190c91a86491f6a1f3494f9507210a53fc9248bcd0a32472409e94610fa616ec78187231ad210042f79155254d3c0e28c86490c8e47242ba8fb50f9a18d491a8bcd210a))) (q (q (ReplayFast.packedGroup 6 0x1bac98493d9199214448e486470c6a192c43992350f9e513ca3c8ce11aa21bac98493d91992363423293569b1b513ca3c93d9179a191c32486eb0eba4d3c18785bb0e6e1d0c67086350c9621cc91a87cf1aa24c246648d8d0af2361493885110fa6498c125838120963ecc0428f2b09d2397c7b68f8f1fe204448578e1b22f251a2931d44f0ade51bca3c93d90c6a1f4c5e6875d0dd6191c32485bb0e6e1d0c9a7830f1d5221cc3258643246a1f3c6708d5126123324288926324e636342bc8d8524e2454c85080851f7e361467c8fe505fe0bec7d98f2b09d2397c7c780ed18d20444a808f95079e336c9944fbfa56a355c7bd87831e463efc35890af05fe47d463e91f11e563ee43328618a143513ca3c93d90c6a1f4c5e6875d0dd6191c32485bb0e6e1d0c9a7830f1d5221cc32592350f9e33846a893091992144493185791b0a428408890b909d23ecc90f94a32102351474b92b4a143513ca3c93d9179a191c32486eb0eba4d3c18786350fa621cc32592350f9e33846a893091992144493185bb0e6e1d0c9388e1b064a0d4c8aa820d2102351474b8eb91aae528c85090af1a96218c7e454a385fe528a664cbcd22a616ec3ae87d31ca638bc39b94e50e86043c9538f05041a3d7c760904b2102351474b94951d5e020c68c807903b6077ca8082af19914f663ae93d8a2172f045fb910a9b1b51e4a2788730af614443758f7b0c3a187c2b78f22a6131f24a27841928f24c242bc8d8ca8f3513c32386491a8e105c92d5309979a04f4a2792350f9e18d43e9864910e6192c323930908ca51e42bc84eb09e613c43e4925b015602a47118d691c5e42e49ab8d510aae04446a2904b233a539468c8e9b0636392c82b8f9106d6406274dcbcd1cca389474d547988ca2f3409e91c929f6156497a876f0a4238bc8ce92c72292496ca058ec90f923cac27a84ed0fa23ed40f6880d0e6e092c1d185a51ca251e43a1873f0e0a384c953882d18f54c265e6813d0c8e1924a2792350f9e18d43e988732612191c324944f246a1f3c32186350fa621cc325876d0ed247246c2857909d613cc278925b1c4642e46a881112472394c2dd929b0e861f241de8bcd027a366c6fe91531c360c941068ec1266e412ca3192951cda0b7c74b8c5d079e4c02984d309289e1924439864709e2496c6b48e2f1ef54c268e492f50a1e1dbc2908e2f258e455c8a4925b281615643e48f2b09ea13b43e88fb5233a07b412583a305fe32042d28ec91ca251e43828e131a913a6e2d28fb4a4731f245e687d11f6a092c1d182ff009632042d29479270e047c732546f8af6359a6c0c24b25a9513e36e8bcd0f9a1f2c09e944f0746092c91a87cf0c6a21cc3258d810f9207b4025946f05fe52ec9208d6d247238247da8e9b1902020c7af8f6f195a32cc64193091f4e0b0484a4d819b02143c2b39434a0bb3d6484a4d81979a513c91a87cf0f9652e43e6813d0c92191c1d1824b265a18d43e9864b08b236040f7931d20ba467497a85211c5e3b249638d4d0802496c8098f2b1d0a332c3a1873f021e0ee4924935925be066c7ac8cb522c5360622c92350f961f3c323944f0c6a1f4c439864b1b024bd4717840124b6404c1dc8f2b179a52e43e683a30496365c8ce81dd223252fc2498d7929c64e4465a8eae9b2f1f345e6813d07463a140b794bb2972092c3e98c7b18b2365c74d82f105d60bf493d810f033536063e592350f9e1f345e6944f074604f4a5d8459049618d43e98873259e53946c094610c6a4cb491a87cd0f961f3c5e687d31b020bac35682f110e611643248647259e513c1d1813d297652e4325908b0c6a1f4c6c082eb05e221cca7287cb08b24b3c91a87cf0f9a2f34a2783a3027a52ec12581111a323e6c9ac8d111d0a49040b7923928ce3f9c91d927b0562380c6628fc4a117422c7ae8f2b24b6388c6a890851a9201e49244f5d979a422c39f87d329ca1f341d1813d297652e41258e8524823d746b692391f1e496496384010be217bc8aa8f0904fe39146d58d45197241a2784c7d31a9231ec03c81a91f5e3f9c7845461821e0e249248d191f364d647c8829d29660c8ca31835b198a32ec024946105fa09ba665c3a304961f4c66587d31d920ec40e28ec318f6066c03a8cb50562040c6a2922b1c8a1ab42f84ccba8c2332c1e792289997092c3e9923b28c20be47288ccb05064a7a914c38b24514a7e94f922aa10b2f341259085189a08147ac8fbca10b351403a9248a0d301d47d74f09856a48ea722c27f043236aa7e2ccbb1b554d6603a817f0329360631a87d310e653943e58459259e48d43e787cd179a513c1d1813d297652e4125864b1b0201e403a8d491b2e3cac024925b1c4635446a28205296634445e6864b0c86513c12593590f9a1f2c09e86490c8e0e8c91a87cf0c6a1f4c439908b1f8a1f4c5e68d6d023248e492c8d4524b6081410c8f2b1c8a3eaa7e2d2411e523cac0b7816b24b6388c6a88d45040a3ef47d5837b06ce0ac41568fc50fbd36063e98459259e49226cbc7cd179a04f4a5d8e85248248e465a8fab238a365a688cd5b08b22f34a2787cd0c6a1f4c439864b1e56012c024925b1c4635442628d111a8a3b4410290eb1b021c243788f7a9c8b330c722508b8f9a0e8c6a6804924b235b4920544f90e648d432186350c92192c323944f2116) (ReplayFast.packedGroup 6 0x1af46c1527798b2316c3e8823b1ba208741cd9276a1d3050412290e8a36333cc6758cf1077a0ee48d88cf70fa9336e3cf87d49fcb50d43e44fbf8d7a168c85d86731bd2111478a92caa7ff1c7c9ff518da31a1f42850c6df26bd32763e887cd03e61f341d4804b060a39f46e88ca7193a3e7295ac6d3256951a67478d552151498e109834f25e1332666487d4a6af3c9c8ca4d8d9bd651fa74bc2551d2d332682492b58f1a3dc29e3c07101023e92754cea9295145c66429494a2030954880514388be1174824505f85f60bac73b53259a8a3d649924ebb841a3aeaa3ec7d50c7651f296fc3bd1ef550964b4942512cd45de3aa932ea18f3c548634f078dba1d543965397a72e3c1a732c6dd0eaa1cb29ecd2f51eed4a763cf921910ba3ddaa73cb2d29cd4fce8ad93f316ad449623786430d4a44928bcc20d28c546ce97a850f219d3c7678e94dd236552a66a48eb9295151263aa87d09be31f3420c87631be131b665f8cc70645391e3af8e4698bb0e247544e478d8a391a88dc7cd073a446a690cd210bed3f767ee8c5d1d09433e0ee90cea5c3364c97054938f96042c0b493d2a1eb43d46a24e7b8faa388c76b50f3827a43ca6bdc3b91af54bde97b87caa19739e486587ce9b5b36b43ea4e719ce21f42984ced52611457e81a89c322bd47be8f787d2a2df45bc3ea53bba77639eaa5acce1296950962589424a1f31f4c35490f8a8bf517c3e650278c6e409a751c5191d453fde17f8ff10b463842a51d4a30f9136be6d78ff6a52b50fc94a54d99b5e536299ac6dd2669500ea0187d09bab33b46ea544599ce51129b5c63126d535d66718d749d7b1ad475e4d3b9a76524aa28d4510f9947b68f687cca9a353443e454bba9761f329e6c24b279946563679194a95f1d54a5753e98c624fa26c1cd830f913f067e087d29ef31d847bc528f8aea4a3a9afc63326bd466e31a919a9ee31f547bd88731ee131ce3bd87d4a60b471c98254a5a94a1f2aa47cd85291d39ce73987d29fdf0c5c7f754759fe251d2831c24d20c544fe31e913e9fd305fc7f4510384a2440a726c7891c993da631b8f68a15342a45a65219a4321f52740cce319d21f543cf8e809a473154628916aa553316c62b916aa5b7143c2b394349e430ef43c78f210fa620f496d50878e92421a995c48b233a4caa7ecc755269d46461de878d26324642a1dc7552875439e19590e71f213cbe9468e9918f53f8636994e09f033e046338f7e9e3f043c1c98f1ea0b341643e5540f8d9a4862a44d4890fa943963d390e4a43f356474752a38f0a4a8a9a6d34d0f95324e6498d44a2df1e7c8b788771eed53b676794eca8733744996c7d11c0e1ff47c05437a86e1f52a27c79f0cf951e6a3c87ca9cc31a2c3598e60a8f351e43e48647289e452491ac5791c5e4722a3cd479289e48d43e786350fa619244398647265a50e499680ab01522f34a3c87d108ca18d43e9824b05fe513c91a87cf10e60ef43b6876923924ac42ab919d243e172492d8f2b09de13a470487370e861cfca078f59021e42047678fe1229a3cba90fc63528f22f3432587d10fa6092ca27932d0eda191c3248769077a21cc7118d511ebe503c90f9308a8731b74a1c8bcd1aca1cfc3ab87370b9238bc7bd5439815602a423287d105fe2f341258f5f210235446a392c724b64264795875728721cdc3a18f59020a386c76793a107723f649aa92a91ada044c1098e091a46352c6ab8d4918e631b2981c50f256135961dc940e9e5f3b2463d53098eae4c22a07c20d29654cb6a278757179a190ca3c87d105fe092c727837f06e60dac1bd86350fa6192c73b86ad265a48d4a2786470c921f3c439940f0b924b1c392872b1c5e35447bd91c91b0a15e42b7857b1e5e35943bf8ec126124c0c32388730c92192c3e88e2f04963dec98486350fa61f3c7608d51008e487c6a25303a60639f46a28fa3080a512437c85ec9e5f0ef49638d51179a1cac3e882ff04963b04864810f064a08341098d4529463a5c02393731d724c14797540f979a51e43e882ff0496393c1bf837306d60dec32586350fa6191ca2792350f9e21cca0792f50a1e1dbc71787371a9a496c8a48ec10e7e3cac7bf8e5b0772043c2d2917923ae435c94e93d8a81f2f3432194790fa20bfc1258e4f06fe0dcc1b5837b0c9639dc3568635265a48d43e992d5289e191c32487cf10e6503c7328d5102fa040c6a391571fb2496c2ab92cf22ee044c36e94391e564b7ca7294430649399632586350fa648d43e794790fa22f3417f824b1c9e0dec76083730dba1cdc73285a51efe417c8a14e658c9618d43e992350f9e3b045e694790fa2513c12591c90af2361417f8e4f06fe0dac1bd88730e461cfca7290c9021e0c941068d452946353474b8e231d723992930cd451e564c0a984c4d3296a1bc438653d9a6e6469aa07d1c90af215ec2b78d850c8e192431a87d310e6192c789940f25621cdc9398f7b19c21cfc791927127b219bc73284d30e22540ca5a53d9877a1d0439f8ce10ace4f6421b8e3109664c2424253d9a7b21f4c75492610c4a1a2c7dc8473097a17d48b893c6a4c3352c6aa840324c212dc31492b50bea35e47dc9155056e3eba9ecce65296a166c29792611a95540e1a99502a78f45549e353098bd23ee2a3cd47919c2513c32386350c9621cc91a87cf1aa2)) (q (ReplayFast.packedGroup 6 0x40226c7cd8f0f9934a635a8d28aa0b1f2417f87c90fa21f34640918c9e4b4f54956937d1c3339e47ab4e4985e64152802c7c912a244a48025371a74642fc6da542b9c464a72878cda3217e371a6c3d22107461cca926c3b92499531ea6382851d5d531ea638d869da71f447b18ed31a8950769549412a15f1f4435a90ae9eaf28846d14c7f8ec6168c30c4e6f8fbe49ec7374c898f9e288c73c8a2b28613c662878cc8a297452c3e94db59b6a4e8c99f925f27f13f9e66889dd267e270c9fc4ee19dc21f4a849c9c31ffd3b862c987971dc2424a80bd0171fcd3c0e80a8dc32036451c7814d1b9a361f328f8d1f10f993fce2888ff29feb33447fa5341961a4d0285bcb0d216d4cf6586933ca0432c2c85b5225a44a4082902d22515ed488e9119020a88b488c57b4dcd948237329beca4126f9457e8af8a189b93457c50d5035a06a28626e1d0351435405681a9014a5ef4bdc6e14dc7a5ee371a7ffd2f7142d36fe6df8ffea02336fc8084db59b6a3ffa6d7cdaf1b913d9e3718f669c5738ac3ea4e4b9c961f526c6cd8d0fa9431e67490c6a77736bc9dd54b599d252d2813c5b9204d461637391849adf1d5c6b7523f8b8a48fa934c38924d146de8db87cc9c7b38f43e6540fa81e1f5263dcc5718f53e6e7cd87d4a73b4e743ea53198f164c628a7c17d229d3f663658fd89bab33ac6ea4d7599c235d28b0d1610fa93b060548ec099c7338ca2252a5a54a1f52a61d4c30f9936ce3688db2a0f305f483c4e9781563a5a9ecc6e327b142862e190a0a81716f4a054f278d723c9c34e51238b72448a84dc64921353f9e80d8fe6a27316ec83b4f03a75636427f3cfe71b2133466da901099571f3c5118e792231493e711912ea2c31b748b653819bba030aa7ed15f141a405450c901aa89f168ca2754d5877a31ca955d21b0e6d533ea6792ab1f29323e6338d489e8704e408c8e20a2131d548844ffb9ff63d0a6aed2dd1a953b0614a8ec0992f48841ce8e0e9bfb1f2417f93b69ecf0c3c7b38dfca9a738bc76b4f679a2e4cba8c2c4d323094f5e3e793d70a4e49aa7dbc7d11c3e1f843a78fb6a4673ae49b991769adf35bc91087cd1f3a207c91954f78f9a36146b694f6a39b15cc9c94faf842631b47d7544d871242041c151a59aae4e52694cd011a51457637790eea3e304449358f8f0f9e35b40f691f09e873d0c8ae53b78f92012c9db4dd9a45a51a291fd1c70b764b543e84df190a637c491f4eab99523aaa635ccd521cd4c96840932499ab330419254f58f9a0e9c08f917d03da012ca7a51738faa18d43d18c72a88b33a471194449a0334047e350af8fa216e48575411a82245cc9cf4ef19ada046c08c8d050f9d319e6338c711cb552163e6923b027a464a785c64b0fa94d0e9cf9343260e3c2a8bec7cd00960e9c8be50b3a166159c2ab50918fa618d487d4d1b8f92346c8488d4aa8431f5432494ee9efb1e7c7be4e878fa601d47434d3b8f9e34eca108e1ea53f0ac4156923a9f5b0edc0ef82f11f5938f60258e3ca98704f462d8c5718a60e74a6152299bd61f52715c7a31c563dda761c5211e6139163a4873b0e6d45162b29145208d3c268e3869b05c949662a681c70f9d42163ea8635242d363ea7a8d8ea6cf2ba43e89021204a4d9c9114cb7a4421d5c3aa8d6f1d0a3dfc3e68e7d196e415a7aec27d298d3eee070803301853a0e20c8e82a83f1e8ca0f4ee38fa63b8c7dd91551b493bb63698eec99971f4417f8ccaa4ff037c93f4fc58fa23ed412582ff009632dc7284fe7a1a24eaaa33c7a91eed46562e19194a93f1a1ca4f51b7827a46da920cd6d09a64902688c3bd283531ee6288c5918f54d369a68dc6a08f15942b487e0a0471d5c39b521fa43e42a2944c7d10b461d8c94454dda9ba2d328d6c5a3235940868109023260e2bd2999c5bb0b46428499952cb8b464b2a804cdbf20113a0e35e84a69a77187c30e8d3b1d06411a69ac7d10b7642ba8bec7cd023e45f2945d28b26f9474631891d09a5f27749d14d399a7234bc69a87e09f371b34a3f508ba18a4b527f9cd511fe63e3c6a287cb02223aea8bcc7d322f24152701c7df0e32380a8dacd792369518636e8f549f1336142b98f88a9c71c2443c8706a97f15d42ad5119945e290a7edc0e9055e3f6a9c2cf51270953862e294e0a75f1f445738f37275d4cae87e932a9b2f4b1c9864f838ad23e0a98cc3bd26323f328b1c6e324420cfc3874cb58dc635b41a18708a53b4a743ea4ccb8fa2087c9364d019a023eda68ac7cf0aea112468a509589a21c5c36587089e9b1f342678ea6a1873d048615079823241e26d9c4cd1b654d462009350a6af351c74a9356a6671e9c7b49332a28b45147a64fa78faa1484a3f4e6d8faa148ca414f6b8f9212bc3598f6aa003171439f8d2a9a1715e46854dc99b9239e48004d7d9afa1f229a5c7a50afe1d4c9a552b5a56a1f52919d22124655376a6e8b4ea4733afc783527d821a49f2a1cc7d1047250e2709c7570e594bbe3e4803f25dd40661de8f70a9cf2fdca7355078f9a05b4a834f358f9e146479a4e4b9bd64a727ccc1691f313ef61038fbc9d371f5436e92189f933214873514f820e453a85ccd471e2a502a9dac213276947c67ce81471b1d47d636e92f528fd52ce10594b2a6371f2c1c68f59021e4c6a67bc7cd028a0114a284d838f92) (ReplayFast.packedGroup 6 0x4c0475e90aaa7a31f2c3e487d31a564f443a180b1016602d47e6905904264d8a7facff52745553e7c787032749323e3aa87c903da0bfc0258c8eaa9b046468055278726549a9d7cad3275d45be321916eaa971f543d19084a587354c9615549822a35ba91bcc8326c14fc68c290b8a3e300fc7104d678aee359a9e4c2392791427e22e909e9a03091c1268c6899930124a9e5263a4c635229fbcad30fa22b9c79b93f6a75f2b6c9d750759b0a15dc70f950499173b047ac50b79aca4eda7c2d0211f0a42daa0bc9690972259a979ca210f9e44449cf92f3282e33c4645553993aa40228b9cae70fa250248b951eda3da48847a94f979ba23e5c6a450f5a18a43d2a08cadd15e25042a25c563289553fe6769360a4b328dc92c8a349cbf316c62c928299db33ac676926e99eb33cc67a926e990731446299282a2e73cdc9fa5049a09245ca95ac7d50a1e4ad29ebcad327de3c4485b4c8ba3ce4efa6afc1ad0362363a949c7d50f3e4a4a7bec7d50d9a388c7be54c9a7aa54aa9fdcc4d27f54c062dd9300a7f71f5428791c8a6874d0c596537193ba4dc289bcf2b1ada13b489b53019cca1f52935c50f0fa954b6511952d0f9d37ce2d187550e1e345c6cd55458faa1b749ee8e7aa97b52f46a44f19a71e3222974c6b525d24742626cc4d0a1e1f52634c7c91ebe37f46a253b79d82518a626cc4d276e31a41e883cf0faa13c46c285671e564564a1a855708be117478c95450ada15dc3d190850fa61f2c09e83891be605ac0b6926b073a0c3c98094f722a2386c9fd924ea4d705b40b487d30faa1e8c2d18e4b1bd650ac3258f71203249ac73584d50f1253240888d5f24a648ec63e8c8b056a0aec9eb8e3f1bfe320c72f55458faa4edc6268c690ace155c2788f2b0f9e36141bf837322a255143cf94fe99171f240418c7d1cbe0aec6454df3a26e37b46b68c9698d31f549db85bb1e0d322e6458c68989b4edc62687d30ace1f5431a90cd1be65172626cc4d0fa935de1258d76a4db1f2417f90c5015249b2626d3b70f9613c47958c4d2a721e7c1879074aa731b8c9db87551ea53136626845d08be1f2c9db84f11e5654e466493ad08b2117422f87c9071211946c28deb285634041ce8d8f23e24fc2a9cd3b70b763c1a9f8c33d1c3541d6371836f29ee366a680c3890b7636143cf85a31fb21d5436e8e250e1e40646b694f71a2e4ed489b837520ae35fc6ab8d0120e931362b38556989f313c626913127e149b663b8f6ca247118c8914e5d8fa618d472e4e0b9c1649b2979d39f22224bcca9c53b7a76e1f52a82c7d1049654129e1c4650aad3b5639f8ed50e5d4ede3e893b70aea1f2417f84f11b0a159c795915928a6523c3e587a30fa2159c36e8e8125fa51749eb81af236e35bc7a953b78ace50d49db856722b21f3c3e884f11b0a3cac3e487cb1bfa320417f86dd1dae3a04324855728ba117c6a890c5191e4f0c1bf918c991f1f249108d6f28f639f408a8c8ea76f4edc3e785750f921e8c3e88f2b246e119422f915105fe523c92793d71ee148de9db87cf0ace47929dbc567286a1f448cd87d30dba159c3e494831d020bfc2ab846522ae4edc6a89236aa8f14cc7c7554586fe37daa24c2412891419611f9064a2b7456c8548b54aa87502488b554195b6544aa96d38f2a5954fe9c793d4aa7b047c1d38d8eaa77479c94155399df6505aa9bc13d1e0d54d6125905caa274814a895533949654aa634cc831c7d3b9e6f58f60a3a71d548e9539d8faa1b349ce537ba6f63c3a705c3450692363aa24d1c7047251243964faf9f5e1f4aa67c7d5299e16ec78354cf8faa1f2ca6791e10f92382c3e58ee7015242047298d64a99f1f3409e91e09dcf1f2c3e48e0b015211943e98389229a420409e8d530f9a502c3ea8ee71c5e3394a3251238c86448a773d40b217238bc77394cf0aa931be371837d0e59533e6ff8d85299d382e6308c651f2a1f2c70587cb20b20e243a185bb1a55382e3e683890eba382a632cc6518de396a705c7431c1531866308c691cb554c63e58d452102441aa84c0b9017a3d2a7f3cfe72a11323e63e8c8ea7631f3c5118e79276154be0a087caa68315e44a95117a7ea445c9a0552d945654ae73c92acaa5328347925527842a0982a92d41127dd51fe371947ea05f2b74574911115e22cb485b8b47205e40cc7a08b58a32f396c8cb8e749cbb39743e94f9782da010c7cb55238fa2092c8c6544595b65112a90cf350fa941ce0ee810f0712385609e8e1499c3339467090732969547e9358d469c9339243e94f47a1c63d1a872c59f0c8e1af487251238d4a448aa2acadd1e2134a669487d0995332a4a2a52d19b8e368c8f38f3ca48f35146e99246a6bb1f3c9ae92d0a68b1aa49a251e18f960e248a6506b8f9604f41c6906aa5074a0c8f0551d8faa191c897551ba8323e1499e551988b241bc3e685790aa9545e4e18dbea9d3070ca745515a9aa526a7f3c9d31fcd544e9fa93411f0b4c1c5784dab9b5620cc7c25511a4162d548ad91d8aa1f1f2417f91a0aa1b07743e553fd8fa618fc9fe550b9ff64d828fec7c9015647f2a84c9c31ffd3c7678e8fb89ccf35a483b4ccb8fa2313c62690c519954dde1d79376a5e30e2408792f106461b8c1de9218a9171f2c1c4948aa4bf46740ee8486a67f4bd46c285549b7f36fc9d1933f24be))))) (q (q (q (ReplayFast.packedGroup 6 0x3c44a928b2d168239545d18bb321c6403c8858dc5177a2efc806871d06c21c7c78b93831df64b84821558999e23beaac0d5810fa937be506893d2a2e28545118a2b0f9e39e495689d3138640243e587d321422c8c3e68757202240d48688c892a86544c5748add28164ec496890d32182254c6f1857908321af46f75583941a4d8472f8c8325064be4ac15587a7ea445c72f8c8325f24ab29a6c93d26993e2649e8f88ab0b00d4a934f898f9225447c44dd5a05639548868dd4ab07479c6c95581a62a1f32abfd3832761401649e9004aafb25a44b391e7096a4efa833c3b920cd432e19e83430655348e9b08a0d1de6398c69190caa5cb4efc972550ba2d64efca855113a832546c7a291129dfb283449e90091b463bf2abdce7914964ab2abcce5f19ea4e0a9a6c7c912a244a49a65147a28e1f5289acced21a644d2abbd38322693866a188e191b9941263c59048aaeb254c7928fdb12d2259c8f384b51e793de635d8f78aae73d0472a91d899cf42e42ce8ce6aae3420487351478fa21f348a3956f228e18d476b556f8a42148c86690b8aaaf1484291913f217155865d99560a70b07047cf4dd597463752a0bd417270943e66f190f899df2ef492e831f1af7070c6bd4efd9dfa33bcaab4e2b9ad238aa8a3c7d5228e1f4472987ccaadb2f14885556b8d9a45b2ab4d0b5241635cc71c9041168239548635567888212a47414f89a252364a863cba5218e38ec6dd4cf39672274c3e6893d1caa535c5a68b4f23d23d1c71c86971e7a42f26ccc6cd1b314b463e78e791446283449e93b125c643046e392d119e63bea865cda321964b8a8b9ce5527663ab48b95135a7624d827a3cf51282e487a6ead0c71b7736c46dd4fdba82a270c97b4e679df6371a8a3c7d5228e148c3e885210f9a42e4a058f151cce1f2c7ed837b0712043c3e983b9064a45546714fdb8f9a451c29185190f9e1f44a05852121723c5473387cb25ea354c7ed87630b3e37543e98f47226a0c5c7608f5f1c463e2289ad1350f913d1e1c4810f0fa60ee4192915519c53f6e1c487d3061e317478291530f9211642bc85591e5f0e2408783b9233a3cba8a9d1531fb54a169428f46aacb41048215415aa565052ab1d1851cf55586871910a9d0f1f4c14a8e86aa3340b459295551e122cb485a939f1906487aaadc7a30ec6168c26b8deb0e21451e3ea91470f9a556c3e595190f9a1f4caaec7d1281635940878389077246143cf909d1c461f247bb8ec10dc61b94840832522ae084c2ab919d2ab93e262d1879f0dc60c5c7b3932f209635fc70b5519aa321f4c7c487c90af24722aafc3d11fb554663e983b9061e0e24782810f07a23f6c3e484590af25464841955d9a32439a7edcfad07123c148038d65021e0ee476090811a8a3a5ca4a8eaf010601e468c81db1fb654027c4c3b9061e43241c48f05200e359476090811a8a412c74b944d292a3abc19883332392020c7c450efaa0643baaadc7cd239a1f3aaaccf5125f1376692c8dd8aaaf283497193851ff5554e5e29552aaab2ce48168b4126123c22a0aca2114561f3c95694151e49451e3e693150fa955463ea87a32aa137266e49146aaa72ecc88555518c6a3dca885d1b92215483e18983a720fa431490753a3974a4a1478b8e42a89740ec8b9900b177a2efc6e28363289640329b1c7d50c861b7494e50ada21a2cb481b939f2016320c6768d63243e42b281cd00b2071390e8068d62a3e7279c4f491f322d605d472150598fa21f246658c689ac34bac5e28f0d205639548868ba31b622ecc6b04fc39af23f0a85fd0bf1b7d3f365e68f0ca1571c0c5d74e43855a0ac43ef4d358eba34d2697cd850ab9543e3e480a32a1d43fe87f87d50a1e520aa25d4692895511e82b94471a914406371912ea97f2ce4a5f5179a0564fb481991789b77402c6dd5039a072358aa03d02d1c7240cca039100a17f42fc6974ff59b6a42fc7fa50d98d7a43647215173a07645ca9e8cb2d297d3a3e7478e63216a45e2856d0ad2019512e72a8f0d1746438aa5fd02d1682443480d9179a06e482c80592eb1b77358c5e290389e1344349059101a06e4bac8b9d00b178a371481ccf0d2019410e8218bc29b6336c481c50c79b622eda8dcd1b920714c265a38b5aa05b2d14816501b968a2d6a80ad0152035402e5fb900aa01f2fdc807500d97ee40328a2c6cb228947b6a5c91ec99d333a46729308aa3f39fca8f4ee79dce1f52a63d24f0fa950aea1587d4a13f143484f4f439e861f32a9ed53d0f994d169a287d29ebb3d74a634ce799ce431a790c78d1e4152d667294b4a0cb0a4c8325397a72e1f3a97bcfff25ed3eb61c58faca29f0c4c8a74d758ba635d2aa1d54322e53ffe6df8ffe9cc339846a550ff8faa143c3cf92fd21fe14b4a1a50ffa1fe1f5428787c9014607b48cd879f0dba3b5c3e9926505e644046fe82ff1b02422c78481191b761cb2880c7d50dba143c8cd87d305e61e7c93290ff0f921f443e585bb1cca44048bc4dbb9ade1f2a923cc4d1f6544c68989246a2f33fa48bc50ff8f9e43fc3ea87a30a1e11242ba8fd30faa143c29485251ee236eca5f50ff8f9e43fc3e982f30faa1e8c28787c901461b7476b83b924ca512c17f8d811e12159c9e8544b8faa1b7428787a324ca4bf43c1878921fe1f4c17987d11ace512c3e88e1f247e) (q (ReplayFast.packedGroup 6 0x33cca558f0f15d24614711879f0b461d8c9ff914723be2c9449e9011141a40d4a8b90d114964eac80b8a15144628ac4e990092af6489472b8e79173e52fc7978bbf0e3a0d8477d93831f9e4ec47418ec119f215e4569940ca11f3534767940b28c2092c1b986dd0eae452492d87c91e560bfc7608f7f211e4c92861c6e71f4d339e1dc8389021e51fc9678ce69e1f2c9449e9011141a40d4a8b90d114964eac80b87cd142a288c51589d3201255ec9128e570fa62e7c8a39543297e3cbc5df871f0e3a0d841b18efb2706504c9d88f0ea9571f343e5958128c251343e94cf386f60c948aa8e8b28f233ca745ce7b0a4638bc9638ce29e5f2c945cf94bf177e1c7c1b19469205644349f6544d87720dec8644ea58a3215cc8e44defa8c21f4c1dc90f705a60b3416d82c30f3e0e24087824b0f923b046f785231c5e37ac8c185a122aa469c1928c8706da319c9b94def87720e24087947f2106339e1928cc12ae143de71190c925e251fc8aa852323054fb65cf93ed207e40e69058e5525d62e8c81d90e320713a0e77d89c30fa61f2c3e6946129ce39e45259147141a274c49e8f0f15d21d8c7b38ad31b26254c22c95671da237a474192cb088a3c52787ce791e1e4d844a88ad31d8233e27b3c79f0fa63c7c10a82ef0dc63d9c9788e871dd633e487b5115944639e45259147141a1f34574911125c64ec49a692a921823b04a098cf9222955c63e58389021e359468c9570a9cf1f348e687cea7332b6c85a8af124164e7c9cc8dd4a4df254c5068ad315b62bc49eb8f851b724f849cf896912ce356425a926ea22f28843e7893d20122c9457489530f9228347928efd2812445c88894e6a5574fac9cf93e1255636e29dcc95327721f2273fce7f1ea94f865698adb15e254ea633c7c90082319c73e4cf18b42469a9e8cbaf173e2d345a791e91e821a5c92e8b2527a1512e1778e869e132e7c90592eb221a3c24a258cf124b9487690e93e11a9156063ea87cd228e56046738def0f9643b4125830f07364eb41dc83891d4a51348e68f05188a1f3c76791531e5e3a2c3e44ce78faa1f3467394ab228e56046f793ad19ce1f2c86186e31fb6190c7d3947f0d72148c95054ab8f9e11247064fdbab02451c6f793ad19ce1f343e5824b21860c5c37189d3127a270c8048d650712043c2bc9129175e404450690352a2e434452593ab202e0ee45cf8a1516c21e7c70e89511fb652ac912919d26b2492468c90811a8a4c6c74c93950eae522c5698c5f15b63964902951b16723fc484b8f3d1ff64fbc9eb955528f234b468d54ab8f9a339c8a38def2b024eb42bc85589c3b0bfc7af8e58a18735941c4810f0f9a15e41dc83250ab2084c798922fa33a0e2408792f50a324a3491787cf1d323abaaaad02d1e12555486190b499cf56046f787cb1aca1f248a387cd19ce0bfc12583171ebe396470e86e3275a47341b794ab0f9e408c7228ec10e823d64023879f1c9e3e9c7368cbd18e63714a3a8d33234d339e6f783b90f96043cac08389064a084c8aa87cd228e092c3ab8e1b127a404450690352a2e434452593ab19ce2c9450a89d313864024aba87c9280a2b4caa08adb1f5a0bfc80b92251cae35944a993ad173e473436e87cf25a23b049f79081289a2cb41cf879f16722d04816901b20663f2497a817d24ca520c79d4fc99f9246740ed92cf0ab2148c290857b0ade4b1c8118e4519c61d04a6e8e2f27e2368492d910b1e5613a45b092bb1c124b041af91dca80b3c7c18b940499cf1f34ac087c91bde339c8a351a5a34a33baa02c23b1aca0bbc67c82952809497e92487ce99cf1f2c6b28389275a0ee48e686dd0f9e18d43cf8e9b1dae092c32a86530ca24bd4291852105fe3b048408cf919ce4b1c6ed8d4d24b64afc20093251e56497c6b68c9918f634347044cf99aca420478f8dfb1eb137be6f787d49f931f2c0878fc8aa7754ec9f753b99dfa4ee2962d19d258954ee9cf953b1ff548763e480eb24394f9e9f38cf8aac3455497853b9941a24f49b0958319ea356491693b899e7148476b52ab9ab233d477d5589ab124efa6f7cdef0f921f4c3e6857908b2472476185230f9a4d4e8a48ddaa5bb166c96e93529bdf1f348e695811bde451c3e587cd0fa6092c17f8f86a933043c9678dad296652627c3c7cf0c6a0c3c1cd8389021e1b743cf8ed71d36535497a8da52192432c660833706763e1c757956f1f0155fe50693ef2afe4e7aa0acb9f1646283449e9517142a404481a90d11912405480e87cd0f96288c51589d313864024a0a92251cae1f4c7a08ae92a8640ac88687cf1cf2451c9689111165a4fb48bc920b177a2efc8ec83610e3a1c7c72a93831df63c3c81f557f9cbe33d4abf4def8f9a473436e87d30f3e3b7c29085230c6a4d6c3e68f750eae37bc3518463255632f439d8dc49bdf2c8c506893d2a2e2854808903521a2322480a901d0f9a1f2c5118a2b13a6270c8048a4b282a489472b87cf0dba1f4c3cf8edf0a42148c73c86351e821d5c5d78b9f228e2d8459c9029221a1aa485095571bb64b1c6f7915715d2452484c8737216a254c90592d125d62b74888910b165a2b4c5a08f450bd633cc7e08ba31cc655826e2c6af0d6e118c6f290470ade15629adc78126b5442e5d78b9f25d640ec3e78e791446274c49e89c320121f2c50687cd25a2) (ReplayFast.packedGroup 6 0xbfc0878baf173e475ca918bcd23da36140f69083222e45349ca51eda9ce1f243e5851908ca47343e882ff2aae02a4055941b077a475ca918bcd26222c945b0893d13aa2ba45259011141a40d46e090d12756437c50a89c320123c94a04926f29562b4c6de922522261b740258953175e2e7c98a8f5b27c247b45969395215245e2815cb9f205644345d7917927da53fc7795523821e548c7e28f591b0a420c87351d78f960e243a193112aae2d844e187c90fa20bfc36e8a4b15a64c547a9872f238e32da76dcedb23ae3dbaaabc519290535ae7c88d6aa62b1f445928ae9144228344a98db5142a28ac49e9011206a43449d592c92b0e52ac6de92231cae2f34a7387cb21be1f245d78b9f262a27548048efd2772445c7928add27d62cbc7978bbcab034f243e9538586c64e12a26c63524313a1e3e9821505de3c7c7438f58a95740d480a54e78faa539c37194ab061e3d543e654e78f9a51843e6914729ce52aca2687cb07360e24752824b021e18d43cf958108b2119422f845d0f9237aca3282ff29aa4bd4aab8c670656432ca4a8337299556063cf87cd2956451c1cd87cb07125604a73944d079e0f44125810f0c6a3e1c2bc8f310ab24bd4aab8523233a557ca6a832b1f02066a7c3c7cd0f96451ca55944d1d4a092c3e482ff1f0d3e067c0834b27c5557e38086fd1d4e37aa7c0c389021e0cac8b8833b1f0145c60879170a89b1f4ca5591470f9a5184a2690ed2abe11642bc87cb0ab20e24782922eaabf539c3e694ab2b0251843e987c92abe1f2aa26c7cd289a1164798544da9561f34a3087d329ce1f248a987caa95752aca268b610c76118c3e6879f2afe148c2908e9523a21b747ba8e4526b63712abfd44d29062d82a26c7cd2b0251841bd94ab0c6a51341de8e9aa26b2b4c56d913515e255fc596544d9496539c73c8a0d127a545c50a87cd2b025184a558ea5144628ac9569011206a43449d5944d16464454aab8ae92a86148429192f5202e489472b86351e821e7c35487cb0712043c5d78b9f228e274c864832522aa33047e089c320124afc12c94150a42148caab9461049633cc1b9935324b61f247958e00a82b50544a9845924ba45e459694112762434c86093830ed643e295fcf410f3e51841c4810f175e2b4c56d8af12afe2cb489a8cf30dba1d5c963845f257e4d5484c8d5ca707434c86093831bc64b7292ed25d1cc632148ce9428a26b2e7c815910d141a45e49f691351cc54456a5586351dad5136a5587cd2b021f2c8a394e7289a2d8431d9461222a1b8ca3f8fa72432148c329945923061f246a68c8aa22b448c23182cd05b60ee4a308389021e092c864832519820a84924919d0aae148c290948728b23abc6308c6718ca0dc47c94f91a33a3e42a26c7cd2b0251843e594ab228e092c5d794e71cf224f48088a0d206a545c8688a4b2756405c5cf8a1513a61e7c7a086351d4a288c51592ad244a423ca268f451e3e0bbc37193d91dbe555c57489c3281240248899115204240ac8868b39216a482c975903b2016358c8068f0d178a56148d2544d9496539c73c8a0d127a545c50a87cd28c252ac7528a2314564ab431a879f0f9635940879011206a43449d5914715a62b6c902944d1dd24f5c7c292e3269a0bfc760908123c61b8c9ec8f591dbe35ec6a68e971c5e4dcc6784ee9927a404450690352a2e434452593ab202e539c73c8a150f9a5604a3094ab1d4a288c51592ad244a2b4c56d92052a36451c3e5908f0c6a3d043cf8baf173e274c815910d1dd21b8c9ec8edf2aae2ba44e19009222a2ce485a920b25d6476481d8e5520162d046b18b2f201a3c345e28cef234a33ac691558584ee56129afc4010bc24d7c71751e39496539c73c8a0d127a545c50a8a2314564ab41dc94ab0f9a51843e58389021e451c12589d3064a0a64150829f249253cc8ce85571386555c80491149a47320c6914ee9877252ac3e694610f960e2408794e7064a0a84924919d1dd24614aab913f22ae155a774c9d3127a1f348a3958129ce51843e5838929560ee40878325054249244e1900903b651346608b9f2022283481a951721a2292c9d590171cf228547528a2314564ab49128ad315b64814a8d8f412056443484783cf07a22ebc5749115167242d490592eb23b240ec72a900b1682358c597900d1e1a2f145df8ee90e3a478cabb544d8f9a5604a30944d0f95423e3cf94611aca0ee41c4810f211e33caa55c7cd2b0251843e587d31aca539c8a3879f211e2c943e587cd2b02539c8a394ab0f9a1f2ca739461141a24f4a8b8a151d4a288c51589c313a64024abd87d31aca292c8a39115230a388c96887630fa608541778f671d0e15e467c87c8a5a32b4c56d93eb25a24ec44a989e713d211642bc95671e6240f42ac8d5b245d52ae59694ab16c2430c891846305a60b3416d82c30d4a1f4c6f79461077243dc231879f1b0a15e43e48ec119ce154c2918e2f1bd6460c2d091a71d120d841b18d79243a4bea87bd0c921ee1484a3f4def9bde46fc2e08f26a95752acac087cd28c21f2c08783890fa60ee467994e7141a24f4a8b8a151d4a288c51589c313a64024abd8b25175e404481a90d114964eac8a38f0f15d21d8c8c28e2327fe5504a898ad315ba3d9c9a092d0a7ff1f34a738baf2b0251843e589c31d4a043c1c487d30772))) (q (q (ReplayFast.packedGroup 6 0x34da989ccab179a3d549d589d5138637049b392c92012285472b93d51e1134de9e593612292408c57f85e31d153f4e28c85750aa945b69a586dd08b21e7c3e78f35089214642ba916d2836414c26884d51fa619240cd8e7b1a6e4b1c7518551262639147309046aaa71ae432192a0a0772e7c5d792eb205a38e4886903b29ae314c62b8ba3272a554a72fca0d273e549472f916b2761542e5698ae90fa22d345a791e905661a5ca85504195a62ba43e88a0d20822d345a791e905661a5c8b593bf1bb2400a784cb2516722ebc57487d1173e561c956902d15b63c245788b2d273e320c67693952a314386574937d21c2500a784cb39175e2d049848f08aab34044506903521a24464aac8ff4a3b74a0c8ed81cd296d373650689531b6a28545108a2b0f9e24f4808903521a21f24a188dcd282e371a733ca0d12a636d450a8a2b0f9224f473392ad26fa356c97c8f511b8d3d6e7ad87d49c3328349ea8e189ccf36d450a893d14564ab49be92591ccd3d6e3e887c905fe3d6c11c86dd29ce54ec3e781ed00961e7c8fb87d30c6a53549b887cb021e0e4c76d8eb11aaa314c62a816d04ee00d4a1c8e7d1f2e169491083a9072e03bc38787051ada345c6f186771bfe3b74a48927a9d630e4c08787d105fe08e43e781ed009632ec0b481c1022a3ac493e8f9f199e52dc6b781df26e61c3c2d2946b1c0e0ea48934cbb9a9232ec8b25371a5ea3b5a8fbc7c92a761f3c7ad82ef077208543e882ff047247dc36e8bcd127a404450690351956288ca73895315d22e7ca55946113aa4dc450a8a2b191240749b387cb021e437c1c98f1f2646561419189c32012292ca9993b12812444c8888add1f0a469408783b9042a0e4c1918f1f0f3e1f240f687d10096190c2e293d91db6388465d954918dd46965b091a51d9e32cca578f52a34b437c08789d507721f240f68e790fa2012c4a98baf15d2283476d91a519763274a5f8ec906ae0d7459781df26f532ee3e88dd11a9232ec99651f7aa761f3ca7387cb027a47da81dcbaf173e4bac81d94d717462ecc871956d201e2ef45df8d630e3e4034a3495651e2d3d6ea7387c92a761f3c0f68e79127a404450690351956288c3e8804b12a62ba45cf94ab15a6407c3e590df1eb604ec09e813914962f34a3093ab0dba275491192c91ea64dc49108d6f142a045451592ad22260bfc6348d01138651ec7bf926f27c250946598cad27962ce4597879f205a2d0498490331ede043c934864329aa0c927b7cb611ede4f44a884f5ba9ce1f443e590df127a404450690352a7632aca558ad3203e1f243e781ed1cf2288c0258953175e2ba45cf91f7179a51844ea8f5b26e228545158c8924464b244e190091b464b348898a4b25e649bc9d89583165e40bc59787d10f920bfca3086dd021e07b402585c519fa18ec3cf948329aa4bd43968edb1ade553465b4cfd8b8a1f443e482ff179a07b40258baf173e1f4c59283b91d8240fc9848cfd1c420b5c8628f43167205b49ca9406a05f2d847b7902f0fa21f2417f8bcd03da012c5d78b9f297e4f946288c7d03864c9c9068ef308ca4f7a9f2c7c903da1f44a30939527ca541a817cb23205e3d049f64f6f965e2ebc5cf94bf1e5e2ef267ec7d30f9231f4041807905aa0b1467e8f6e9c430ee43e481ed0fa2012c7ad86dd021e32dc39a87431c42084c1918cbb198a4cb2710c7d10f92012c6a4905726f238847038d6d0b4a38a2636cc6d0fa547de36e94e70fa2043c3e481ed00960e8c1c48fef05fe092c7e28fb51cfa4de4a5e8c7d1ebe0c546b28cad0fa647dca26553b8f921f443d085192a761b747d7846308be11742328ee724ca0bfcac04fafa9ce1f243e5953b0dba0e4c3e8810f00960bfc7d7813d103e3b2c98a8f949f5f539c3e585192a764c4436e87a124ca506c1de8faea62b4c547a94faf8f9244b43e887c91f5e1f4c78f810f1d760c5c6b54faf85fe012c3e9821507263ebc1778c86a62b488412e82571cf9489617f93c89ad71f4c10a813d0fa20e8c11d8393021e012c17f8e5128f6096c643945b20ae35aaa9dc7c90f96539c3e8953b225a04f436e8f531ade489402582ff1eda06bc28c89c32622292c569948316c24c52a9dd4e70f9244b43e487d129ce1f2c17f92252a76506c1de93110a321e8436e9265009631f49338fafa8c21f4c36e810f0fa23d4c9108d6f1dea541c6a4944128f63ebc1928247049a01d46495267a9ce1f443e4804b244a31f43e5953b28c21b743a187d11a56499c8e38ef52a0e51ec6a4553b8f9247348969504a5e72ba45698adb15e227543e8893d25e63d6ca9d4c6d98da084c7d5522595a6539c3e590df12a62ba43e8893d20222834a559035149636f48e689d5138637048048a1521a23c949d592252812444c937955716c24c448b08b2523aa314462b91e923ce4f846dc8b2d28f240aa8ead41b077a4c443e987c92aae02a45b0851908ca270c8ea87d105fe473436e8a4b15a61f2c08787a129ce012c8eb813d027247249ed8ecb225a47947a990c50aee15a491087491ade48f4a7b85a51966538c693931526e6466429c8535249206bc9778e311f85475ea0d83bd26221f24aab80ab01522d843e88a4b127a40445069035239a14642328dc121a24eaca558ad31b7a539c3e590df142a27544e190091e4a489457494092226) (ReplayFast.packedGroup 6 0x12c08783a719023db475c9447288251ec8628d011bae1f3c28c91011b5a0c9a625cc4b06264e82ac4cf5f01520c4c9d0d12d274133d6506893d1b7e28545158ad30fa243849cf8dc719ea56229c6c7d529ce1f449c680430fa60ee48b690ed0f96043c62893db251a1164a3987cf26b246742ac8d850af254f2946c7d121da4f6c03a81390276043c02183a70f92416417f8f5f225a1f3c6ca8f6d239a31c46318c771b560d0419c928d0292386a628c7d10fa61f2c6288c5520ae043c8768043074e453c6fe84591bda36147d087431f2215627d0c7d1074e010c6288c550f96415c3e98ded1b0a43b48a78dfd08b23e8474291491e62156491a922f1d193e863e883a70086314462a87cb20ae37b46c287d321da453c6fe87cf0a3247347d08d6d1be951ce2ba93929bdb37b40b391cd28e537f63e883a721eb010c3e48f5f225a43d46f68dfd2071453e08d914f20723e829c6d16d0fa64e3483387caa71b1f549c684590fa60ee48b687d129ce43b469280790f96043c74881c31af64834a438ecf228241b46644e9188b21f3c28c85751d2248340eb941e9a4b2c9449e9011141a52ac5698a4b1b7a40d4a73938d1a4a43449d593671cae28543e983b922da2e7c3e59495179a483c73c8fdf250631f45118a2b255a2c945748ad31c763a4c8548b6116724e62907d38d0f9e15d49c94c7d8aea4e4a9ccd54327314e363ea94e70f9244b43e887c905fe1f54a73804b22da0e9c9c68c7d0f96483c6a481171fbe4072907c7d307721f441d38c5b043a084ca548dab241e330c14a9068a71b1f2466587d100960e9c0548f5f06261f2c9d0c11b27b64e8480ecd8f207347343e74f5b8a3215d42aa516d8f961f548b6810f1eea3d6a692c93d138636fa9afd2f50d524d7c692516da9ce1f448b687cb1eb6116481c87cf164a24f48088a0d206a32aca558a4b275640749b38e570fa608e4177958507721f5436e90df021e2ba47498b61271a539c3e8916d0f963d6c22c90390f9e1f547498b610fa608e4177958507260ee4087821506461e7c52586dd225224f48ce81df03b62ce462c8eaf295a065c7588d79027a4bec5e69461138612ac4ea921f28113ac63e887cb0fa645b411c82ef2b0a539c7ad845920721f3c08783930772085419181df03b631647578b39233a1f547498b61164a24f48088a0d206a32aca558a4b275640749b38e571cf2288c78f879f0dba44a45d78ae9173e35ec75881971a92415c9b989511af235647fa92fb142a12a42558ed11456487c2cd92ad2052458c8d39543221a3a1474780491d0e2f329c6cd19271a1f4c1dc810f1a321f4411c82ef2b0a0e4c10a832318b60d546368cbb052e0be417e82c726e2362ca5b538da5ce352497a9371022a52942aa89c328f251846c28dbf1ea6275450a8d6f200a4e3459c95332762550c88893d0a96f52dc7374c598fa208e462d8c5906aa0d6c65d82f905fa1f7a81ccfd30fa94f465cf902d221a2ebc9e88b2d216a2d0481c54098fa23d145749011141a40d46df90d127561f3c73c8a15144628ac956940921be40249d89111204242d49059017204a50640878baf173e3bcc6b08b41165a2cbc59190bd1af63ac44a8516d8faa3d6c8b687cb021e3dd622c86dd0d521e7c31a90a126963b5c9b8935b1eea535429085231c5e4b1c2008e4521f945b65698f5b175e2ba43e894e7127a404450694ab206a2c943e590df138636fc50a90d1203e45b45e6946113aa402470c93d526ce4b2472b8ebb149654ccac3908f27624444596923718a247a48158e9316c148de5928b2d173e3a4c5b094bf177a4e5491b8f2ea11f11647e954b7837e52da75dcf5b0f9e14642ba91c8a2db2b4c49e9011141a52ac81a916d138636fc868901f142a3d6c22c87cb021e1f4c1dc8b2515d21f44a73837b06d63eb41e890c9064a292c10993ab26ce4b2472b8e931fa62d843e78a231cf228acac392ad15b62bc475d8f5b22da11647e987cf1d262d8459c8a4b0f962c943e987d12972423c6414ebb9d7605fca5695709d770ee40878ebb175e3abc0cb91db00ea33cc6a69462a3b7043c1dc8b9f1af64e546a494bf06ba476c5964c8395d22b4c73c8a0d127a270c6df8a15144628ac9568adb15e21f44808903521a24eac9649587295636f49b38e570496539c09e83891eb611645d78c8329724de49cf857905fe425c9e88db72269554e3cf92911f4e148caa9516d8faa45b47f1863526e13f8e3e5810f22da2b4c7ad8ae9127a404450694ab206a1f4c59283b908b23a4c5b08a4b1b7a270c6df8a1521a24eac9b392c91cae3f8c73c93711fa651e45118a2b295a34647844fe38f9e15d49c952c5a8f23b5a9bcc7d100864de4728516da2da1f528edd1db273d45b67ad879f22da1aa431a84590dba4d2c85094d51dbe4d6c7ba85210a4638bc96384010f96391408790fda1fa12349628fe2a2db2b4c7ad8ae929ce24f48088a0d295640d43e98b250772116436e8e9316c21f2c08790df22da39e46bd8a4b1b7a3f4c9898f5b08b21f4c59294e71fa6288c49e9011141a52ac5698a4b1b7a39e486f810f1d262d8436e83b922522ba43e8903504963fbc75d8e1d12a23fd450a90d127564d9c9648e57138636dc97b94c92b0e2b6c57893b11cbe2cb459c8f09168251e49848ed724161484291903b258e)) (q (ReplayFast.packedGroup 6 0x488ca8d902d241635cc81b8a231c72535a728c04b03da0bfc125813d07463eb47288fc528d63d749c88079196e51b49c352ab95a62b6c5788a0d127a4aaa79ac7cd0f9e14642ba8f35283e35b40ec83a3009646dc0f99484a48b49146a554d7975e4104a6b8ba527664a129c6d38d0fa931d69c88c751f154e36aa2938d29ce3a1c3e59067202618d48668e2f1dad419e2dd8393021e1f4c1dc821505de419c78f83230dc654dc3aa90510d7a168c3cf9177246637cc85d864b190d512e3e9821528953a1e9c68e870b763992743d4e72a8a1f243e59323271a3a1c775810f061e0e4c78d839d027a18d4ab7863507261464897955122a236942ab825f291555be3e7811f03da3f7cab7949922a2519c99c939729664d72a4cc7cf03da04f41c9810f20a23abc6a49499010653b2775d4e70f9255143e593231dd61b8c7438f610f9e3d646a7813d0726043c828938d227e18d43cf92c529aa3b7c22f935f03863abc108923325e14d760429462a9db1ea49cb4eeba9ce1f2c09e95450726043c828938d0f924c8c74387550dba18d43cf8df322ee3894a6a8d6d219252cc1b092331dd60d8ca76912d1aae352c9ae8d7526653dd629186491eed454e1778dd305c955163ea95450f96454c0878f74aa8b4e34aa291530fa61f2c78290130b763da43a192a722aa474c67190d89ed34e3478285bb25313c16a73938d22a655143e59013021e1f4c22c830f027a0e2478292a722aa3da4ab8919d252a3a2aab8c3b926b255c27b4c10f0fa60ee43e785750a32414c87380790326075ca0fd41f0f9d454e3ea938d22a616ec7325153a2a61f52ab7d2f52ade3c049ae5153a71a539caa287c922a61f2c1878389219a3da43e78635027a3b5cab78e2f28a23cac92d4f69a19a18d47b4912f1c5648543918e331b49454e3ea8ad3127a404450694ab29ce1f4caa287cb0f924e348a98a212232407c3e78389061e043c78283b9027a2c944a98e3b173e448c5b08b39266e467487389c323d2479c8998dcd25ee371c966922315b6550472b90b51496482c97193eb165a2d046ea947922c14cde3e995450f961f248a987cf0f46146499b930f24ca1ba4a2e5337a9ce55143e487cb021e1f4c9c691530f9e4cdc28c93c2a66f2c94569893d20222834a558a212232407c4e18dcd2446395c09e8389266e0c3c1dc90c9254e3eb48918b3916c21e8c1a58d711c763cdc5cf905f0fbe0f4418082e31aee292c14d8ae71cce2d349cc9479291245448f250bba176385c6f4840f0c3155163ea95451aca1f2c0878f74aa8b1f546b28459164a2b4c49e9011141a52ac81a94e7225255144a88ff521a2407c50a938d16721af42d1879f22462d84a908e790eaa1b748098e251be645dc9ee87cb138635b45118c8921be36dc9c290f12446292c792946925c6395c56d9541216a4fac9058b2d16824f4481d94792796342c70b55218f9e548420a8d82aa431e7c3e7952121ca135486c52958a42155a9eec6dd21ca4f7486c55459aca4e34a7387d52a8a4a543aa85bb0dba41dc723845920261cd43e5908723a6473c3a0810f2a6e366c354913b221e4d6c219932a9b371f2c3e787d50b7654dc6cd87d2a52b539caa287cf03da1f546b2938d0f3e448c3aa86dd202638946f987cb1ada043c1c48f750fa64a5485b8373008a49046c78e231f7d55163ea8d65271a1464809954499830e3c192832b19820d5c6a44d659aca1f526cdc3b9021e07b436e879f1b3645dc7118d6d26e235ec9c2925302da47c29c2c10f02d24e126b2cd65271a16ec7324d658f92539c9c68d650c6a1e7caac87cb1ffa07b489f86a9276e339466f85231cf54ede9f893b70a4238bc78a8d4d08024f1485b86dd1b3637cc6ba925b1ada352c6f18f2b1b1e10e41b78ee2a76f18d476b52c59c5e5192aaccd652ab21f3a83ac56d20e9556628c87a10dba3b7a6b2c7d30f963594a73938d1ffa437c08783b9164a1f2479b8ad3127a404450694ab206a556457392c5276e292c6a68dbd167240948918e5716c24a5467989c31b7e285486893ab27ee316c9e88a23275e1464a64955d2a714a5609e8d65276e3a5c7f78ec1252a412c7af81ed021e0ee436e87551cb236749978ff7226e05a40a58d1924a54b169c6912316c22c94aac89c31b9a4fdc3e785191442292c9628c5b964a399c9d7938d1e6e2b9c569893d20222834a5594e72232407c8128e5716724f42aacc7d30f963594a73813d271a3ff408783b90f92012c1d186dd2ab207b47f78ec1276e528c74b94bd18b6084c2d1879f24a60c9465a91a7236d55663e594e70dba1f241d1804b271a1f3c682d1cd1a0a53dc9c9511992a61f2449e9011141a40d486891192ab23fd492c937ea71b4e343ea540395d22b4c7338adb15e2254c506893d280633d48f38dc6a71b4e343e5916d021e3dd28b6d4e722da4e343e58c4b0fa20e9c3e4804b02da453c17f8ccb021e18d4ac490f502764f6c82c912d0f9e3db46ca91cd0a3244043d18c7518ee31c46318dad032a36ac0a494c0a1eb1f443e48ccb074e43d2625d4e722da4e3462587caa29f04e48a74c4b8fa21f2417f8ccb0096043c1d386352b12312c09d93db0272416489687cf19023db428c91010f463ae463a8c771b5a0cac0a4819498971f441d387c90096332cac48635189644b43e887c905fe) (ReplayFast.packedGroup 6 0x53d46c793fb0f3e35b436e946b24b61c1496d92c3191d337678c9545262f1f5496d87c89f071e143a38f82a0471cfc8114efd941a1f2c3e690df138624f44ea90091442368c3d192e31dfa28d498b895319ba3cd28a4d4730fa93c6678c9149239a1f52720ce411ef9450e3ea878d0a1e3dc48a192b0a2933c648a487d50f3e1b3439f902326123dd42e492c71c5e33a497e51499e321f548a48e530fa145269fe8f190faa1b4c39f91490c8e21cc32490230b924b1c71794db0df64bf28a4c7cb1e3245243e787d51ca61cfc3698ec105fe0e6c8038d9f1b324da48114d9f9aa6170c6cf53fd8faa1f4c35486351e92164c3c593fd209d452678c87c90faa1b3439f91489e333c64a1d87d09e334ad4569893d2022270c6df8dc3202a1f2c3e690df13aa40249c78f39203e3c6452593ab24461f5490494ef0c6a2c9472b87d328f2192c3d18519079e0f4441a8b3916c22834a9493d52a8240b49a88baf1d5a1b34a7293ef1d0a28846d190e11e3220d490487d50f464d44366851916c21f344ea8a4b175e3ab49f783a328d63dc437986f90dee3be4a1650e1a1c247a277ccef90c123482742c7cd00960bfc1d187d3027a52e40f694e91d0a357c8db918d297a05ac0b78d6d034a510c94f8e691f560bac70153ef95a624f480889c31b7e370c80a87cb21be40249c78f39203e4eac91187d529de18d45928e57167254a4aa0902d15b651e409e87c912a244a422c90531b724fbc5968dcb1682482c6b98dbb021e52948f0915aa6a348244e187cb16c24d443e6813d22fa2884a618ad3127a40446df8dc3202a437c4ea9009271e3ce480f8a4b2756488c3ea94ef0c6a2c9472b8b392a5255048168adb074651e428c9181215251cc4a98efd27de2cb4ab493b91fb22ba29a8c7d5241214643e484590aea1552904c7d524124d4456987cb0f9a437c49e89c31b7e27548048f19149654b456d90111b864e3c79c93ab240a405480f92232a36288c3e783cf07a204f459c8b610faa0e8ca5c8ff903da45f4a5d879f21524e7475686cd223640a45068b252762368caa08f11216a482c6b98f0d28f250ec90c83bd1ca13fe656987cb0f9a437c49e89c31b7e27548048a4b2a5a2b6c8088dc3271e3ce49d59205202a407c911951b14461f3c59c8b610faa1f244a891291ff24fbc9eb902d1b264ad43e587cd0f9e52e46bd4d93975e3ab43cf911b273a2c945068b2d1cf2372c6c9920b1c7240fc6b98db127662f14a1d900f20824e8a9a8d43b0fa148263e986a90f16164c31a93fd1e92413e39f904f2412148433692c726a23f2a82ed43b0fa135ee0878fdf1af645fa78ccf1908ba117c82e87d520921f4c9d6943b0fa14eee3ea87a328f2522282ec7cb0f9a3c6409e846508b21f243e781ed2876541278ccf1928761f4288dc7d50f3e1b343c5863518e53c663ea86dd1e321f2c3e6824b22360bfc72c80a90156417288dc9c30f96446c1258b6127761f2c3e6824b23854eee9dd87d51fa61f229ddc7d5127a27543e690df0f9244a42b38a0d12a24eec8ce8b3915a61f3c5118a4b1cf20ee40878f8926123b349ac943b164a41749558d4d28f2534a78cc7d30f1618d43cf8c72a23747943ea911b0f3e1f2c3e6824b0dba0e8c39f87cf1e320bfc025946b296207b48db8e1d1ada0a4c90092870e124b4c38b8cb69e332b4c49e9011138636fc6e190150f961f3486f89d520124e3c79c901f1e32488c51187cf22362ebc3ea86dd16c21f244a891291b5e2b6c902951b14963fe49f793d7246a1f542ac85710afe292c894879f1d5a2ce449e92b5252a4c247ec8a0d1d9a3dd46a38b25258e100492d91731c8a124c24b849b28f2122433c8d39243132de17f824b027a3f6465b87291d6e46a288dc24b0f961f5488d82ff29ea39643e785192785446e3e587c90ab215d43e6813d0faa15646c287cf1bee0124795911b02de05aca2b824b256a496c2ab8fad200e38bc6e98d531b12517c3ef927b077e0ec463a4d9f9b3e431e2d28ed29e8f092c27983a309d651ac38255739b96482c6b9893d168255cc5929569207e38e47a39041218d36a643b8f72a1d70a4c87551e995d21f445698b411b96482c6b98dbb1caa40fc5a68b4f23d236a4348869723e646f49724f498fa61e2c7a45173965a372c5a0920b1ae636ec8b9950b207d3ade6ab8eb6aafb482c6b98dbba76636ea870d0e116593c0e592893d2022545c7818ad313a637249d592231cae4b245cf8a23175e4024abe8fe727a228ac9458adb215a2bc45de8bbf0e3e5072abecad3127a4fd4abe90111b7e370c7ff8f39275655049fa957929b142b65928adb2a822bc491a90ad297d4e7e6f492ca9e1b1f348be804b175e3a1481b816f2016358c8068f0d178a4ecc72a8b41165a4e7c7509524a613191c8ca541da73e50749844e5d8fa6397421e86a91a05343e3e88d0f0e421c947d94e5d8fa61aa472e4df38dba37ca8f3c56708be496c6268558a77b11649de51098b764422680cd01191d3f9e49e95171fce4e3c4b4896723ce12d479e52998b764a62961d3c325863d7a984c93d273e5494abe8ff8a7e717243974cb785fe32da81fd03f27e5372e6e59308a46b2ce48165149a29248d42e19022a5574e347568baf15a62b6c49e9011141a40d465593ab240a2ba49558f85165e2d0498494ab203e)))) (q (q (ReplayFast.packedGroup 6 0x292c49e9011141a40d43e689d5217e43449d58ce115d24b24a558dbd2446285465587d516c24e343e590df29de18d4a3c87d3164a395ca9e94f5144228acac39235138645244a9940327722ce45969572aa7b32aca7092f50f9215d48e44ce1a8764e32655ccab29c24e343ea92f50da63dc43cf90231eea4b1c37d8ce0995732ac3e8943b271932ae65587cf29c205f40bf938d25ea43143e6804b03da1f54369873f1ee21f2ca9e879f2392361ca7b946b0de61c22655ccab20ba4e32655cad314961f3c73c8a23141a1f3449e901113aa42fc50a8a2b255a2b6c81a8cab275648144a887c92252401487892e327ae4faca558dbd2446546c3ea8b61271a538497a93fd0f961b4c39f8f7127e6270c91a878b27962c94597903f1b96482c6b98d98a7fb2b4c52587cf1cf2288c50687cd127a40444ea90bf142a28ac9568adb206a32ac9d5920512a21f24894900521e24b8c9eb93eb08b252ac6de92232a361f545b0938d29c24bd436993fd1ee21f2c4e192350f164f2c5928b2f207e372c8c087d525ea1b4c7b887cf29720ef43e694ad1fbe043c68c917ea3032ebc76b94792af936a63ea8da91eed5386a7087d123024c02a70d1810faa51848c094e1251e1f343ea918129c2393428785670f9e426c0f687cb27f61e7c36e925b25fa3d4ca1593c30f0635bc3a487531aa235b47c7852f277a340284dd4e10f921f54287856728694a3e3e687d50a1e159c94787c905fe012c84d87d50f9a4a3c3e587a30a1e159c7b88d2f2786514c7a98dff2442363c6b681af1faa3f442938c4d24b614c4aa3924ea137454437586e92136351c92d8c4d0ac153863ea9181271a1b4ca7087d52302518464487d123021f549c6873f1dd955f6756957c99131f5464485190f9a46049c686d30e7e4fcca8e9421298e3dc49d29221279a012c89687cb1b1e35b437d8f8ea79b4e9c3e44c898f9e1f348c087d5271a1b4c39f93f31912119422c845d0f964e949e68c8e99132b4c49e9011141a52ac81a87cd13aa42fc868901f142a3224911938d0faa460436991951ee21e2c5928e5727fa288c51587cf1cf22d8439f93f314964ab43e589c315b6550486f9009246a4ec49f58b2d1b96482c6b98d99207e442473d8ae91b664b3c9b08ec9282536663ea86d31ee22f3475686fb1b3236ec3248e232a9e2eba8cad38d23021f54369873f27e614847178e23232946068c084630faa3ad4aa2850f25613ad68c094f11d6955aeab587d49d6b46043ea8eb52aa646047a491811f36554c8c090c71d263a7412582ff26ad3ad689187d09e931f5435287d30c763d2475a84330f16118ca3e87d308c63ad421985211d2a489c352863b1e92164c7c18e730cce41c47178ef70e8a3712a3ed47d1ee6171c3349226a6af1f5429185211d2a1b347c184630d4a190c9ab879f281e1a7420092b30efe371479587450ea21c4c2f8870f0c5a4dd2863c7cb1d261f3c74e8ec1049646043ea82ff0736401c863926122de1f52930ce2f1a9a498495950c79aa6431c8384e9da302448c3ea4e93a3021f2474987d4aaa746043ea955322461f42aa9d1810faa554c2879482aaa746049c694f1271a092c3e691810faa1f3c3e5813d2aa60bfc0f686432236448ca0787d31d3a4632aa9c7d5271a1b348c095530f913a761de94e8a27b1f543e887d3227e10f43c786a92816143c2b385a3252618d43738deb1d6644f48ab8e9d213e4af42f2866b1c6d3a7689f8e9d217146068c08f192a8a33743e595630faa1e7c84287d30fa2168c1c487632816143c18792b108ba37aca1584d32a0652d2ab1c7d50fa2502c2879562aa07540c388518199ba1f348c0845f08ba3c64aa287d50a1e37246f58f71298e1e243c184d51ace33743e88f3715ce24f480887cd13aa42fc6e1901515a61f2c8c08a4b1b7a409478c95451b92552c5928e570fa6437c22e845f138640249c78f3927564fdc3ea8deb298e135464b84651fd61e8c28792651ee21e0c3c490191e6a11644a98b611cd61f3409e81ed29763c041878cf729524f1c7f94e6b9cd63674698875f1d3e53649d78b3927a1359e3d187d10a1e1d542dd8d67272634ec9234dc999ba1f4479b8ae7127a40443e689d5217e370c80a8ad30f9646045258dbd204a117c22e90df1e3255143ea850f16c237249d592c9283251947258b2528f24fdca968f192a8a1f343ea918108be11747f587cb0a1e51943e987cf19ee42daa96c9c3201254b49d78b3927a1460678c95450faa143c2b385569e6b1f548a893ba9fd71f243ea8f192a8a143c2b3943499bb3c64aa28cdd1fd615cc3ea850f23913fae7f58cdd1e32551479a87d30f96528c859c46504961f3485987d5027a0e243d1903100960e8c287915106f646048968ef5190254147778d04a947159c8f250b38faa143c8594feb9e32551466e87c9206311642b387d50a1e15d42ad4cdd9e32551466e87d50f1e143c7898f709e6b1f5431a879f242d33763ea8f192a8a1f3c66e87d31e6a1f2c818850f2562117c22e94df12a6292c5b091c913861f546f587cf2a8a1e7c72595631e8e51e45748b391e0540c6125850f0ace40c49e191c9216636141878c5d21da0bfc789837f20323fac74b94a929460a549e34e979d2e4f9a79accdd0f9e1f5478c954525871f3402581ed074652c412585670f96) (q (ReplayFast.packedGroup 6 0x1f4a694c6431a5147ee6e991faa893329c7ca4c6b8712043c63590c89f5309ec7d452818faa1b742879292a0474b1c8114dcf842a3d646e75205a40a4e3472092810d965122940d281240a4e34a7892810faa1e84a5592a9240a4e34365893d2022283481a8e4116c240049a58f5714964734988916128361464a95951d1eea275459282970f0a1dfca8b89531d7e434480b91c9225a1f449d5856d0aee3d1417f804b244a4d9c9e187cb1386451470590091a822ebca9f94dd1d3e437c59c8eac9eaf1f5494091cd0f99400694093110fa554ae22c8f5b250154fea9f952aa95752ac9029001271952aea5587d4aa5754ac7ab4ebf8eaa1e9c36587330e5a174c75f915d23d53d5e7ab937ca9574a043d08b61269648149c686cb127a40445069035295639043e589c31b7e43448d587d3164a292c8e68519275636443e689d524ca4024a44941b1eea1e143bf912d272651cc2bb895322b214643658eed24721bd466951598fa24d9c7a2804b05fe48947059159175e42548a28d411d3e424c86f8b391d59457626a915ca3574a04902938d0c6a1e2c8d550958f4e2d3c84a9468a6971f543e49281089248149c6857508b24d2ca0d8f6b0efe45147515281a50239041778f550f9e48149c686cb0f961cfc9b787d104721f549f98f8303da012c17f911b0f3e4c247178e571dae4994a7292211ade52bc8e594f31cfa045496791ef1ba13e0e902938d0e7e1b2c3ea93f31f0639043e484590f3e4c249a58f751c5e395c76a8f7124ca53943a485e10bb2177c3bf92a30912451424685650d6635e478e4e578e7e1cca940c7d3240a4e3439f86cb27e6428494087d4aa2f24f4a8b50b1a162469a7aad205271a1b2c7aa87cca40b4d8c3ea919b0fa6390436e879f0a1e49942b393c3240a16ec73252058fa2489496d87c8a16b42d490252898fa21ad494450958cca4252902d10d24164baa9a1d45526853ab675687d5240a4fd472b90b5241635cc81b900b1ac640347e693b31caa2d049c4938b15d21cfc94c52eba5d646e48058fcd1c854cf659c933ca1bf1f344ea90df1b7134f669e8d431bc93f4e7e987d49f9b2f147e6520595ba4812805cbcd20154cf699e902c9caf395c8165529a33a155a962d2c50fa944c61079130a127424ca9450238d96408a8f5d1eb2a3d3dd67ba87d4a89b51343ea535ba6b61f526d5cdab0fa1313e6248c4ea127545c8494de59bca1a7c34e50eb841243aa763cec71a9139067208cab0ace36f43e887d529c2502c93192af1c46117472554e19956538497a8dbd0fa2390498093a8a8df1f44a0587d50b763934789946f24e23dc493a92730b3a1e0c7918e1f0d6238da938c5670aae117493853018f9a1f54980879f0ace16ec9b687cb1be639eca9b925128ee496a720ce411b7a32ac89e8d7e9c8335fc72094610fa939063e587d51b7a1f446bf8cab2816538497a8e41230a388c76b4e418fa2502c720838925ea0c3c3ea879f0ec61b7473d8de109a643ba6bfc7d51956159c6de87d10f3e35fc3e98e5d233e44fc22e8deb21a935fe3e58dbd0fa216ec65587cd29c24bd46de856727521f44980879f1afe4e749288df727f60e243e6813d0fa21d5436e8e2522ee0dcc1bd8fb3203235b49da8de9268e3ca26fbc7cd027a1f4408f8df71e5616ec98f8c5d0f9135fe9d48d7f04a6538412a8ece9aff32ac3e693fb1b7a1f442d18cab0ace1b743aa8e111afe11942dd8d0f0e6d317618787cd073a1f4462e83890eaa363c7c68f2b1aae4cc29d4c7cf275247343ea53a99b7a1f449808dbd19561f3c3e694e127524bd48f284650f9604f462651e58f9e32ac2b391e4989b1f343e887d50f4616ec72692fd0eaa1e0c8e48c4d20ea3eca931c4c329b544e678991389f1b1f340b68f8c9aaf355c9314dbd9b7a1f5431a8cab0ace538497a921122a2155a6decdbd1956538494792f52562117c22e8e7ea51f1f2ca7087cd19564a3c6de906d00964bd42b3925123ce1f5473d86dd1aa2456496d8f5324da323a836c7c929c232ac2b392f5286949460f6925120d94a3e6de8cab251e1f3a6dec7d51956538497a8dbd28662d84525856720624abca6f845d08be1f244a98e81275a1f2a740c79f1c9637ac7409479279e4fc43e791c915d21f2c4e18f4716723c0a9d6c7d31b7a0c3c1c49031275a538497a91c91b0a1f5475287cf195643b4a6f87c905fe159c957845f08ca0f3c1e894331e260dfc80c879f1cf6499463294db20be3aa408893212a0131963e48c651d2e31846488f92a75b32ac3ea87d3275a4c0a818d0310faa32ac9619316a0631f2c65587cf20621f243e990b3294550ce65594e125ea50ca6ded2b5195554a6a9490df0f9532ae65594e125ea520a655d38d195650ec3e84cab8faa32ac8e687d519561e8c49e9011141a52ac5698a4b1b7a2d8481a938d29c24bd43e689d5217e285486893ab2446338457492c929de2ebc366911b27761f4c5928e5722920bfc02587cb21be508412583a31f8a46a409e8fad18f242341e88a211dfe28ac956958713863bf491a9111165a372cabe903f07124ee49b084591a2a414c830941298f31f343e5914905fe4e3488d87d329c2092c72c8c79015654d2a10c7d50d9a1e8c39f930925fa50849f98d972a3e1cbc26a8d870de24c143845149995645243e454ef95a6) (ReplayFast.packedGroup 6 0x446c9c64c5598aa314c3e480a31bb946ee8dd9380a9f31f2c01994f8a9131f2c09f8c6ba71a1f2c0ee8c6aa43314642b985549bd71f546f592189c5f38bc3ea4ee582fa3b9268fcd1f0fa93d2e0e180771e95347e68f94892802409c3cf94012236347c7b95027a04e1f42a44c7cf0f46522428c8fd90f9a15cc2aa904508da35a2813d027224a3fa27b9d4831ee64a027f4d13f25895006a008fe9088e14647ec87cd208a3632a00d4010fa6490c0ee807b24921f3a68fc6430fa93fa67f487d30faa347c29185211c1a51643e44fe99a3e490c8d987d49a3f3f643e68e0d0f9215e423585549c1b1f547ec87cd1c1a520c68f82cd05a60b0c3ea86432486028c97a850f0a42148c0ee8fe91d2a3b1468f82c305a60b3492187d50146190c97a850f0a42148c7f48e950faa490c03d87d3236a4ba2762cfbb1d8a352465f9255281d3a560ee8e9501be447493f810308c63d3c01686a51a8a1a746a986b926764222974c7d50a46148428792f5197e490c0ee86431fb21f3423186a325d21f4494091af077a46c46a492ed2432447c6ac8deb0b1e49126ffc10f2499347e68f87cf0faa190c6ff92430f3e46b43e8910329064bd48fd8f73250147ee766919723f54a06921850f03ba148c29092f5197e46cca1e87d3235f5164a874d1f8faa14647ec87cd0ae6347c34c85549a3f1f54321943f0f4619cc68f8fd90f9a146437591af250137fe3ea8dff04961f4432182bf24860b3c75e8e349bff092c3e88fd90f9a37fc3b1909d1a121f54a7592891fda42bc2678e0ea13b1f5484e87c905920b647ec87cd049639c4795948f248637fc73a80e101be1f442d192890ec6471c3cf8d291ab23524716864304a60b3c12a92431d9e3fa465f904b232245ea716c7cf1c5a3474aad4feda5ea0b6416792431fda412c80387cf0a321f5284ec24b1fb242743e64fd98faa3f643e785190c863b5a7eccfd923ea1f527ecd0ff24863f6470a810f249a0ef43e986311d353f667ec924326d61f441d187c92a1e028c7e2804b03da5344a5e536ba48643fc235810f249a4dac3e9540fa81e1f5270ad24321fe077465f810f07123854a1e52439c824f0c9c687d50d9a1e7c3219243223653c47cd8fa71eee31cc3e987cf25ea0ef4a74929d22464a841d1824105fe3f148d4804b03da09dca5e52a18f921ae4950529d8faa448c3e852438f9a490c9c64cbf997e4a74a97938c997f33541de83b90fa618c474d4f738dba535266ac389021e3354864529da71a1b8c7ac87d502fe1e7c321929d2a2954bea9791069e973d2c0c983bd25ea3dca92ad255197e4c62910c6430fa9503e321940ea28f4f0c8a3543f8faa1e8ca4451978faa4644a074ddd9bba01048cb4f778faa193c2918f76aa5354a43e685730a324722a94d0ff2a5250fc91086dd1ea550fea1f8519193615cc2318554993743fca94920500f61f2c0ee810919363d6c3e4804b225a363a64dd0ff19360ee40c950ffa1fe4f0aa94d43f0a3254a403d943f1eb61f2428c87a319a2461c1de86431ee554a67cd938ca30f012c28c91872a5215cc2aa5529aa525332668d43f0c861e8c28c943f08da11bc6b48f76a87f3d6c3e482ff287e1194668824b2ad614647ad87c919a236043258ed6aad739049c691cb2ad533461dc92051eb61f2428c87a319a21b4c93292d5238e4c32668cf5b12a6334490290ff141a40d480a922d00f60bcca1f84650f920bfc5b0804b0a324aa462b8c530f462e7c9ca810d27922b4c82692d5214a48fc36e950d0f96270c6508ca9032649346da8c9b03aa074c76f8a2121a2292c59290552146407c9d592ad24465114aa0946113aa327c9fc90c524da368c63b8d8503e64b8c8fc8fd728aa4d0c072933d1b963304886920b06424bac85594929983315c6298cc106563364a11504d8c9645829e4c2ff2792192c8b0543f8a3250fc7ad904d192a15cc2aa4c95aa52471c90290ff00f61f24025810d077232840c98c9b193e4cfc9364c9fa40a43fc0868ca1193e32548c994a12442389a826d43f240a3d6c3e492d50c964582a1fcf5b0f92012c28c83a3049650fc7ad87c905fe092c1d1804b0a321e8c826851920de4e34ab591cb279e523477a87cb25fe05a41c68f90a87f390496a8295052650fc2aa91870ae63bd2826c24b05fe028c82692d52396454c9328da902021b8c8b34f5b88b23d6a855d0ab18dd327e64f8ca4a50315cc2aa4eab8fa608347244ca5994a064a882c7cb07124412a4ac3b92929328e6518eaaa71b4e349e1d3c325021f4a9e1d3c308ca4d8c9028e4105de1f543cf8d7d254a1f249ce8387061e085491283d1079e117422f850f210a37aca1592651ef64b7c643905f1e423cb46fc8111067a0cd485394b50f9a00fc0f581731f39489695292250f914a9622c93c29afb390490287d50f3e4f0c23282411afa1f4422e845f1bd64a94a1591cb230a3fc43e693fb1c2235f43aa87d09c2335f43e885a31c214e763ea879f273948969b18e4105de1f54287920504824ca414b8ed6a7871f5428785670aad35f63ea8d7d25b61f226becd7d0faa143c2b3879f1c821b749b19265278648926bec7d523361f4a9fad0811ec94c1e99f9278aa87550c98393f499ff1f243e6840d19fe35f2a38d471216940460878f94a69f1b4c9a754ab8d72116c8e851fba3f6))) (q (q (ReplayFast.packedGroup 6 0x8247ac86f321614b3e6298e410fa248143e5938d1ee6379c3e982ef1d861f2417f8241259e4e347b98de71eea4e0481152cf9b5249948e594f3243202a49678dfb1c821f4c177920504824f0c10a810f2b0a373c9158cc725cd373e9028dcf1c8137ee76187c9240a37ec7204ec39d861f34902943b027a1f2aa1dd43b240a38741b9837b271a3904766944b0fa60bbc1208ec30f9a3f4c3e78fef077208541c387cb20d6043ca3187cb240a38741b98e41271a3b343e982ef04820ee410a83871d861f347e987cf00923f7465790e902d2549c16891c4a8c7518c6e98d531f7a321c6a4905729763e4498e543ba8761f4270ecec3271a3b3472092051c3a08ec3e68f731bce3dd422c83a30f9604f4a2592971a9a32bc984948b252a351a70ec7d1287750ec9c64c4f989e3872761c57908b24e348e48ec31fb2408a6fdc1411bf548c636e87d4a337466c3ea4fd388b23f4a74ace95246132be01680311c8146868d08eaea597314c03994fd062e0c54a9854a79bce481c90194d4a42f1d8c9038de7242e446c62994610f96077408783892496432466a8d41064a01cca5390e721024b2c6a98cb1195e4fa46f8920719f638bc76b4df19be2533a965c5bb223651843e58389240e379c90b810f064a314c925807303ba350466a90e7210232bc6588d53294e4324965949f0c06105c2fe8e2f1ef21552a4fc61b27d2168c3b194cf0af2527c68352cba40e379c90b8c53223651843b192cb18fe44fc20b8e2f240e3b5a63fc7c91fee31fc7d980a318aa1f243e581dd021e0e2488193072496432466a8325291201cc6a48d45194e32c47ca80b71d79533e3e480a31fee0b94a6780b7289235227e3c0772495486690c87ce9ef31f443b185a30ade481c7bc8fc7082e513c34286811fd23edc82294369ad349ac70292d90f9d53f67d390a129fa3e9c6b48fd91dad492e08781dd2496463a6a0c0771a8153f6a3087cd21fe2834a7e915f1f4e4814a138d2b0e7e2e7c86787cb1b82416ca7c8baf03ba043c8688ad3203e4c4473287cf14462ba473c924d21462c8ca18936725924b1c5b092ad2a8651843e690ff1f4e481459c8f41240e379ca388f4b272943163e88d45218a3dfc6568cb31b4a5132963cfa71a7a11bc96254278b924b147d354f9a40a1d0ca7c4ca39946509a924c1dd021e067a867d0cf0f9643fc9c681dd24924bd4963907322e2481c1de8e9aa58f433c9c690ff0f96492497a92071d364b1c1de949aa58f433c9c690ff0f9649247028fd925ea4e0496387cf25b2481c74d8d2b1bb60ef486b8d4d20f9492686792071dad433e3e590ff271a077408787d31f4e01ec8679249077204f41c49073061e4414a4a819325ea1f3c1928c8d28b245548959265261e3634391872b2736120ca2e50d7a71a1d0c86b94f91d713c4e3e5813d18d541ce839938ca4eb49ac8e490ff0f9a15ec93592750fa216ec9e192b11e26393423a847b24e63dc4a3791251e46387c3588fb91c6234d27d3cfa70f9534d669a87d09f4f3e9c90287d300f607748dd810f23660bcc7558e4904263f94901930a9fcb1f3c9248ecf21fe47043e68eaf1fca11940518f310f914c2e3e9920523664c2c3e9920523663eec8138fbb240a1f4c7d391b30e8654a4902923f0e5d54a63e485750aa9409e81385750aa9409e3e480a3204d4c2e2b991c89f7748143e98fa708ca11643e49027247e1d0c39750278f9a409c3e98fa7240a3924109807b2256077408783b921fe064c64682f30f9248fc7dd930b1a920caca94942f0eaa1f42813d2050fa63e9c81387cf05e646ec0ee807b256a41fa813c73f204e4fcc7f085c3240a1f4c7d3923f274e1f228ddd2050fa63e9c8dd84631a7946ee7248213240a0bcc0168c49188e31140ee807b236646eca4187c921161f447cc87cd239a44e492f51bba40a077403d91bb0f9251cc96d87d4a8e751cc92f4fa79e161f4c90291b31dad3f962b38fbb1fc9520e22c8f991e621f327ccc13b1f314ab652592aca60f4c1c96c4d3d9a7a4e34a418fa7244239b4a00921b1a7e480c69e93631bce5354a4192f5271a3c1c3e894ab26b647443e587c91fe21adc68f918f0146384c84380b10f9a411ca404fa78fa646cc3e54d3d9cda500490d92030f96347c39f872e9e0f1f2c2e78d1f1e0d35060e181929de31b2c7784d3f9a7e350469e5139a2721f52a94d5290fa95006a008fa69e273c4c3ea52afa55e1f52726ce4d0fa9344e20a87cd0ec615e46898de7240e168ca4f85bd273d4fa623193e89d2b3c2c8b054fd8f9a43fca7e515f8f9a43fc506915e98ab31543ea5219a4321f527f4cfe90fa951663d187d4a69f4d3c3ea51ffa3fe1f52a30d4610fa94c2698487d4a52b4a543ea5473a8e61f529a2d3450fa9399673287d4a39b47343ea51b3a3661f52a27d44f0fa9452e8a587d4a30b46143ea4ec39d861f52848d0910fa93b8e77187d49e0f3c1c3ea531da63a1f52896d12d0fa93f867f087d4a90352043ea54dba9b61f52706c6350fa94cd699a87d4a48718d43ea513fa27e1f52997d32f0fa936966d287d4a397472c3ea4f239e461f526c6c6e90fa94a0632387d4a24b1e0c3ea4d698c7e1f52822c7870fa93f6629187d49ee71b343ea50278da61f52a00c6e70fa94e0629087d4a86f1f54291863f286d37767ac8cd498a7) (ReplayFast.packedGroup 6 0x468c8408ca31962354c6aa8f3319b64b147a690da9b4f54543e692791b4e15e42aa926b0f9637fc3e9927908ce5192935d26b24f254543e685790aaa11a42339229286a3dc4a15852b29b554563e594fd2a2a1f4c88d91cd21fe54543e992311a824814a8a87d32462418c87f92071bce53549ec8f129a83481c6a05515a1fe37fa9ecd2050dc64f64a8a8f589f4f3e9c8cd94fc9f4f1f4c7d38f0b240a34f412582f325ae0dfc1bd8d8105260ee48834f0b9a7a48146c08f0b05260a5476b92f5232e1f2a76bcd3d240a36047858ed6a32f48148cb918aa337481490382ff24f2446c6f38ed71d36480c8cd90a11eea1f2c97a83bd258a440c1c4810f03ba35a4a4d8f59219233547e3948921ce328c68983770082431293cd4fd24f236148e491cd1a7a48143e482ff0146092ca4e8e591b020a541498ec124f220140f8950f25ea49ac03d83b91dca3abc0d082131e7e48141e7824b0f920bfc8fe8fa322d20da41bc832c9e7f3cfc7ac81071f620da4192549da4f252746c291569dcb473490287c905fe3b940cc8d45016a47f28abd157270247228abd1cd240a1f2c1c487d3021e11e422f845d22ae452c6a983bd2782492c3ff807301724fd2a4ed49d0ace4abaa4ed1cd240a1f2417f80a324f21f2c1c487d3021e527490291cd1d821f4c93c8d850f921f2c08781f103d24ae47709205239a49e46c287c90f960e2488188050146543c15e80bf017603047b2813f267e53ec9768fa51ec53b8690386a907120bfc05183791dc24cfca7d93071dc635243448cd51f520ef49bb8eb306aa5582a4ed49d1cb63cac9e986a9220a02e492591b1240a47343e481ed0f9a361405193071bbd4ae669e9205239a1f4c90386a90f960e24087824b01464b5c95c80bb24ae3b842ac856723120ef49bb8eb3199a45549784ec19a7a473490287c901460bfc1258ec11f464d146c082931e7e3c2c76791970f954d1693c8d850fa6481c7709344a32f465c9024ec19a7a48143e480a305fe092c1bf8e5922361f4a770d205090211e42ac4fa3a39a48143e482ff0146011c72d80b31f4549e63e594fd24f23b841dc919b0fa53b868e68d3d240a1f2417f824b220649e4770926b1d8248143e482ff0496440c93c8ee10d5249ac903914323421b8c9494ec18fa63b046c092b11eb23c2c8a1847b23434734902810f03ba1f2417f80a319aa468c8d091c121f61f52770d1cd1a7a48143e480a302fe05f40c48f591e7e1f4c3548ee12122468a93ccdff0fa649e497a92071dad49e68e692051bfe1f4c3e480a324f2440c6a4911b1bba37fc3e98de7240e480ca6a4ddda93637726a4d1cd240a37fc3e986a90f92077417f80a32a1e46846a492ed287a54246bc83bd202238348908ca7268a4bc2883d1cd240a1f2c03d910718d63b3c0e192489bff48146ff91cc9f8f473490290ff0f963f1c7894fa99f5248127b1cf591a8a3d8c7de51cda40a47343e587cd21fe07743e794fd027a441405f80b90712043c9e993491a7a4d9470285750f924584988941b1e160ef473b8e3f0326335ca4b4e058f9e38148e451cda39a1f3a808d2050f9607741c49010a347043c8d14c45a40a31146238c492a613506902810f03ba4b646a092f5267134f62318d3ca40b1f2c9028d1f06fe390476187c927864f3c3e68c530fa60bbc120938d1ee6379c99187cf1c0a3444932912d1f6a4e343aa934e9f6b1f447da950505fe11948c68ecb23dd4c8e9e787cd1c823b0c3e49323240a347c1bf837b06e60f441e78c530fa60bbc76081ed20f252ec7808d451ba60824832922b197235248ba82af290a48ec6b683491c7a47fc3e84d1f9c82481476187c9279e1f3462987d305de09043e5838d1a3e4c8c9948dd329e20c7487954f18f96481472082411a3e53c43e887551d861f249c68f731bce314c3e982ef26523c2c639932f0dda4cd476b54f1a79e481476187c929e21f3ca588c530fa639041208c4ea9e33b0c3e482ff18a61f4c720938d29e23a529e7d205279e347c3e553cf98a61f4c76187c9279e1f3c7608e41259e481493b8d53228e314c9e787cf240a39041208ef11d861f243e982ef1aa64b3ca2d90070f95451e8a3811f0f964c8c909907aa4ef4e347b98de71eea49dc96f938121714b7e76187c924ee1d8c8e492df05fe451c2788ff6a5bf481472082411de23b0c3e48c530fa60bbc9c68f731bce4b7c9e787cf1d824b3ca7982e50aae02ac8ce87cb24260e348038f5f226243ac1049147190e41ac76353cf9c0a4f3a93bd2771c0a15cc8e452779c82314c3e99205259e1f448758ec30f920bfc1cd92771db23bc41778241271a3dcc6f387cf1d823abc7699205259e1f3c80387ca9da7516c769929125ea5312778cc530fa63bc462987d3287e451c6fd87ca9de31f446fd87caa98b3b0c3e48347298937ee96792051bf6374c80391cd0f9d50fe62987d3259e390476187c9271a1f2c991943f1de2374aa1fd20518a61f4c14982951e163b0c3e4938d1ee63904991943f242641ec3e752cfa59e461497e8fd9234e4a0485c51a7a59e168c9c692fd1bce3dcc8d38c730dda4cd297ecde7271a3dcc96785a3234e461497e8e7b0dda174c94d52cf9c82314c3e982ef1d861f243e882ff240a09049c68f731bce1f2c6fd92cf25ea36a49328f71239653cc90c80a91d9e)) (q (ReplayFast.packedGroup 3 0x48146ff87cb294e3f1c965924a9bff54543e98dff0f955456a8a9274a8c31f44a8ad1cd240a54543e694610f9649ac6228fd9062a3d647678e9b29353f667ec8da71d371f2c9358dff1d361f4a6d3d1cd240a1f2c9358dff0fa6446ca8a87cd28c20f446d392f525b2043c0ee93650712066ca4d921718d6432466a91a31eba42041b88ca3195a4adc6d54e9ba40e0ef474d4fd99b4e3f643e5926b1bfe1f4c93c95150f9a15e4921875727020ef47d38de7289a37ac2348f4d1d4e33fc86e5381a39a4814a8a87cd28c2092c3e5875724d637fc3e992431b4e4bd496c93811fb2043c0ee92792936408c63590c919aa) (ReplayFast.packedGroup 1 0x14fd223637faa7ed4fd294e1f343e59461239a37fca8a9205240e379c901937129aa485ca4d8315062e54c2a53d1cd2a2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000802000080014002000000000040020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000802000080014002000000000040020084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000802000080014002000000000040020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 114, 157, 170, 172, 187, 205, 215, 231, 235, 250] 0x400088000802000080014002000000000040020084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)

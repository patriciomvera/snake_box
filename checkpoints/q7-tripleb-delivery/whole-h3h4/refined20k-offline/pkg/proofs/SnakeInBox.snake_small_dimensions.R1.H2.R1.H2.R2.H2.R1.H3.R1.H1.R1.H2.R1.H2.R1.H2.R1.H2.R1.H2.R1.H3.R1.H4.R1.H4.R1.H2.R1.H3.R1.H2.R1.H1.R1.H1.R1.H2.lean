import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c678cb)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce1dc37867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee15c1b817)) (.fork (leaf 0x10e1a1) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5d03a)) (.fork (leaf 0x17e2844f88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x12622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3345686d)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1021842e859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43d875) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb5d64234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b472865)) (.fork (leaf 0x13623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc658523e)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394568a5)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1a432845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4781f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc2d7e23c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x105145) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043e879) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb9d6c236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61bc35863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x1a22c448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc9d8c240)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437869) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe3dc037e)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0xe21a433865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122814)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3446784f)) (.fork (leaf 0xca18c22825) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x7506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23344684d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3783f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb7d68236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722d41c835)) (.fork (leaf 0x15229c52889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc7d8830e)) (leaf 0x3703005c8b61682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422644a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11a804)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x123816)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4581300)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x108159) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x87)) (.fork (leaf 0x14227c4d897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbcd722e2)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35462895)) (.fork (leaf 0xe21b435865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16625c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12589a)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c434831) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1288a0)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c629451883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xced96242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3446784f)) (.fork (leaf 0xea19431845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x6704e)) (.fork (leaf 0x17e2844f81f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbfd782ee)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1da1b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6d66234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de2bc3782f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15222414809)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x19623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc758723e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 55, 87, 119] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x138840))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd259d338)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f2fc)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0x109145) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2644b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdfdb824c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x85)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbbd702de)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61ac3182b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12e25449883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd9dac248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394668c5)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x104151) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19431825) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11e80c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b43282d) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2c4568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12681c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xce19431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb8d6a236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x104169) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a473869)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0x120810)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374668cb)) (.fork (leaf 0x10aa13) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a432829) (leaf 0x106605262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd45a1246)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x15623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f80e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe0dba24c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1a432863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x5602c)) (.fork (leaf 0x1be2844f897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x20220438841) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467851)) (.fork (leaf 0x1ce1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce38c53867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe65c5250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0x10815d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x14e29451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1a432863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x6604c)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1df)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b1360)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346288d)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6565234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c578a7)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12789e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb255d2b8)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1a432825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f23c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0x107145) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba56d236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd95ab248)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c66891)) (.fork (leaf 0xde1a433827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xca58d240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c437831) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba354668c5)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe45c124e)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234466851)) (.fork (leaf 0xf21a433865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x122894)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ca19431845) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x79072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21b43284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb8569236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124898)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc8589310)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17a2ec5a8b3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4561234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21a432849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x123896)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1b432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be344678c7)) (.fork (leaf 0xda1a432863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x4f01e)) (.fork (leaf 0x17e2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438861) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdb5af24a)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234467891)) (.fork (leaf 0x1ce1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c428831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe5dc4250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xc217c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c234466851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x6a054)) (.fork (leaf 0x1be2844f81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x2023846f8a1)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc05792f0)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdcdb2362)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da374688cd)) (.fork (leaf 0x10218428821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11b806)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a473869)) (.fork (leaf 0x14224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ca31452865)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758730c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434859) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb355f2bc)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140850))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xea1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc3d802fe)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b45282d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144681286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a895)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12581a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434851) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8c5)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x128820)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b875) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd159b244)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1b434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4b81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce394718a3)) (.fork (leaf 0x15224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdedb624c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f841) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb956b236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235469895)) (.fork (leaf 0xf61b43582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c64869)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c2344678cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120890)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0x10a16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe3dc024e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021842f85d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c728a9)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239452865)) (.fork (leaf 0x19623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f88e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe0dba372)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219431845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x5702e)) (.fork (leaf 0x14227c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x20220430841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11d80a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb035e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1ce19c31827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc161858305056d0c3e18b830e889328244f6444782d209a2222ca3f0d421c120efc1df147d110600489c7143228c221ec86315f6219a21dc9f31495109e4aa895705711096439886d0579108e50d8a4a8843236c210429f853e2304210c8df05790c3e18782b6883f1a844ab8688883328fc3878ae30e11104609081230575101e554875a87fb09a454c8264853f291c45e829f11810f9e1b0836705750f7e7678ede866b0cd469743db866a34b21dec3351a550ede19a8d28876b0cd469342fd85fa31121d9c2fd18850ebe17e8c40875b0bf461f43ab85fa30f217fc2ff186d0ea617f8c34874f0bfc61943a185fe30c21cfc2ff185d0c0e1818c18872f0c0c60b4395860630521c6c30318250e2e1818c1086f3002c6044377868a2eca1bac34517610dce1a28bae86e30d145d6436f83ea2e42196c32d17010db61968b7e86630cc45b9434986622dc2180cb6306920c045aa436b86922d42175ca3705d505d651b8174812f28cc04b406d946e01b21aeca1b0fda262a1adca3b0156105c0894359947e1c3c56a870c86af0e4415b4355822e28ea1a3cd411a861fba19acd23000234920edc1db147d00ae51d81130056046201cca43067200e41a0432997122e2c190c5cf148d0c0e60682e3181d0bfe6158c2d02e71a9c0b98a3e85fb30e41778c3a85f7180452042f997f22fdc5448bcc82132f840828be28017002c5f98be117c607dc0058319068a2fcc0848ba317662f14005834503ea2fcc0848bf517b22f6c5e68bc117620d545d041f7976e2a1c5dc410997c62f845cc8a7f1735002e1ab8109068a2ed418c8ba7066a2e5c1968b8703ee0bec17e82ff06060be40058edd1db62c5a005c00b16490be617c8b3286070c8459e42ff86062d2a17ec2ff16b50bee17d8b6a83ef0ca45bc4109868a0c640fa832d06622f245e58bb717722ecc5d18ba517322e6c5c98b8116e6042418082fd16a62d545a78b4303ee2d02084cb6316ba2d7c084834686af0d1418c81f517ba2f7c5e68353178a2ecc5d2835597222e2453c8b8a86a72f345db8a8517710d261a48b3f05822d021a4c2fd16850d1e3248a3a868b2ea41748baa863307d419a8b9483eb0d141a3831906020bf45b28b6716be2d4c5aa8b4f168607d45a0434786622dd21a2c32d17050cd619a833106522dda19ac32d17090cc65b6800316dd0cb65bd82dd16f90ca617d831916d10bee17f82fb16b10bfe18182ff16910c0e190830316750c8619083291db63b6458a432980162c8a190c2f916610c6617d830116ad0bee17f82fb168d0bfe18182ff16710c0e18183191db23b5c589431980162c82181c2f9165d0c0617d82fd16890bee17f82fb166d0bfe17f83011dae3b54588430180162c7a17fc2f916590bf617d8b3505fa0bfc7698ed116190bfe0058b1a85fb0be459442fb85f60bf476a8ed3161d0bf60058b1c85f72cac17cca37164d002e5198b1880130024564800a85ef0024563800a85eb0024562800a85e70024561800a85e3002455f800a800f0024556800a800b0014533800685df0014532800685d3001453180068007001453080068003000452f800285c7000452e800285bb000452d80028583000452c8002857b28e451a8a52857728dc5198a50857328d451c8a4e856f28cc51b8a4c856b276c00542b193b2002a157c805000d0a7e3ff8006853b1fec003429b8fee001a144c7bb00150a1635a800684ff1ab4003426b8d56001a12ec685000509662f2800684af178c00342558b72000a129c5b5000509362d88006848f16bc00342458b5a001a113c5ab000d08962d480068447169c003421d8b46001a10cc5a1000d08062cf800683ff15a400141fd8ac6000a0fdc55d000507de2ad800283eb156400141f3800e155c00241dd800e155400241d5800e154c00241cf800e154400241cd800e153c00241cb800e153400241c98006152c00041c18006152400041b98006151c00041a98006151400041a78006150c00041a5801214fc00541a3801214f40054189801214e40054187801214dc0054185801214d40054183801214cc0054181801214c4005417f801214bc005417d801214ac005417b8a5200220bcc5270011054e2908008829b145c004414b8a2a00220a2c5130011050e28880088253143c004411189e60022086c4f10011042e211800881f3108400440f7883e0022076c3010009039e17f800481cb0bf400240e385f6001206fc2f90009036617b800481af0bd400240d585e60012060c2f1000902fe1778004817b0af400040bb8572000205cc2b7000102de15a8000816b062400240b3830e0012058c185000902be0c08004811705fc002408982fa0012043c17b000902160bc80048107053400040818182001203fc0bf000901f605e800480f702ec00240798172001203bc0b7000901d605a800480e702cc002406b81620012034c0af0009015e042800480ab020c002404b8102001201cc07f000900de03e8004806701ec002402f80f20012016c077000900ae03a8004805301cc0024027805a0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd061a08a42867f0cfc521433b8676290a17bc2f7145d1a664f78a4a8d2b27cc5254691801228c2347c9eb14951a2e3bf8a408d0f27d4525465d93e2292a32cc9ed1495045608a8a3a8227044c51d46578cb228ea329c2dd0b7d191e32e8a3a872b194c51d43738cae28ea198c77b148107de3bb8a408093012451e40cb872a032c60082f917ee2fe4601866917c62f9c5e88331176e0bec5dc40cb8c8e0dcc5f18be103ee0dcc5f0864701960cc45e98bbb06e2174c194836d069217e41b58b4d14da2d3a0fbcbcd17a207dc19840cb976e032c5dc468594821de4574877c835b06b451e431b86360c8c15b4683949628743a5859c8d03034c06882b68cff1e342e686308cdb28fc0cd816d03b519ae51f816903d2079204bc321012d196e51d82a700be044a32ac433056d046608c8a3a8ad70b0440785950ad5194647288ed14ad19365248abb096d17e62fc8b6086e70dcc5f545358a6a3a92324c5351d45191e1b98bec86530ca45c645d38ba62e7231ec1f10e5628fa31dc195032e0d5a02bca43008a015c19d457f84e209bc52182bb059215fc1a0463981560a9c12f46238e0e28fa310c8311485186e1198a93046d18663ed88c48c27365c1b48d988c2333343b18cce8c1337a44708dea8c0300ac15d45fd94860ce406c833a8bc31ca410782bd000a0aea2cdcd09055a341a1bcccdb19ba33346678cc1155632e21bacd9710ea36621b7c8e714ad0cf619e8a4286ab1eac3bb43538c161dda1a2ca43068229ac19e406780ce166c51d41e383c628fa18cc8dd11b2295a181c2c9091a11b217fc0ab0a12097a17ec9f11126291a156ca4105fa0ab43d78a3e85fb1ecc51d41f58bc2194a08eca3f0d4a1512084c2c10ad5040e51d835514fa0472005c5fd0c020bf417f832d18520c0c1ba836f001607d418c834518122fdc6058bb706a6040c5dc8bf90c222e2a081cb91174a04245dc8bb717f22fdc5cc8b9b020618e451d410997662e845d88bc717b204245f7436f86de2f041bc82f917a90dd61bc82f906ea2f645f8800b181518060cc8c528bfb319462b439783323142196c3970bfa0dcc5f8832d06ea2f6a2fecc0706e62fac5f08be3180a2fe45458bf686e70cb45eb8bd506a60cc61808bbc865b0c041b78bc286030dcc2fe8601065a0cc42fc83008c030ca45c745fd8ba62e7a2fcc5f914762d742cd8b5e8bf32d740338b5e8bdb34540038d168bd7353c0028d508bd335742f48d5d062a357a2f4ca431022357a2f3c5e71476386c20d8e188bcf386449f8e1a8bcb39dc2628e788a6b14d452545e39d7e0bdc76043779d8e0024764437586de2f1c1bb85d306322e8a1b7c3750bc60ca41b745e38ba62e820cccc47147a31240cc8a48851b33341468cce8ba72e640568b9a8ba32fdc5fc86790ce60af22e7cd911b4a369c6cb8d991b162af46c0404f8b0228cc02745c9857a171617482ba8b830b8418d82be8b7b292c44c857a8b77000418685ba8b7321dc2dc45bb858a0afa24fce5b093e39722dcc87b057916de44f85c70b7d16d631d8630870f0e1c43a8a428b63172c16e889f0ba212ba2d7ca3f0e1216a412682bc8b5b291c2d58b05118516ae45d8a468b5328fc2a2826b0e11169e1c4837f057516962aa85a381460aea2d0cde91bd623bc523459f841e06aa2ceca4b13d62c144f94357871e0d5a06ac3b901aa0efa2ccca3b0cae09642c1c663057915fe521826d04de09cc15d837b097629522bec213042a0ada2bdca05129627d22bbc299147915d61fc83fb0c6515c651e8191147a05740f481b28ad309bc0ae82368acf04040238a3c8acb05bc12f44bb948612ec1be83408ac708540464561819228ea033c59d00ce28fa263c4c3086211a2247c48d091e0aea25ec4bd098e29522afca470fb6241444c8a050ab1157652388c115ee230a12cca3b0cae0964329455b87ce0cea2acc8bd148d155e13782668aab097c13280890aa709c415d4551939615122a7ce5b134239722a6c4210776152e47588f1057915263918a568a8f08c453b8234898b131452445458e0a28fa2a1c2ef091e057c103818a8a830b7c1e783ba84fb333413e8cce8a7f19ec33e8a568a7b021c15d444f9156113a29dc813057100d601a8a3c8a7313944ca45379d4e142c75445359d3e3a845058a468a47136c291453394821e9c3a5877c83c32a540f045318be61df2297c9a31352295a296c45f13d5143e49a850e8a57320c64c4529999a09d46674527927a295a292c9331201148e173835e8a432b4c32e411b823628ea28cc8c5148d145e3f689cb08a511ae213846a8a2b13fc11a4513894a2952288c98f15f6264a287c7b7146113ee74582f31d1913e672d8e5d135e26c415e44f7823a28ea08bca3b14f6045a27acdbb1ba113ce71282f11c4d13c675584f085db13b417642f585ea3ad2278c2f51d65139e4cd899914ad139650c8a1514ad133e50c87b11461132e4c68b0b132112be2f785be89331cf43444497947e138c0ef44959cb6124472e4493948620bc57f882c85eb3abc17a8eb088f71a944c5446b93160a744c944658ea61d4415c445f914e229415c41e583ca28fa22dc86f10e2295a22bc62d15b618aa13ccccd04f2333a229c86115fe217a14fc29f148d1146213835c889f22a415c444d8e96292a225c2f50a310c2e21a835d1495) (ReplayFast.packedGroup 6 0x1aea3ccc26f02d207823cac6c70d8a0ae23c9c195056d1e4642f8863053616ba369c391019a1b4a0c6c157031a1aaa19fc33b155e0cfa3c5c2710146098a3c3c94d129e0ae23c1c7d10d791dd64a687748f03142c347477f856e15f40a7477d933a267c15e477b832228f23bcc2ad0d751dde51e81ed008a06ba0f0c267150209a20efca3f03c2077a3bac7d30b851956218865485530a841548a548ee300ec067818f0d4d1db60af81b28327064c0fb476b947a13440b181ab153606b23b4c1e903da0aea369c0a901221b4a3b1c2990a651d8651e804503da1a6a3adc6030ca51d5e48c8a46864b0c9419382b68e9b25444a982b885970b2c3ee8a428e8f37dc6ee87459b7e3722163c2c70e87291c48285588ddf2904363860f03ed1bb62608309096d1bae71f8e4e876f38d470883b68dd337b46ff46e79b8a377a372cdc51bb11b8e6ce8db28dc30d1c6c346df9ae2361a2f4cd711b19166e2cd85e88dbb334c673469399a633b22f6c3ab197917ae6548cbc8bcb32a4661439f873e32620ccc19918e9178e62d8c748bc3066463745c998b631ba29ac3b50dde37ba1dac3b50dda376a1dac3b50dd6371a1dac3a10dd236d21d0c36d0bda367a1b6c3470bd636221a3c34706da0e841da8d38868f0d1c6b9436d8a3e0db43738cfe8a3f14343728ce88a1b13b43718cd489db0eac3708cbe87570eac36f8caa87570e7c36e8c9a873f0c141d58c84860b06641cf8c7083330e2c0cc8c5c8063003c00682c100c20c140184389871221e4440837f0b9112b639082070bc1126652086c70f56181c3bb441d8d8a253c17186a10d26126216ac41d05a901c620e807080a3107402842d389da0b4a037c4ed00dd0b4628682d08753147c256430186020ea21a4c30117ce0d242f28bfe87170c041c585e317d113ee27d85348df713ec37d46f78dee1bea39fce591cd11cf672b8e688e73396473347359cae399a399ce3b1c951cc671d8e488e5f38241ed472d9bce37ea392cde51bf51c6e6f38df88e3337946fc47179b76374a38acd931b511c4e6ca8da88e1f36546d5470d875e35f219accf306691c2e67a83348e13332c66f47079992337a382cccb19c11c066508cb48017002c64843b38016323a1d4cbe707150c061d48301177d0ea65dd8bd286ef3adc1bb43979d6e3aea065c0cb18f10dae0658c768017032c0058c7a865b0dac62f40cb8e020e5c1d983a901960cb4613470186d6318a37ec36b18c10dde75c837685eb3ab417a45359d3a14d237dce9b0a69192674c86488df33a5c32444fb9cea13ea37bce7309f517e673885f88bcf39bc2fc45d39cda174a1edce1707b50ef670a83bc89e7384c27985e71c3d13ce2798e2a8ddf375c376cdc30dd736c4374cd9b0bdb36142f5c3471add0ebe69f83ae875b34f41d643a79a760e9a2f4cd3707410d1e1da85e90bd634d41a38d448bd717ac6a945e98bd2358219acd0506690e36681838c86e334041b8459b99fa0db21dac6e7076a17b467d859b1a1517b62f68d188dcf3394372ccd10dc732ec370cca70dbf325c36ecc81075731b41cfc19918b10e2e5fe8348833317940cc83ab073e307c5fd838a8333066462545e597ca178e5dd8bce86532d3c19443df969a0ca21bbc3df06ee178c762437786ee3b321efc3df0bca178c76145e586ee3b2a27dc4fb1d12179473f44fb89f63a4a2fcc5f91d0e179473e45f989f63a422e9c5d31d0a179473d45d389f63a3a1edc3db0bce388a1edc4f31c5d0ef61de85e71c410ef62798e2c876f0edc2f38e1c876f13cc71443af875e0edc1a38d4c876f17ac6ad43af8bd235a21d6c3ad075e0d1c6a543af8bd635621d6c5e91acd0e9e1d383ad068e35221d6c5eb1aad0e9e2f48d6487430e841d383471a8d0e9e2f58d54874317a46b14335866a0e842cd8d12874317b4690438d87b60e342cd8d10871b17b468f4371877a0dc42cd8d0e86e317b468e436d876e0db42cd8d0c86db17b468d436b86d60ebc0658c23074d0dae0cc8c4e86930d241d683a1071a30821a4c19918990ca61b885d306520db41a4836b0bf11b6e74089cd1d05106e49f841b1475152646e88d90a92108217ec50305f914c615685308ac70b740528562829f0b8c0cd816d029d0dbe6f48deb0b420dba2e1c001102e1fa43e445c1948e172c47288c08b7f0b742e185be86a729043d58352818b00042e0408d85ba0314052808c8db30d4c52045b785ba16da2f7c2dd0bde16da36bca3d008a167a36ac2dd01520232369c2dd0ac515ee2bd8a4a8aaf05a42ab46d1801228c2287c0090a1d12be16e84ae861710ac18544cf8012133a240c4810906097a20fc2e3083d1b3e1df8ab50781013e0278a42836318bc56b863481b30364073846c835f28f40d78a8d03611b363db800913a224f45184117822e046a365c77b1481030e17480c28d871c2451f46c18e1628fa35fc70d147d1af600087c88d771df452046b98ef2290235bc8c3148d1ad645f8a46888324c4220417582e605d215fc001057d1ace4608a468b67000c2d946b185e22522357c83714851ab641a8a428d570b8c0a7442985e210a2354c2dd01190ce619c8a428d4f0b04018418b85de062a27ec2f309f906d60da8a3c8d4706bc51e41ab835628f234dc1b1147906ce0d98a3c896f12dc524468985c61a22159c0070565))) (q (ReplayFast.packedGroup 6 0x209c63444f79476046453984f6934301a40398232933737c44c9c8cf1c0213ca4c8c12f0cd228ea4c7c07b010208ca4c5c07700fa08ca3fcc021003e00642a987f8930f2fe45fb812f110e28ea4c2c5830cbd260e50782f693030cc457786b892ff0d346c043879b2e0e1c6cc43839b32365c1c1897986ea290a195cd9706ea0cac52149779b2e2af46cc46e98dd20eda4b9ca49099225ca29dc8150a7525ce25b88830d9228fa4b7ce3d1c81218e499859710c525a6520879f0f121aea4a8ca3b12660e524a7c933121224024a4ca3d036a29bc0d94811948207dc56e868a862b0c544088a4280f308bc03c8234928f330466b47dd8bce23243ee427d808207b40db427984fa09e452a47f988221fe22a9c26f0aa5188e51f869d1396188c57486c08ecb290415c84650c1a07da25fc4bf0ec925164a5877d13251d9e50d857a86030c043b382bc8acb14242b2494382ae06da289ce5b1cba127c289420d948613042ad42098412083452a4941814e1aa23f5c4a7057626bc3f540578bfa015c15d493f9192391249dca3d032a244a49ac78f13720bda498c5cb057924b6307860d057124a60898a83022914f60d980370a7924964ca8ae3131d248e05583be9243016c08b491f82ae28f248ec78d0b9a18b2489ca3d0992244a47ec8fd1481245600183cf0575244e02381ac8ab7290c184855a8fd7000c15e46bd8fd61af2487c92b0a2d099e1338a7b04c5242e14a822e9027204c3c14903855a1e94481490793960d72481c0ab04bd23fe15381da91fb1e9437748f9809600cc34d48f781560452476c8ed0056035415d48f59b0236846d188f386ea35b436f46058c0a1f12477ca1d0d1d23b651d812101420462474cc7d18fe081c10782ba91cb105c471c0ab0771160e330858291bb165c1b94125824a049c52a42ed80fa01dc11642eb85de0af2037c06f05da01b400882ea90a7244c48f8a5690a30b2c1d986bc8a33291c28c86b48e5f29042ff8684865b0f7c6358a3f147a315c413832d18e6321a36dc8510e5d0ede4298851076d174e36d85d289e7214427946fd87be1bf22cdc7f30b350d1e1ef87f306520d1c6c643a78fe60e9a286c3df0652143467643ad8fe60eb2386c7f30e190dae1ef836a91b70f7c196419986520f7c0cc40cb87be032a1b6c3df0fe60ca41b646e186520f7c3f986e08bdb0f7c19485ec89db0f7c19484ec876b0ca43f983df07690e8619483df0fe60e846d945e186520f7c2f0451f87be0ca428f48d386520f7c2868ce6873f0f7c194839e860b0f7c194830487170f7c194838a85f30f7c19482f887570f7c19483ab19851c0600587008def1b6c37b44fb8db613ea37dc6db0df517e636d85f88bcf1b6c2f3473390a61cca398c8530e610ef642883bc87b7214470583da919f214c71b48c990a638e2463c5f70bf60ae2462c91f05ed0b2e1658a46918705bc35548c1856e0d5c17283b8806f06b401b81b286ab0d5452048bf948e0ae445a87cf0ab122f62948cda8b3328ec0e7858b0b3122ee15e877d0fc6264245cc363085229523fdc7e90ff522de35a8af30d6522d644e889f057122ce50e882f940a20ba458ca3b01920462452c88901be0aea44dca3d008e0a543b543899b2e0e246cc403d948600f419f488d8b2e272c42f488987920f4452a488797f219a45fb43658a1205c4130436386c60d9452a48859256240204ac0950ab1220e52484c9032212da43fc09304e208da43bc163008e13440db486f8c26362c6b58d7490cf1b6c72a83490e7e1bec2f3884985ea1be4278884e8767202c40782b880170f7c1d9886718d2216c424800a90cf0dac005485b904e3152429ca491c6210d471943df9836059460e4329947a214c194858107bd214e52183df009a0ca23f9c7f3148d214670788351c19213e75e837690930cb406547c98f92291a423ca3d0076130c3b6c163035903e60f4876c81ef03e407b83be907f21942d48424853b0a744c9483d80c220e601d86a68ccb19943338a56906f15e4319451995ae14622edca3b057a16342cc44af8bb612ba41ac91d148d20ce01f86a6853b0a744c5483181660aea417c94b0d311d9625c8a548693398c73284951c9a3942180cccd0eca333a17cc30105f20d22416cd751b15209e63e81f118fd20866f483d51bd5207651e82bb0ed201043d945498a921ac452b481b947e1a744c982850d7d20267208e50900f28ec402c0ab02250b3652382cb14660b323f8ca3f023a1a943f8480398fa1ca463f4801994a32b23b3cccd0ece333a3ffcde90a9637aa3fec16308dd1fee3e786bc8ff3027c06147f790c62be443247f598fa1c8463f47f39a620b2c69947d589161f523f8c21d0d7d1f9e2cb8a3a8fcb1a2415c47e1857a10843f088d68ee337846fa406380c61dc23efc10d14a91f767228e531cc51f562448a548fa332b466047cd8b2e145a2b7c56f02111f2e2bc86630c651f2621082bd0fae1ada3e3ca470fb6284c2ac47c58bba194a3e1c50902e218e23e0c87f10fa295a066c0cd019e0ada3dfc9cd09c6217a3dec7d50b851eee52184c9008e0ce23dcc263152a09923dbc2b90f2a04223d9ca3d0d462a3c0da47b18d9207da2dac5c70b6a12ba3d7ca3f139604723ceca3d0992058c3ce819703591e7651e84c902c60b143c981ac8f3715cc08445778aee) (q (ReplayFast.packedGroup 6 0x219a371ca290dc50d1e55f8a8711920d1a286ca87157e143238bca290e2d13d651484f483332a1c0cc46e1950e2afc37045ed950e2afc2f644ed950e2afc27643b594522afc54388c90769178654385e08a3f2a1c55f851e91a72a1c55f88d2873f2a1c55f839e860b2a1c18242f9950e0be2295cabf0a550eae55f8a8707551c0655f870080172afc0058ca1196d0bd629b82f489e314dc2784af3945236da578cabf193d2bbe55f8c9c95cf28a46dc40e78a06196201cc3410072039c2a94ae5851e07ac0d94ad7922e160431647c7922e1f1a32bca430f1a19fc56b81b08a43148432b4ae385462952570c7ed13291a9e02986a6936b27bc4da4adb813e045256bc04d15ab20d419c415982b21aaa018c03f01a600c2568c03f14b12b3e151812b13b92b360b386aa8fbf11b43ef814588d2051423643a194860fe43dd436d957e28a4543836d0dc62b0c1d048498a6e1bec4244585947a05744a480b10469001e0038a5485070a0c52a456f8b0a15ba349c69306e12b2e0b98544959313440d64ac7947624cc46e415182a21aaa562ca4b11322762561cd8112ed2b06663837885ef18c456686348517292c34a82f709c90a1e145828705752afe6498217192922f665c8cc511792a4e022833a88e311c4549846c957b04d408a4ab98aa6186a55bc04b057529f6521891714f92ad66f88a60956712b420c4ab1808a156a557c40f14751f766fa87dc955b24fc7294aab902e206415c4aa9809a0ce23c9c1970f252a9636e859a841b290c15d8043041901360268a3c95471b943744aa18b2a2192540c7e310c90f061e08a8107850abe14d82af12492a7e5438a3d11d2261c4d14a99994a14a46568946952f058c14a887e95232aec1f84a8f8ed2057c34d4a8b81920fc20a7c15b029d2a265438a3b17c2221c18242698aa609a21c5c38b150f2edc17d8bb8946f32bc6608a36950b165c49c886a950721dc6c745ab948e245c2e685aa8fbb26f43ee47fd89861ff253fc2b701520ee21c5c38b05f2221c5f14a7d8ae61ab253dc03300aa0cf253cc02f00520cf2539c2c906062a4c2384a718c6618c40268299035927be1f989ee85d70f3c47582ea94df28f4020802d0355238e28488e291cb0b9c28488e494db29043c6868494d729043a086848b4f365c2d38d9894cf0dc466b8cea94cb365c45b8d9894c7012c016811494c3264c7204a5f807e0ada169c2d3059913ce46484f307be1fcc19485351c050dc646483708b3723242cd438d91920e32385c8c90e150cd6464833486db23241b646e191921b821d0c8c90741253e1f183e9077117d62fa894e94bb17d4486890085d70bac15d4a5b85b20afa042c087010a06ca52cc0d300be1a9a529ca410d8a0d4a528ca490856293e26184b6949b05c4243408981120aea34cca4b1412224c34c4449949622642244a4594962284347484f9b92378c39686db0e6a1bdc17a884f09e21be42f38e631ca624fc4de8df50e8e20063048dd48287336c1bc8611100104a60a1812908dd10d621a8a488f2328fc40c8790947328fc2cb87ab0b5122066cb88811b3128de2948cd6946b397c730854f1c7a1baa519ce5b1cba26c43f544518d42114214fc29f148d28c60498100926308d41188299064218b21cac5dd07290a7e498829e942729043a58a128ff3024c3fc45d584e609b452a44f7813e13da2dfc5d50b7d28be137816b04cd28b63c287a10d1519d6055840f077119be337867509f1232667c829919ed032e46480cb145631ca065c0cb191528ae63e8c7f18d62a8c6344a299b5e0e4c6d647eb9cb61fac72e4a278bf61e6a21cc2130872230a512caa70459285e51e8049052a06d2509ca410f4a1b240fb4a0f948613041628338941b20542b7480b832e202a4d0c6030c0e0ae24c7c1ef03d62952329c5c70ca5262e4c5898f1342030a505ca3b081e00aa501ce6313fb37847298df5137a24fa4fbcc570bc628f46438c89104e31a42e443fb87f6290a3daca3f0b2e1ed24f9c99313e337c46f986091baa1b924f5c1090f3627aa4f7c3f714a91ed651f87b5023927b62e586610c6527ae0268a428e131e9c0fb47058e121c146668ccf198a2aac65c49e3920a226448040178022005c1ab82e1081a0ee24f0ca4b0cb22bc4343488b85f61ae2399cd971b32184c4458a428e6328ec1ab840f01aa18021edc3db0e650e9e1ed873086e30dc41d3436b86d6322a464c0cb19191cce464873293bf232472343af89e637b470143ad875a1fcc1d78d7e919f0eb46bd4877875a35e2279c4f3119d0ef670383bc8e47291c3ff87270e460dba14cc299147903e607c8a3c8b3307342cc483d852a21da405c0c710791fee40587fa905f20bc52548b39166292a3dec94d0f7926a65258a05129627b2376c6ed1491228e02f89a88c0b228c30248b790f2169c44082ea8fd712a43f54897916e291a216c42d071e0b942dd433f867e290a3bac8970ee9178e37e85e293bb28ec04f811893b7286c34349d9941219724ebca1f0cb927563a0865893a715e435649cf940a292a4e2c22d1383058c51e49bf9496224c50d882e937b38141de49bb8b2e15123c8c5950f2126de4498a4a853b0a7415e49b586c60d024d9ca3b023229c408d46db8db61cc24d5cd6d1ae926a6063818f107126961c1838714a9268e182839f0a56) (ReplayFast.packedGroup 6 0x165c49c85d70be61eac4c244fb9c86394473285e709f60bd41bb8b450ba6125472f4b879ad61e6a4f9c6e713e52ce65be8b3896d7329465685e516d52d766f18df495cf1a0432d420b98fa082c63f479b8bd22d6c1ba44f19cbe13c2306c60d15a5155665284ed0a522a921c0ca370fa90dee2ea838106f50a36010809f0aa9088e2fb822285073334667828d05051c2e5ae8c7c8c8f31f43238c7e80df019c3f7806e8be3203c2f8879a875b1c2c1d64335866a0eb2386c70b0e190e5e19a870c85eb0bd41cb471795ce1c5a5becae71b9d2bc65738dcc86d70dac57840cb81962bc21c6ccf107192bbe6448aee8e131c2452045678532159a39bc73714811ca63948a46965b2cb451d4b03912a2c0a575caeb14812b965728a3c90a307040e4885093e32df452040dd81ba291a2f6c9f1148d166e2f6859a8fbb37843ee44a38942128c2084b8583da2dca506ca0d02252b4e482888495a328ec09288b0924328ec0918920811b0244046431395a6397216bc2d7057d063e189818e81370344047c09b011d260e48d898291a7234c2cd418f831e2b4259bc4a309420aea56dc7970f12139a4a0c9411cb52b564d38e5c959f1b6c6fa8b36944328ec4c88ada87ef0fdc56a469194421a4253dc2ad03ed29e666b8692946f2b3c51d4343868628da2c5ca7914f6045a286c22703610dee1bd8552839f28ec0e7858a86e314341b84285850a263235bc8df0d6d1b7629585e48bdb17b429486dc970716442a24b818bce13c2003caf7000e0dba5bfc1b314d21a6a196c32d15dd27de4fb8aee95e7368c5794b7d8be61e9c39b4b7b8f4a20421a1cb7519ad054e1fc83428297054c0a58a5496f328fc635882706d919265fc813517ed13c627d85d305ea19241cb84f106ed1c264d0870896672fdc09bc13716652dde5048a4a96b32d6451d4b758c2232e25b0cb610b352dce72d8e5d09f212a425385c4963f2c7c51d499d9326265657e8df08fc726743f189949517103c5454923881e248a5b8c2a7022509e61c1859b04f21b7245dc1f3039e077445d4b359326277c39fce5310ce1cfc7208e3d0a9e2cd25b7c9df1ca521f66cb887d1b3121e643c837f0b362cf45b0cb490db92ad62798dc90e8e396c72e8ddd137a12a44d8893f122a2ad44334535979a315c5b0852b000a14d2543c7f5071122066cb8d9911022a1a072c0e50c592d5e51f8c6b104e13b24bbcc57147a28fc635882716ad23d6579897711e92db66c58b5a96d714a466b43cb9bd237ac1e583d314a92b2651e80471591075e63581d718d10bbe17782ba96d3081c15d4b6799de0e3239bc7370f1a1aea175c3d505d52d96521804716312d8e6438aee96c32f3462b8a3d0a560f7c3fa85d094ff0d5c53f4b5f922a266a5aec4ad18fd2d6e6d08af296b30a9c1ad437b86f617525abc5c90a552d5615082b2841337a46f58afd07a60f2c10448f991f2047a5a9caa704c12a36109816d0c7125065948e5c84671a044a0423184622a341194b518a5632ba5a7c32108ad2d363dc80d50aa52d2e3d589ba829b05341df4b498a5617aa3dac40f0f6a28ea5a3cde91bd620841754b458c9213c2371c6df14ca1b8a175c8f105d515762e588f10ab92b2e5658262968717ac5524b419b422bcc6e4423b847608f41dc4b3f806e0aea394ca050e512cf663e8c7f11d20ba432345a3807e06b21e1c3c3077e0b6c2d146a999d60dc2047c08f0d512cee05486d501aa023c15d4b399bc21cb43a386db166f26f439a893f1ca62cd673185e710912cce09c8a54966302ac32d4b2f8a0229524dac2e1057d1fce3c687f29037290c18389b48a3f147c2cd429d90360a72596c0d1014e044a595c0bd0af92ca625384a905752c9e05585d505460982592c2ad0f4a240c55380ab04c127c66e58ddd1b7e27c2591c0a113652c864d082b90b260422494c69f136226320bdca3b022e05ec4944b1f815624a2506c2ad03ed05ee0bd81248b0f161c5064aeb8f560d545758330963b1b7c3714b1b8f9e1af258cca4307f20ce24eaca4b14122752348c7ad0d2118ae122862a86530ca41da8dd50c121ba258bc7990b492c5604f82ba962728543434aa39baa2a8a588cd970f8236623a4c6630361088e3a48b0281cb088c31840c181820392587ca0b161b03542aa4b038bbe194a07fc0ff01fa06b23e3c5f9109103762e687c681b7037406d4afd90420aec57dcde9079e37aa56ccc5707bd176e0e785da81b7036c0d649159bd237ac41089150ffd12be2e384ae82a3059c0a840e581ca0eea394c7db0ab11c8651f87210c4515ee285857a8c8f1c8439482bc8873055c21c45998fa61462143cccd050e333a2c5c5830b32162c56c86469553290c4f78aa88d57055c3554805881e201257cc16b0315213e0b1884e95ab0fcc3ef48bf85ee2b5431846a7922e22fa319c6330b0206b201ac0350d4d1b8637086e295ef37a41e58dea843308643154ad3934e26b452b486990ca2b4c4344abf8b2a151254fcdcb1bb91e6e2c9879a950f21e415e4a3591120efa514cdbf0651268e2ca89ea919339347288a348df31be4278484f8a06281423447f38b9a2b5c0d6453785321ae2036c06700d914d655f8a9e89e714dc42743df957e2a1c4d143b794522afc54384f2865328a45438abf11920edc3f9832907be14d46ff48678a6e)))) (q (q (ReplayFast.packedGroup 6 0x6b40d9879716d61aa44678d8f0e1e2ec4197810b09c6135c4e684c30726103c5a18681020a0b142dd846d14b61f7c3f78769131a1efc4328889135a24f43e0842882172f842aa88f31cb6397456a851312d626b417885270f7d030e51d8be314c2042c51d840f147a0644261816315ca135c4e68777058a16ec263846d14b61f7c3f782a70156154c4c68b29111204b4061811504522f1a085c2b70d02029c5a183f713de0cbc094869b0386042a530cc570716178c5b18a431ad60ecc5e18c6b12ee2dac3548375194a236c0658cb10716178c5b18cad198e0de4380870516ce0eb46c08e3d119e363c3878d751b4a362c38b8b5b0e322df459c86db1bc2396c72e8df5094a26f4599893f0aaa2982172c2e511c5283e3ca8b7a90930e4c06483f91685207627f87fc865f0cbc1fb40e9994a1c0462b88db019632c438284e31b02273451e81630322130c41388991bfa224c6ea8393113e2c1444d82950eda2dfc5218d6b0ae220740e3837507660e5c635871518e62d8c6568cc706f22d9c43b8d8f01d22ec43548b6b12ee0be45f080c901fa2d0a074c3931476303406480e91685054e73185e71091033602383f91522033416285bb141e054c3f7887510c92ec66c08e95148635ac1ba8bcb176108ae0ec8c6a8217224c51d840f072603541dc80b7056e1a0459689b316860714077810b065e1a6a09cca3d09862b9426b8a3b15a229545c581b10272290c4d981150d02071416289490456131a60aca4b11321962609c16904de098c13082170ef11ece51e81ed00821eca003c0071bd102762be85530139274e43989d298231b4c5db437189da0dc2591ca3b02422c8a469ccb911a50c4e1898e5a981f24e42eb88d696e328ec0528b70981b070c0e28a3b0192040a5bfcb7f147903be07580ef0359302e048890a98130adc1928a5897af10ac24787fc976f19545eb49c59ad62eda3c1c7e90f0523a64748a3c816b0a644e2408b816a022c1304c0782d218e2477ca4b0e9623ba602ca3d0532058c0d64c038a1602ac06a4c018e961a3a118c2170e8208c2522ca4b143629125ffc087016209823b6c76d1479211e51e8295108d01760f6805d03bd2ff63f6893910bd2fee2618a48968722642078a908d27329465c8529168514ae1c586fd18e62d8c2e4852b16d6329427685290d252fd651782ba8e9b292c502874c95a72034569444b89fe112a5f9c1611315242e0b1890a8e9b1d3432c4bdb9496109c5ed4bf182b6151a5f7c4650cb12fb627a871897d724ac5558900813b02743dc41e783221da40f34be990160ada336c2a70cd92f9e0b4826f04c11126525874108912f965b386a910ee1cb25d8cd751b4a2ec25efc40d00ca02ac1538681023d2ef6525874114122f3a4c5c55313160aea510ca3b14422ef2526c50914992f76121824f04692f6e50d859c829f084c0a74a4d85ce29325ecc09301852f5e15b857d029d275e525874b13ad2f5655585f4841b09bc138820c959f292c35c859d0bf6109a527c68107e12766525874113b11cb66ba85cf1b222bc43878de10e2e1cb4567476783222942168ca4b11261d9a085ca43122e042c16682d107fd06760c88a4e833706740cd4bd390b62d8a200ce6b0bcd0b4616884009317024c4c549518d7609544a84947995a251c35441f58f4e07d235ec4270d7913de51d812109ed0586137816095ab2b5472d4bd1802e1a020cdc19b056d05860b085468ff725543fd4bcf8cba2c2c32c49dd947604844ee4bcb9cba2f045b9869510e625c443448ed9476032451d82a70156103c476468b8d722b7c3454bc99496252c341438d99ae0e325e3c1c5036504d65fc8bf7026a2cda141c383050529864338bb714c12f1617c89f117c52cde4c38b3716652f0e3ca8ba2978339745b9896b10e621a25a2c87716892efe2bc86630c5d2e2e2fd8b8a977b04d415d4ba99bba35dc5d443f587ea10145484bbb8036207600c801d10392ee66d287168c232a94308855491e735dc2e78d8b0e2e2ce45ad88f315e52eae1ba8d6c922728f414a8912870f0e1c24f8baa976f36041ba8b1c87a70b8c34040079bd60f4c0034bb583961ffa5d9ca43122e15cc2494a618bda29825d8cd8b0e2e2eaa2efc5df11ad1f5e59e836c853f1f5c14f408f811e0ada3ebc7d70a311db614a876c975f103c0648a90975b231c5364bab96b62ce23f3c7e712a12ea66c58b408f1f28f457e8209008206aa1bbc78f0d150bd617a837696eb028408d4b3396662fe23e6c9390f9922363f689391119054e264815286e31a4c5ba8370974f165c12c4ba58f561b143ca89a10729054e0238152974716545134ba18fde1fb433a41cf839a073a292c60b0a490ef66f883bc973f17b41de47f3843e086c3f94b9d8ba20c125c1ca3f0f562e0a5cdc8cf1b1d2e6602081ae972f37cc1de4b93972628fa5caca3f0f4a1b1c2c8811c8fcb1e543f24813832a1aaa3c3c78710260ae235bc5cb0d6d14fe5fc853f17ed10e60ca843897271e5415c85950f4a04721d0ca4306220e82570ca1b15c12e4652087410f1a1cba5c7c69d13192e3615380ab081e2c3243cc79510211c7e6b68a4316b62bcc6cb8d9910f21b7a2acc5c70ab11c7638e871f14ad2e2e48b857312392e2617c85c8968b363c4c2cda515e1174e63e8c7f0fea23a45f184ad000a) (q (ReplayFast.packedGroup 6 0x29725f7c42714892fa6525889d0e992f961938034814f28ec0538a0a974b01e45eb48a3864e228a5d1c2b70caa0562306cbf90c1a2fda084c589021124ae450892b10322e8c5d28900975b007c1c44ba59212291a5a9cb5304bd0a96521885f10d604241b482a48ddb085c347434f869e1bb2576ca1b13b62bb43474ba38c1e29021a7c351069e044a28bc5950a2d1ab62c083330d592d0e03582ba850319bc189412b850204aa53fc50914fd271e51f859713961112267c9c7099d2cee4998378927b227c2da44cf927a133a557c7ef0fda0f02510c2fb0be62abc54846358c6a0bdc026c04d1485275651e815f03d22dfa3dbca4b116a27521efc3df14790bf617e8a4a8b230ae42c887b687ff032c46d8c568253291c09483fe8a57085459d409d802a02721b8c3710a55131e0d384c68c1b19a4510429f948e245c14f439f912a1832074c39f01d12c6e0cd8c0893170e7c4c54a0f941e2902583c14d14911af60e086bc95a72e9451d4a4d975a29022b0c92b0ac1253650d8c028ebf1d7c52448c9919228fa05ac78d01691e0e4a6878293a7274c52149f587262d0a4e4c4e914991d9e26e8766833b0674524488f911e2b4a0fac1f514751ade3638ba28d231adc523437786ee290227dc9c90d210eae27d83aa9123224458d44eb939a13aa4c0ca4b0d2a2c1c32c488393ea292a20fc6c5083d03e607c8a3c9017220c524414f8866053a18fc9811481018e18f80628d171a2c52047fb913a1fea046c21501190c8e191880a8447225411149db93b6292a296c1a90392292c50d852c979f007400c88e8803f008c00f88e8979714241dd463394821d043c6868a8c6318c414c863296632cc451d4bc794760a9c5d8483188de20c40d94a2d945a29025e1c2cb08cd2ec651d80ab14152e66553822e96eb290c0228b74970f2e1c5214b819296276a5bdcc0114952dd61b3833e95b32b6451e47e597de292a34bcbcf14951a3634b868d0fc92dae520874117591f1e72f8e950f8d16ce43985b28ac3106c49c856115212cde13781e903152cd60b9894495f3064451e4acf8e82281c34a4831806e20c2152c04d067504ae152812b0565293e2098a4e953728f414a81630eda2a6c0d5496f940a3052433ce9513be0b444b78866956306c45234a85948217cc5364a618d9229024c6c9cb1509102e51d81270816046220fc751083d262e07486a8870b37cc4c9437d806600a408a437b84de09c41bd837d070a0aea4bdca430992006400d8ab092eb29043e0835292d72e6415d45c3884e0ae422785c292330c6c5f441e782d2079a07cc19101f123260f488c89107138c1848882919305a40f147c18d9212da3cfca3b02422dd23c2c1910f6228fa3afc4e30339131626284b68d3f29043c2879f0d7511063d484408cdb29043ca835280bb28fc0c884e300b9149e1478234829b138c0a644c78d421f921fdc2950aa6262c0ae854687ef058c26343ab9c9a390c72888c91cca2e021bcc80d13c50dae51f84e300ca19b21a1caf11bc237d438c89bd07b637246ee8df1166901a603d8069077d01ae03f806b077d050e65688bd198e050a197c1730d4a097a114c299042e1ae20a6c19d147904e651e84c302c61da40c88b7e81f3130c07c412992320fea085c35711c5041624780eb8576154c57c40e987161bf46398b63195e0eac1a1852a819b142436984391181030e5248abb0d0610d406184dd033a28f2061c0c314921a0c21a814e81873934061889914921a0c4b68e5d0d4a31ac4bd89750d3e2f244ab889f084e10d46718e95157639ac1c9889d0e9628f462b8827098606440ce88db06d6138c639800b16c632cc38280eb0e12181c2c9853303fe1efc4328299083603e448a80cd113e29243418427113a255c3a5870903f6181c55d8435179228f40ce8e3d19c639ac21289f101d2245c4f640cd948635b41cb80cd1c7a22646fe88931baa2f343c6838b194a25dc6568b6b1b7e331c1bc8be481d71a946358a3d104e0dac0058c5711b631cc5b18cb30e0a292444c8abb0d0610d45e4819d09c636040c884c312da397471e889f084e338c74a851d0a3639ac6fe88931baa28ec5f1840f05f225dc6578cc706f22d9c1d680eb0d4a31ac5f182f912ee338c51d868312da39744ab889f084e10d45e4874b020a1e342fd875f0d75041651e882706d6315c46d8c7316c632cc6578cc706f2002c3828b67075a138c6c084d70322130c71e8e95113237f44498dd501d22dac3bb8bcd0d52233c6c7870f11e615545998b37103903ae5218d6b06ea21dc38a8d8f1b4a1c5c59c8b5b1b1635d43548b6b17160a9c055876d01d622c2061ce4d113e22645248683084e0b045e48e3d12ae10d450e8ce31d2a147455d851b1cd637f44498dd5072622743a580c31492147455d851b113e1a0c2138bc9086a2874524889307261d2c3c689f10bf62b3c35d877b03f628f40ce8163147a130c51d840f055a02ac09c84ff0252053423740c3947a209c2618191033a058c27184d715ca0f2c0748bcd0186329474a889f0d06109c4ab8bc91c7a393462b88db019632c451e88270e96338c0748bcd0716178c5b18cad198e0de4380870516ce0eb42fd896909c636040c884c302c62b944e68435143a22646fe88931baa227458287090932164c3b188870a6607fc6358977006e) (ReplayFast.packedGroup 6 0x100c4e5812909961b0426482b508e22564145867d11ce051c0c483d6974735dc2e787171b1611c456d8e6b085221f45ad8dbf068505de4a5869482eb0aec0ba8b9302ee01c40364a6386fa298c0d54b9394760284035811496e3273426e854496b3263c5bf4ac5947e1b145624af38d8a0d52562ca3f0c231eac4e344ed89da18424e2c9c51485297651d841314b909fe215827f0615030652182c901820cf210eca3f1396087213fc27f15c1270e3508906853b20844a042199386269c57042018402086210eca3f088a1a8435f821d0539234e4e689cb0dbe28fa308c61111a5297651d806516e1180e51f8adf0c0626843ca89c6933f1d7441848f5947e272c5c948a98f262e8a3d8c7fb0571022657680888f0728ec0328b588ebb038c234405394760aec2088053022d1d3e16587db07411cae3058b3a8d7b072422f86bc8dbf130c0c8864c8ca323d45ad4629901a22a43c1462789ba306a047c6c90c9901561ab808e805f00bc02a811689d328ec050806b136512be5ad8af315861b7a0b8ca3f00ca13a40b84233842e0ab43ae85a4802b1d3c2574013802a004c119449780ca125a084c56d021115a614a85688893292c2248b0b15890c5618a831d1119185e5fc8bf7130e19cc53245679476103c08c44299bd2239c6f543cf9496224c4ec4289864216d211bc2c90575054e1088888820324fc0a9400998ae002452540fd82460104080400980120e4c2b389f705f22f841c58bcd0c2e290419687ab14922ebc523889d113e1e540fb8625148e187c31386170aea290c44f889d0ea20c3a06cc0b70ce900262b389f711b61ec4524832d133e31a46398b6314821e343cb8c7d18fe1cac1448a3d05f22f841c58bcd0c5218942078a470da61e4c28d88470caa15f454b870b0986036435980090ca1036651e87930f1a31fc63e889707162f3431486250532058c4528c05108e19540778a4301fa03d42be8bdd0d661ca411b80d9079e10a24e9c59713a510a621485d4933f0be45f0838b179a28f44cf8a3d1146064414c84c302c630140d980fd037e2ebc1c88ba2933f228c2be46b3948e16b435982cb109d1ec6196899f1486159c4fb82f917c20e2c5e686171492290451e84c30f5600041c78baf01fa1db436487b10be211924cfc9f707162f342b382f917c203241fc830d133e27dc17c840f17c1267e1c783f09157085c54b82ba8acf0cb44fb838b179a189c30b8a49115628f42b38a5d14860b141d0456793ee0e2c5e68a4905f22f8430b8627065a22ac5c88a5d147a032414c8a43180606ec1fc856701221e4c45245678532159c2b4841091f71d4c3ad48ab915622a447d8a41133e19b2518c1211461300e521804709920fe418885fc97bb15f454b88e8978b2904232866c96db050c5b34b4b8a161a3a59fc8df181d2bd65a58a3e89b3019c1a8845288a311442e144d389a6136452a46ad85961ab2057ca3d02ba02bc11a4ad995b217aa576c0a300e609920f1c1e3147d1c4e21a850b110514e63c4879714ad139e27385388e1f1c3c3898ac31b1d237646e8a3a84a3092c1288112931b1fb44c64ad38b2e272c362879512661fa4555885e95a30e2c2e449d39272197a47fca49099212da0b8ca3f02e223fa388c1f10e2109664e988730af2096210fc21b043e06b2177c9870c920bbc2e84acd98e62d8a21fc43f1cb51a360d381b903921d443464a4592962912565c7b915952b26190855e957b1b245288a3c889720342924185830a17542254a75832e294244bc21114791ad635a889714e929ce1518ad094e329cc2a94a5b998a336a040cd8106ea2db2039c07301020efa4ddcca50a52147a2edc1cb0bb518de2e68636933f1d442c84085810a2cfa462c7971189176e0e685da810b02bc04281e092ef20643f2492f933e1a7426546958a161a520f1c16903d2078a3f3ca3b125e28fc3d5888d0fce165c40c88170bba2b4c4e382b8815f02bc05881b28fc72bb452546ab8d56055c5ee418d92961f8a0b6c16d0319230e52587511489111e1378446917f021c0db48a5947a058c5644875937628fa428c9550fd221423e2c5030d2d1e0651d805915791de645387c48c4318d445f42d785860b5a2daca710c62290a1f5c2c314b50f9603c883082ab0554566415b82b6230a1bfc87506fe290a1b9c0ad01560ce651d87ab0c161f9a187c2b907661ada12ccaf50c41091e12c8373048e0af2130cbc512ed06ee1f08a471132290c60c84c1180628fc1098215061e2a9c520860b042e28f444d819102c61ddc5728909183a15f4160803f0ed6305c19c85fd035e30143b18577052e0aec0f787790b6a2f6c2138781014609840dd851d106622941f283eb077d307651e8217058a235c1fb4c1b8856193260cc217129625bc5234c17947a13240f481ae82a7394c39c8152981b22644d44c039482085c1a98a43147a1324305868505321b24601803f02c606b2601c213042a290c10b8a3d0932294c22782b7148e300c4d48c09858a0fda460c5091181300e10b85030d2d300651e84c90caa058c2d141f5947624e40fa4b8f8f560ab41ad49b5858a26d218bc197062e20ca55bc4851c9929d616583a091af140c52388990d2d17664d88b8e882b02cc55b41e58bb2237c46b41e3947e078c53a81e4824b105409244a38946049252ec933101a))) (q (q (ReplayFast.packedGroup 6 0xb408d4acf947a0644264877692f337542f645a78b4e25e237ecbb914b61bf2561c5f30ef628fc3d5878514792a6652182bb07ce010a53ac38b18ad010e1fc80428e5b31a43964a71930a1c5c52dcac31b15248651d84131241296651d80ab00550d6e52184c11455018651d806106b50526521836102910cf65218363067909ee051850504f609922acca47113e1562522c04d036128ae521836105920cf22cfca3d0986167a510c51b14a92846138848f14e1283627f8b2e93ef10ac23849c38986058c2388467086a140c4ed49b5947a130c602497f85320a54316496f8ed225bc15d475f886a1d7a4b7c033035d160615385811492291c5208a3d14960e441c78bb70582063c2328a430ff50d9605587c3154e0d922c0ca49148e290451e8391071e066c18e839300ca1a5c5de8bb70a06003c0698a5900c6063c0b184c317be0d6c52185f30cd2013448b85b503620c8414c8b99016901362c0804c92cf085c15681f687170e2c5b18aef14562b424b1c94b1495010e021833e92b32a944748b48926b1b742948a66923f28ec5f088870bc11f8e5b1885b03091cfe4ef873e88bf117c3f148f79692216c2f543cd94760a9c47b43c78ed20f1c1e6898e91e701942a248e7901628f2467ca3f0d8e2e0a44ac6931179222e52086c715d522165688b4890ef1e5455f486b93961fb4435451594aa175428a4767997214a4660838c8d4f1a9c523449392c6259c24947339132292a0c2c18516c62bbc5158b888e5b059c6398aef18ae2e220dfc701037d080e2f286930e0a22f4101419982ce066238bcda715e11c3e6d38b7c8dfb369c38b46ed9b4a2df236fc8cf0e1d1af64678d908d6f21dc38743ff87fe32c2354c3ff1965002e1ff800a8197032c6584693819632ca2f2c0cb00150f7e1ef85e48bd70f7c2f545e387be32ba1c5c38b0bc50be61c586fc830b0be42f140558d0201520bec17d030909fe21a827e8d1b2fbc52545918bfe28821b8c9a10b21027600c809c81d303a41b844c78392131a1cfc80d073d189e5798a408b9f255c4e145c98dbe292224bc497147d16fe3138a488a6b2e04525452194ea2922279ca45149513664b78a4a87b32b3c525415b8426056a1ebca11126907060e08be8870f303452541a5834606940c1817f164d0d3644a85be8687148451d433583521af215ac9cd09b1004e1c88012802b227c00a429d92a61a320b6c21302d90a2e0698be484c310d437642098ece2922102c80f0d6d05d6406888482b317cc5f14147840a0ffc196814719c60cd45b3817504c20562102ca410e8208144fb82f9150a2f8a102cc5711b6032c6718147066a2d9c0ba8a410f4a290451e82950e82204453088a4837f1c140df420396ce0cd20dfcb6d066905d665988bc82cf0be437e4159996632bc560414d997214a452d414985920d120a3c00b19661c1205ec19d147902162818882810708241018205079500d621c88c0804b227c44e8899147629043ca8ce317c62f341c586fd0196002c74a8dfd112637545828393141e204465c82ad0f5a1e84055851d0a36009434a85090a0a05dc21a8e4d1cd638f44ab8427149a231c1608ca50d0a28f462b89f70a5232c414c87970986058c0a18a990e0e298c5b386a9075a233c3878035010603445e6838b0dfa032c6528cb113ee050c65c800b0a521c1c5b383ad15321aa4467870f18ae28f473585091c9a37540a68c690b9214d43498d770b9e1c5c6df830f148635b44da85e90d021e4c2be865102b2059c57e8342810736041878d6d1aea36fc2e78d8b09ea0e1c59983050e3e2ce414e8342806b2f341c586fd0196329465889f7028632e400585290e0e2d9c1d68a990d52233c3878c571c7a39ac7268a3b01562f8c6fe8dd51522044c08c8035029a31a42e485350d2636fc6bb85cf1c7a39346ea8af1069a0c3c1e08d6d00fe17a44a0870f09ea13cc3968b5b0e660dba01acbe314762f346c0830f148635b46ba8dbf0b9e362c27a838713de2ccc51b83df12821a4c4794025947622645208893113e22743ca8811164a0e4c50780ab01aa0ee428d82ad147a020c0698197166200d45488113023203dc030802500d60aec5ff816b035e01bc26484030251020e51e889d1132227c5078a410f2a2c144498393028e1e345e6838b13ee227444c8a3b113e283c37e80cb196622f465c800b0a521c1c6718b67075a2a6435488cf0e1e315c51e8393112602ac1dc8a410f2a20445928ab702e61fbc06a851b0f5a0ab45f18e951bfa375456e80bd053228f41c9889301aa0654041891f15da2fec04240bd829228ec0688299179a0e2c4fb86fd019632cc45e8cb9001614a43838b67075a2a6435488cf0e1e315c51e80ab07722adc0b987ef01aa2f8c6ea86811182005c05e80b71b02272c2658175147a28ec05580d5032207440df81691726045415d803302c606d20bacc690b9214d43498175147a28ec05584c302c6298a0bac1750116130c5d1414995222ec4506811901ee2c344bf81d100d608542be8c690576230400b80bd016e1724045806f0a6a100c4e586930252132c2648ba2828f28ec5208811164a05cc05583b90fde03541df851b0f420ab4445868515222ec40898119118e20d407b8b0d00ce074403582e3042a15f415d88c1002e02f405b808b00de107c4ab814907b2) (ReplayFast.packedGroup 6 0x2f3417c85e518ae0e2c3498705072e058c5248827004a130451d840f17c62a6c72687411bfa1e346ea8a1d179216747358e3d086a255c4aa8e95177a19042e48a4d118e147428d84d718d60c7c39b869f15a207ec5a8891d1582244441a891b115a053c5b38313152236fc6f58681020216ec05b898b028a2cca039ca4b013a00940f187410be61e3435d8a470e82292456185f30f1a1734504891717162a6c48e867f15ae24f451e84c11052207c32181af084e10f40f481ed0d2a103403983c283c7291c0128a4b149228f40c885cd0f1a2cbc51d80ab15362e2c504840f0e82130414684270b3a1a544a683bf00e60bec2c884e9066e1da40d74073922e17343c6891d01ca20ac17585aa804b290c01288870be6338c5b08bcd05f2315c1c582031ad622545b386b7149228f42618191104e32e47268a4b0e822ce46fe878d1baa14c428e851b0d762a1474a8c6b15a2087c6ba86bd0dfa1c3c73580730be61e3432282f70b9a291a039cbe10b362e1c38e89bd07b61cfc4c98a470bda17345048b8b15360a344e28ad7084e10340f181af0d2a1fcc0398746804b2ce46718b611496291c5218a490e8228f42618375179a0be462b838b040635ac44a8b670d6e034c6c08a8317723a5455d8a3b054e02ac2078be30322209c65c8e4d1bfa37545048b8b177a2a6c1468025084e31ac2ce86951cd62b444a6821f1aea1c3c6c58b5b0e3a26f41ed873f132617b44e2859b17ee261c5f3896e81a729242618a3b054e103c0c884e300ca1e0c59680d30caa19325b0ca471486292c5c586409673292c3a08449148d296e30b859a8f730b9c53f471d9baa1c723a3c1ed0e8d01ce05180730f711d1e1e383c28e3b1d1c2d08de08e1f37543928de11b7e0f322d0c6ed14b61c3a214c5a108521c7233ccbf90cf22fda080c6df15e213d40804b19954a2c62573ca3b0156103c5734b2f9476103c05582a7178e1e0417d82f68c1b07443064a81884a2a0415e4b1996222c7256fc3f915152ad65fc8bf70c9219e45a347239baa378439286db1b7e2ad4523471d8e3a1c8a186c30d15bd1b866c089f706ea1b82578cd811736201a56fc04709a20b1458c4a9b87262ef2538cd771b16194252ecbab0dc126464bc8b1c84eb333c13a8ccc8047008c01085a692f3072c0e6888083e707740f988809067006400d85a6900f26145d583cc8fc7292426e842b0b911c5e5e9838a8e0735ac5c385e90e1d1a664e286e48caf25e44c9464b9496286c34c4641851a06d2159c6350d7509de13b82b28c6f1b7459344af895e3722142cc730fc509ae13582848c6b1d04525409d80ce027417d85f31476103c319409d94961d0404e878d0d7518ce51d82a7100d087e65c821e8087290c18383670085188620d8933100d079e0f382ba813b02743a08a4a8aaf28ec3408a5d056d113e58d8a3a88972d6c387404b8bfe012a1eccb9b0e2d0f366ba80da843f2d4459741fd96a21b720decb650cad045651d80a11322045206dc6bd14e1027604e81bd0c822b7c5238a490f1a173448b82f70c6e28f402684c3153502765218a4b149213040de87a70c96190456f8703055a1e340338ac3147a19ac52385cd0bde058c50486210592027431981fd0ec2036c21386350d2a087c2d2409d949206f456f864100ce1c0c3258a3d055a1e9c561866b148e2b0c5218067062220cc52584c10f1a17342f78163141218843b082c9058a0aec31981fd06fa109c1718695013a0ada1beca4b116a2ef20dec06706fa0f3451e8a490322290c1568a3b081e2cb43c684c307b2034c06486b90caa07f42e48a4714961e342e6828d14122b5c0da8427035e06f4055869516a50f6651d840f055a019c40343cd855a28ec20782fb100d0df638182ad1492019c3c6837d0d7207f45238a4b147a13240c88a3b081e28245de8163051a2f6c1c98761084e16741e686950cd625345a1437d9476103c17d8806851b227c5de41b5884e1a0a0d0ca4b12960f62068c50b0aae1692022c019051900ce486844f089500a65248a3d0066011451d80291482034417d8a43098600dc3c98191000228fc1028a4b08ca1e1415680ab06f900ce5258a4900662b72025c8a115e100ce0148a49147a290417d8195033e00cc0d08019003a1da451f820f14761a0400080ab14c60ab40fb84190b2a1192019ca3d036a06ac54e8a48805328f4014802d036a06ac54e8a48805b00b40258116805300a40198116966328f415b8793108d188652184c906220e8431049f78bd62a946b68a43163a2eb41b648dd8f56237207dc0f501f6186a45fc48f13ed21be0ae88be8cef32e42948b608cdf19bc27c867706251c5e4c2886f0e2d251e2948946965f3304593c52914cd04066f0871b1bea1b6c4de8100962b329449a4b059476103c58f49d5832e28f2132c6091baa3772063c2ad0f4a0992029ca3b018e014a4b2ca3d098627520a9cc7d18fe082c0a988e892c3261c47446378f1a18da479c06711e509f60c8827c882b02cc20a82ba8d5f25844b286ae87cf0f9c13d8362900b201451d4af395a22d245528d81163a185c1b64af1921a05d23d4cd770bd11cde3d4873688f7287423d4aed80c628f2575c2150da92a862f58b49130e1c2a530c9cb154109a658a8268833f067c5308a3e8e53245c3944add947a130c01b4415882a)) (q (ReplayFast.packedGroup 6 0x1b6c4de86e7155a266c1d58867154522fe36d886689e317b44de86eb100213c211bc4c1130e192411b88be93bf36044ef429f88420a7a490cd6d1b0231a44908a3e93e3247454f49df94e22d6c30b84ec83bb2f340ee8b48860331a45e68ad10a5232e46528a3f12de0c024e9c68117612586532896091df252c4774033840a00cc3a88a5293571dc44de83db0dca1ba46ee899b0c8526566c08d6d14ea32b46608a671aea362c6348a3f16b61c7c30b85e08baf175c33089d29327221c1b6498b9b0235b46ba8d8b0a5232e4652871f1479190e72186430a9e19124b7c529197232945e68677154a07763fa85eb154207742e849659c86190a4b0c70b127f19dc58e492186da1fd44fb40819b02362c040871e860331a4180801f15e50c066c08c69147e2c745438af283e729c45ad8aa512f207cc180469f8c861916322869e85432c9c62b82a0923b360452e836c92371ba433746fb8fd211ee21389cb08f51b8e37d843c85072d6c3288283154919f64cd838510421b8c372452f8cfa14ba1d5c73d0755237632483b484f7299413d89a4915b1aa445e485b9ca21f1e32087c6905736fc0de473b8e7628742ce47f39476103c59147dd971204045f147478e8e10f23c1c77105ea26f433f47239ad637540a28d750b421bf438e85e50e450ede26383b689e32ab473185e70e36266c36d8e410c8a394427847478bce2bc4501473f87960bcc1b747379692258447b46ed968e1dc22d0c6ed0e6e168239ccbb90dfa1cde1ba89aa8e5328ec06489208e4b1c6c5ae8723874e1aaa34fc4c70d3d0ede1db82f48e2f37744bc8b408333061442d81988e0f00945238a4b11262ef233fcaad0cfd1c163ee843c8e031cf432084951c991bee4cd85e71c820d2237cce410be91bde6c0871517561ada140ca431ad60a02375c5e51bba1b6c2f186ab8e6a26f42638aad0d3f0bd433fce63076f179c21e43b5876a37cc1db43af9be20eba338cc7315dd19be3758e608c8b277c39c464393be3952320c93f0e7117d649f8e548bdb378c6fb45e59bc21c922f1cde11bed16ae38087068b371794382400b80161c12263ce950ded117e74a86fa887b3a5437c442f944229221efc2130d55086e10d8a40836b06d4525418188be292a0bec18102f90f660088ae684b3096452143d391ba28ea1e1c4c314910d963948a46866f06e426342a184ee0f7a0adc42f02b507060d481c085270f6457842778716178a09dc1eb05260a8409d8276833306645b1432d89ea1c6a0a2ca431ad6051218fc93908a50a365fe89390fda2bfc43042819aea02046e441fb8b9e0c3a069ca43147a134451580d283c70a04338866e825f21845808864820322642fa40ff82c6235c23440d3951e0aea050ca3b014204bc08c4025947a1f8c012889b148e338c6b58c5711b61794525874103c6034c3498705072e04045e4889516ce1adc0fd8a9b1bfa292451e8191104e290c72680251baa0c7c6c083750ff62a0c74a8bb91cd60cb414687191342107463580ff043e35d4040871d137a0f6c39f89931be237746df8dc8851b29240128a4b0e82040452181fb063e0cb40f18e6b06ea338c6b58c5711b6179406986930e0a0e5c5e4889516ce1adc6c08a8317720a3474a87fb153637f451e8191104e39346ea821b18d603fc10f8d750e1e020438e89bd07b61cfc4c98df11bba36fc6e4432d90422bec09c431f9492009418e8aed160e10c460840ff947a130c62b80fe8203291c5248a3d098600940c889651c7a338c6b58c5711b61794525874103c6034c3498705072e07ec6fe88271c9a2a6c18f8e95051a39ac1968427093231ac08089f103c5040644a8b6702010cb60f185f319c6315c46d8a4b0e82078c0698a4303f60c7c341889516ce39ac1468e950ff62a6c5248a3d098600940c889651c7a35ac2f286930e0a0e5c6fe88271c9a086c63581018202087c07fcb8917c203fc5d7431f9492009418e8aed160e10c4608421b8f2a0d520fdca4b148e1d0422441ed90922ef20f1ca49004a28ec0f180ab054e03242b38a47153603c45d741e394961d042248a46837b35ac5218d8106ea2d1207fca3d02c603fa080cd811aea362c6df8dd50d6e0f3427a872316b620cc4bc8afd16e604020a2cd750101034e542832c813b13b45384073854e0d92012c0250fc628f2012ca4719c61e34525809d0be614cc5e682f90e822a146358c730e2e080c0398d6d112a2d9c35b8cb90d761a2c5248ac3110e17340128e4d167237f46ea84c1147a315c413816315a21d8410f8d750d7a1bf43878e95177a39ac6df80d3177a13042f983110f1a19140de867f03620b1441a81fb13ea0f4c1be40d397c2166c2f486510e3a37244de8ddd07b61cfc4c98df11bd62d1c45680e4813b009452484c11476103c54d8a4b14121d0451e819102c61d84055809d01a60bec2fd85f7084e147428d859d0d2a25341df84e9078e0aec4a4821b180d034e0398d6d1672292c51e80d31b02338c5e682f918ae0e2c04e889516ce2a0c2f286930e0a0e5c35b8cb914921e343a08025098228ec055819102c61d844138a091c9a37f46ea868518d62b4410f8d750dfa362c3878dbf15e239ac74a81450e3a372439189bd1bba38f41ed873f02ee264c6098994828b2f8c5388a5b16b5027659c8a4b147a034c67180731ada) (ReplayFast.packedGroup 6 0x914189812f122204b2122c7251bfa24ac05583e307de114408c82dd05da1e4c418412d8d2213e2003ca4914820c442618163147e1eac1568027086a103c05580070a3a10e41818509085a2c94340816b14b2159c2d282bb048a04b42be8a3709fe14042698520800f02ac520840f1492130c0b18a3f0f562f8c57487ad055a338c01384351cd6255c4aa88c70a36147435c85370f2e315c53180071bfa235c1f780ff1812159c16482ed0aa620c411a82150f2505be3ca87b0804f009c5238a41147e05bc157ca0510220704157865882df05bc51e43c38856286c23a80850ff905be0b78a49148e2904261842b004e28fc2398a49098610ac18888110d8a1b1c1e144739486081455d88110d8a0f0e3e088b508ea039c3fe416f948e05bc5208a3f004e0ac21b7cac506bb081448b87db0ff627da18ccca50ee2178c6f48deb10423774478870b008b01146e442b1838226a440882af913e1e520b7ca4702de286c2ce42978fda272c2cb85f312722cfc43082af0b720ac42c182bd0a7214320b7cdd51c7a28fc7268027179a0be465280cb14ea050c2cd8cad0ece0eb437b8cb9198214a47358a49148e29046c08c690b3a150450c8a3d18ae058c2618ad119c6204428d851d14ce1b2436286c717361ce445a869701ce28040b78a47148228fc5248a3d10221b1436388b50d2e28046718c570156103c7358c09010217cc2ff8be31bfa001a0b7ca431ad6051448b87fb0e1e35d438e8795118e0e9c2e385b70c6218fc0f18be30e6a25bc26389c505ea2e7c33f408190221b2451e84c302c61a142bb89b515ba00fc2be858500f20aec06a82c90722300442740079b0232945e68a75195a0be406581430ece32e4660852914ce2e6c2cd83ad0dee1ce46348ad11baa38f47268a47147e25bc6bb8a710b421c742f283a7137a2ab439e84c705ea10f42f38e630692396c72e849f15aa39042538135135e001c4cd8b3d13e1009e5208a3f148e009c50280810a122c940b7895a8103009c52389bf147e272c0558a41081e281457487ad0d2a19640e08b25072605cc1df8ba1117624bc26582971b0232945e68a75195a0be406581430ece14a465c8cc1147e29043d58be31396009c5238a050d2a2c940b988bb0cb20e4c5d0892f0ba22b6453c8b9b0b360eb437b873918d217842658999113e167450a81c1137e37542a78e4d0f422ba43d68803147a315c67186e10a3e35dc04085a10e3a2e7c6e585e507b6377439a895f0d12231c18786b91ada1e5c1b7887c852f0af42e588f112ba257c34488c70d722b6c48885ac849b29c46e440458cee29c2013c045147e29041568bcd05f232940658a750286166c6568767075a1bdc65c8cc1148e02ac2a08b530b3a09340b7895b0a06286c15680ab16a629242078e3d0f5614a4013842b053228f40b187fd0052123424784790aa62f2c03d80b4804f36046718a6717361ce46ea816f149210ac24a840f15d21eac1568e6b0d721cbc17d8dfd100a2ec45a38dbf0e322bc436d8771137a190426382f5087a179c7318aad0bea2adc72084830216266c0138ddd0c9a37242608144849b02ac20780451c7a28fc1568a470a822d4c0b989071baa393452087ab17c62f3417c8ca5019629d40a1859b195a1d9c1d686f7197233042948e6b1b0231a46718a6717361ce41268299147a315c0b18ad1005225bc5a38b731aee1c64040871d074e1cd426382f5087a179c7318aad077a37746df8dc8849b36045cd87391baa2ba43d582ad0d721cbc17d8dfd17622d1c5b987190db61cd42638dbf0e8e0bd2122c42b02c61ff45eb829705d9011651f89cb008904be56a81e306260c644888564808b338c6c08ca5179a29d465682f90196050c3b385291972330451f8a410f562f8c33c8ad914f22e6c4bc880318d2178433b8d771b162d6c2d0859b075a1bdc39c858f0006072c0e687a115d21eb41568e6b1492291c20780ab0a822d4c2ce81730d8228f462b82450e4e09341e186e1025e10ac0b7895b0a0627ec50087fd17ae295c23980451222193410a8197118223542a4412f9b9638f4726835d1baa1c742f28ddd173e0e9c556873d098e0bd421e85e71cc60d2472e87eb1c8225c4410899b025e37f22b2c87b124e1ac214bc28f052d1506285859c8467085c51782ad140a103c055898107260e3c1ab8565058208cc23285410b312606055840f05ca1594586495b8f560ab44c086590726103c0558b2505ca03540b5868117622d0c2b3487d8a9e2f3460a8dfd13362dbc731845f05ea10f42fc8e5f1ca2390c514895b10fa2c4456d89828acb02ac2b289d28b47393471e8ca5137a2ab442d873d179e20cc33b8b1d14050ff63a887530ff60c3a114ca3d08721304055842d0d022ec41fe82150afa08a43c985a294071b941c28e410692394422f87c705ea396c72e843d136217e43ff891a90b7393471e8aad168e2dcc4cd885a87fb13042158a1107f9216e7318e4110b50a5e14b812d0fa9216e71e8e4d16e6216a3bcc5c70ef11ec651f89cb088a1ec2302c5c70c09190e44c8bd4831709bc0c543298dce1b941c285ed137a0f6c4d586431bd237ac4108afb11e22994474832893ef156415c43ab8cee0eaa45fc6e70bda26f434f86090e36266c45f469f9baa1c3c37286db070a390434f43ab922a0e2438d8b5d163a))))) (q (q (q (ReplayFast.packedGroup 6 0x29045248cb90a52001c16a8b9b147e0ff46b68ce318d22b444c5859b075a1bdc39c870f1baa168401380c10872142428e8311042e39ac6e4842d048a1a0417f81a50f16099c0968007042e142451785a718d22f345688a4919c610e42078d81194a0c0458e8be30cee043c4748317021504b64d5851b15ee09cc264837b0796020c3ea84d309f9042e16f810a818328f462b8a471482292467184c9004e001c16880ab081e2f346528cb90a520b5451f83fd1ada35d46c08a75195a0be406581430ece2e6c2cd83ad0dee1ce43878dd50a9e393418887510ea639ac6348ad113161c7409683db0e6a131c17a843d0bce398c5b78dbf1b9208dc6ee8dfd0bfe22643ba8643155615ec232879517c604244d1830101821b941d78821168e23a441988dc846f32946e48ddd13360e146f48deb10421b944788960825b291c5208ce3000e1d443a989bd173e37f4180864317c5009e5238a41000e28fc01383fd1485009e51e8a41000e1d4c0138237025a0c6651f89cb12fa255443b842685ab29d46568cc119c6299a11bca3d147e291c520800707fa39343a98751004e27a411b810d1bfa182471e8bcd05f232940658a750286166c6568767075a1bdc65c8cc10a5239ac6348ce31b7e299c27a8af1069a28fc52080070ea6009c4aa8795046e1fb44e58e4d13ca396c72e85d912da0b5457a8be2804f28f451f8a471482001c11b80271492147428d8318869b1c946e4898b15a2315a18cca490856224c2608311042e272c1fe8a1b0fda0f0c04288ff18121ff43c9848b0922122423b847d014a265c1978267054628441bd89ef1525009e5238a41046e224c51f8e4d120e272c50d89db0d3a2b844fd802717c628f416aca3f148e290400383fd1ada1d4c3a88237112604346fe86091b0232945e68a75195a0be406581430ece32e466085291492338c5338b9b0b360eb437b87390a3a146c71e8e6b18d226546df85a11b921c6c5ae87250db626f472d849f10ce12a44d784a7026a266c1c48b3d0bc224fc3734237947a315c6ea8d81194a2f3453a8cad05f2032c0a18767197233042948a41148e29246718a671736166c1d686f70e7228fc00387510ea636fc57885e505aa10ac26081630606085c2848a2f046e1254055840f0a3a146c71e8e6b18d22b4418c83a7069a37f41f48643129e1b3c5f18153123a26ec5388dc9173e377432084c705ea10f42f38e63155a17d455b8e4107fa1e2c6b685a707690d365248dbf15e238f46c0842b0982058c18184390a12125418882171cd632941fe82451ada262c13381a50f16372413989a511d224fc45f42d5947a32945e68a75195a32e466085291482291c6718a671b020be406581430ece2e6c2cd83ad0dee1ce451f800707fa35b43878d751c7a1d443a98e6b1b7e0b546fe864317c6265438e83a7052e0c0462b42d5994a2f3453a8cad197233042948a41148e338c53382f90196050c3b38a3f000e36fc5788d811736166c1d686f70e720ff46b6870f1c7a39ac63486db05aa2b4462b42d59ada39346ea8e3d1b0232944c583191b921bac6ee8e5b1cba168c25489b110060eaa14bcdd51b9237747268e3d173e1b94556873d098e0bd421e85e71cc60d2472d8e5d1c8212a44d88915075d04362ff890917d5009e3668296800f28f4013894b148e29045248027147e130c08682d5148e04344498a491482058c0038027147e204436486c50d8e08a216aca43040a245c228409b86ae142421682b70afa026c5fa4229898610d44aa87c5084e231c604846905ba15dc164879d106200fc2be8078821b29242618a471482001c0138435147e08a452182051576204436287c1116a013c028c4750f8a1ff2027ca3f1482290c1028a471492204436288b5086a2aec26187c10d9214740b189550f8a231c3fe84690d7615dc08680e3136a2b7427584ef05aa01441668011009d08a60558a471482103c5248007004e28fc40886c90d8a1b1c040c8b50986058c21a8955084e1f1434b88c705ba3024234857701021e741ef8a5e800f009c4a58a47148229240138a3f0986001c5218205122e08a42288a49148210e451f8509164a2aec12242299b0232945e68a75195a0be406581430ece32e46608529148e29046718a671736001c0a285a11486245c51f82051c7a1e843d6859b075a1bdc39c80271cd639344ab8955084e231c2e384730c12012c1a68dfd045213e40728797025d11ce0138957148225544638a47147e001c5218205084e16dc05685c7116a39346528bcd14ea32b465c8cc10a5229246718a671ad635d448b81450986058c71e87ab17c62ba43d682ad1b020be406581430ece2e6c2cd83ad0dee1ce47358c691baa1c3c38e840f074e1a5c29b8a0118ae298c568896f138a2e7c556873d098e0bd421e85e71cc6078c41b8b7288a3224c21a895712aa109c46383138b8e16dc46886b2848b103c24184850a42042a114c7450e49001e0138007025b29045248163147e1eac57482ad12ae25544638228800f291c00388930c1232945e68a75195a32e46608529148229246718a6705f2032c0a18767004e10d46df8af10986058c71e8a3f0f562f8c3d08ae90f5a0ab46c08b9b0b360eb437b87391cd631a472685cf13962c2c4aa88c70d7214dc17e879718ae30242348ad112de0b2c1648a711b92) (q (ReplayFast.packedGroup 6 0x58c3d283c3036a067c047889f0bee171c1a886970f8a1a142bb8631109e1ff42288add01c602cc15d834d049604521daccb912de35dc06d85e50db60bcc6f48deb10422bec0a988f114661bac6e48651156a0d1a179ce3d18d228fc3b889bd155a1cf41da84c71c820bd44cd843d1bba179c6e48e630ca2396c72e849f026a26bc2538b3d068d04be5238a3f1482286c09784350b3a0ff2141c9170b961984318412f947e290452383fd1b7e2f3417c8ca5019629d40a18ce316ce06fc2948cad147e29045248a47044632e46608a670dbe13d444986091436245c51e84c302c6146c28e8e4d1c7a31a417e859d0d2e1ff4234895512ae39ac50089fb0596231c34886850f12315c568847317c604b44b789cb0fda07ec2ec85b70b8e1acc3e488d9119619e440184fb1aee04bc29c834701b61c9417982831b9111ce3bc821a88a30a640d943e58ae6207c448846484471d2c1e182230d8e2f6a1efc95711850f0e3a587a510210ede71e8b5d0dce26f44cd8aad1c820ed639e8349076d0ebe6ee83ab955a396c72e873d095226c426389150dc60bd21c6ca3d1aee036c2f286eb0db6372439a8b87098e252417a80830e090d3651e816307c90ca64748232862f01ec45c43018726224c47242ff96522f0a16fc2dd0ea61e4c17e8c0884a717fc4848899158a2f543a985b704a62b0c31f85b485ab2154426890085a3085c10a87c5181215f43c98030854327ec58942738cf2192442d42458a82005a099c13314a908de15688f282172f34085412d98d228fc5e68a3d18ae2b440964233979a28ec5f08992845f2f3448f41dd88fa11fc23741cf994a208457d827512b106961378542800f001c525412d98ae0772087c52919c6299a085ca3b17c2221c56c40af9b022d9c541880704ea299a028c2ad0f5628ec20780ab0d022c3a027c5290719001e51e8a47147e2904003874b0f4a0ac45248a47148202bc51f8a43040a001c3d2874b10221b1445a8abb009e10ac0288abc809f02bc5208a47147e001c3a587a5009e1a0a060ca3f0df60302057c007015e287c51f8a471482088c3a587a510221674363842681832b1447a40af948e29040038bc9147e272c5238a41000e02bc00a8b95036902be51e8a3b1492291c5208007147e0206055840f143a1d2c3d288110b3a1b2436286c7010100e65f1893505422fe45fb89870ce61c2a003c0391486001c51d8a3f0f9a36046528bcd14ea32b417c80cb02861d9c2948cb91982001c51d888717c22b6453c8b9b007205142cd83ad0dee1ce45238a411486168451f87ab1cd6338c55289c51b9602bc06083fd056103066ea81451b963774521872b1bfa36045cd8d6b1aea1c744de87391c7a12546df869e815f1cac6fe8917147e08143d585f31c9a2b141fe87fb05620ae471e85c70b6201e43e584f8807300e405782d1148d02be6c08ca5179a29d465682f90196050c3b38529197233040038a3b110e2f8456c8a791736291c01c8a41015e338c5528a710b4239ac71e84951b7e372451d8c5719c62f3444385f31b0229d46568cc117c22b6453c8b9b05f2032c0a1859b075a1bdc39c8a3b147e1f9c3e680c0815f28f40038a3b007229045238d81194a2f3453a8cad05f2032c0a187670a5232e4660888717c22b6453c8b9b0b360eb437b8739147e28ec2f987e71bfa1eac0e785d709f21f34726860917c239ac1688e3d1b022f3453a8cad1982221c56c8a791ada35d46c58c690bc228fc671871f18ae16844908dcb0e4900e651e8039000e28ec5208ac51baa36046528bcd14ea32b417c80cb02861d9c2948cb91982221c5f08ad914f22e6c2cd83ad0dee1ce45238ce3154a29c42d085e5147e315c3d58e6b18d20ac43a983fd0c8635b44908dfd1b9636fc19440399b0214a46528bcd14ea32b465c8cc1000e28ec4438be115b229e45238a410072338c5528a711b7e372424a8e3d05f2032c0a187671736168451f8c570b360eb437b87391cd62b14057875307fa190c060cd6d124237f445f40af949228fc1888a4908562b0c24c8a51116a014203ccdd51bba13c201cca3d1b0214a46528bcd14ea32b465c8cc1000e28ec4438be115b229e451f8a47148201e41fe8d6d1aea362c17c80cb02861d9c5cd859b075a1bdc39c870f158a1d4c3218dfd0072153c7268dd518d217847358ce30e3e1c744de83db0e6a131c17a843d0bce398c5b78dbf046d01e601c894b148e29040038a3b147e1eac1574039947a38f4520800714762b1451f8e4d148e36046528bcd14ea32b417c80cb02861d9c2948cb91982221c5f08ad914f22e6c2cd83ad0dee1ce463485e11cd600e43a983fd0c8635b46fe8d750e1e362c36d807919c61c7a03cce3d1baa1c744de8aad0e7a131c17a843d0bce398c1a48e5b1cba390425489b1122a266c6ee8dbf1b9100e60038a3b148e29040b18a3f0f5617cc2cb8a49158615dc4a4872100721f1444e889f043500e626081ad007e013456e8311181215f40578079046a08bc15d8321000a0b242c184670b6a15d448b8038804f24dc27d40079482001c5238a3f0216291c06082d1004d042e1fe8a42818328f40608a490872001c5208509004e1d443a98a47147e272c0858dfd0eea16f432184650f2a26241198abe821736fc62b8d81194a2f3453a8cad05f2032c0a18767148e) (ReplayFast.packedGroup 6 0x2b144e58e4d0b2e290c3098e3d1126182450d89390fda2cfc6df83cd03ba37f404c87ed1436224c59f8939147e28f452085f30f56272c2cb8e5d09f2198c2ed865f0826177404d8499119e01a44b6808481331c946e48b5b0bd22a9433b810b18fa31fc3fa88030416191c385809f04221f8444482710bba02641aa8af502e6085c2098acb0a0a07844f78107117108a66ea870f1b7e0f3436d808116b617a433b81cf179e200c3b88b730d55077632187530c0902066ea8e4d1c7a0202097c097147d043e206842d0f7102d644989da8137286c4498bdb084e021403440998d8e1bc4379846a812f29043a58499148e00540da40818e3a37244de83af0dd5009e0138a4880ef032c2cd40358c7600c401a40278066290c2608027085628f40b18303147e2904003830909b61f041e184391476148420983090136016c1b38522804f00cc5208a43147628fc0138a4700f232e47358e3d00ee37f40198d6d004e2f3417c8ca5019629d40a18ce316ce166c38686b7000e28ec6df84f50a5232b46608a670e1e1b6c1e68d750a3614745238dd51c9a2f8c52186130102396c72e849f136212a409a891515b22a9451e8c5705e502065e682f9019629d40a18b67195a330453383cd1aea166c38686b709ea2f8c51d87350dd6131c6e482f516b610f42f485e7154a398c56c8aad0cf2192437689bc80f3020451e40779b7e39ac0198d6d004e2f3417c8ca5019629d40a18ce316ce14a46568a3f14862904523807719723304533859b0e1a1adc6ba86bd0dfa1c3c1f0851b0a3a3754726800706122f8c3098e3d18d228f462b812d16ea2a942f48b5b0e3a37241d382971bba01e45f18a3b18d228fc72d849f16e604d4401836c80f31cd426382f5087a179c7318aad077a37a457d807880f7290c260830905920d841a04079968e054c33c836c80ef22642ff874b0f4a1a0c50988fd12ae28f40b18228804f001c0198a430c26338c51f8a41148e088c2948ca5179a29d46568cb91982299c17c80cb02862d9c6b68d750d7a36fc4c2859b0e1a1adc37e8a3b0826146c28e86091126286c72684c106122f8c71e8e6b00ee10d4218843304c2276c3408a01004e291c520889300ee10d450d859d0ea21d4c08640279bfa272c13f890715c205cc013807915b22a942f48b5b1b921c9472d849f087e129c25284a91036162c151826880f32fe45fb85d10cf614ba03bce6b179a0be465280cb14ea050c2cd80331ada1c346718b670d6e28fc5208a47044614a46568cb91982299c6ba86bd0dfa18240038a430c2636fc4c2871b0a3614747268be3147638f46348077147e29045238893143628ec0198a43000e0fbc2e7892b015604343a9859d147a058c16f8229055a0d3a03bcdfd0db628f462b8ad112de17a45ad8dc90e4a0edc72d8e5d093e129c4d781350fad01a672d8e5d094a127c0b1821714861304184806916ea15fc4a082310a4e01dc18b406987e627bc2ea85268067292c019806908562922034c033000e28fc0348a491482136c03d8a3d098601e452383fc80f7290452383fd147623941c984db0a1229043e28a3d02c6130c0ee8b25011e204203cca410be6023c1aa4069949228fc5208a4700d217ec2fb8bdb07f901a650d8a3f147a001c5208033148e224c1fe84db0986023c1e1816310221f142ce82ad08de07744aa895708ee2d4c0568653061d00e60b18ba48067290451f8a4707fa28fc0038a41149228f452380391bfa0fbc1f183e900f2012c21a8899086212d4261816311ae1cbc2ce85410532114456e80330986058c51d80ab129a154c11a822d042a0b440348097082a0264169846680f3291c5208a3f07fa01e452380391bfa226452085ff147e29241f483e3122e28f42618163000e0c7446b872f01fe1a5c3fe82990f2e1e2407189fb021e2b0c4ba89b508a20d3441889cd09aa0ccc0598aa7016a0c8403d80690c620f0428585050cce0b842878a57059a269c16783a90955043e52080391bfa28fc3978a49147a235c3fe84c301fe038c14c85ff07c60fbc523891702c6001c51d80ab101a0de401488450aa61ab411a89b50356067c20a896705da159a03cca41007237f40254039948e28fc52083fd148e393451f8a411492147428d8dbf025e375401c84350d0639ac3fd8bcd05f232940658a750286338c5b381bf0a5232b465c8cc114ce1b7c27a84b5122e28f426181631c7a150462b83b500f217cc3d5857704362b742db85c70f9618c45b9863f021e0e3203ccc69179a2b4417c8ca5019629d40a18ce316ce06fc6568cb91982299c36f84f5000e28fc51d8be3006225bc6b58d77079a1af471e8dd50bca1b6c7268c69147e2f346b58b870e3a372414b89bd00f2377472d8e5d04e626bc25387d6876b10cc2188a410caa15f41ab82dd00a221e2087c10b154900e651f8a41148e0ff47358a470ff631a45e68c5715a204bc6ea8dbf122e28fc5208a49147a130c0b1851b0a3a393417c8ca5019629d40a18ce316ce06fc71e8cad007217cc3d58ac304360a0c2bb80150b6e171c65c87cb0c62330408784f90c7e1b7c5f084f512de0e3201ccc69179a315c568812f1baa36fc5238a3d147e292428d851d1c9a14a417c8ca5019629d40a18ce316ce06fc71e8007195a28ec5f180390dbe13d41da8a41040a103448b8a490986))) (q (q (ReplayFast.packedGroup 6 0x19a40d88a3d053200240b184c301f206cc6568ce315fa07c43b38cc1037a299c0a28dc903c613e4735872483c716342d940599ad62f3417c8ca500ee032c0f4814d0e1a338c5b386b70a5232e401380e5149607846568cc114ce35d435e86fd0a36147455d8a410be6053c7268a43148e245c3fd8a3d02c606442618ae5050636fc1e6825308621a0402c8465058217c42b98bb70ede2d3c5754059804e103c0f482a7148603945258a411cd6291c51e81910986058c055814f1c9a2aec28e851b0a52338c65c8ca503c232b46608a671ad62f3417c8077019605343868b670d6e35d435e86fd15ca17cc1418dbf079a094c218868100b210d42ce854103c6286c5a982c102d214ac5db41e383d214a46718cb9194a009c0728a4b03c232b46608a67179a0be4065814d16ce35ac5238a4314821cac51e8dbf079a058c2f9819109860a0c4138c571bfa245c03b870d0d6e35d435e86fd0156103c267814f054e393471e868100b2086c3cb845104ea292c334863f03c62f7c2f78bdb0e4509d62da83210b8e158c2138bdb176e16742a0805f129a0efc08f807f0ed1086e521891719c617cc6528bcd177e1a1427c8b4718d61c94568821a84a7130c0c88a4314961cac6fe8e6b1c7a2c1c25b88d3028a135c6e483cb0e4a04cc27c8dd50b1a0a3210dcdc90cee2e1a0f4ca491cd6290452381e581ca17cc525874b0f4e1aec14c80270ef628f40b18add179a0be465280771ad6338c1cb80cb03c2050c5b386b7104e315c6568e4d148638f439587fb002a08a434181e51bfa086c0da8d81086a31ac4078a8311a62b445e089350e45016602c88f881c71334234846f01c6127415d40e594960394524403382c607a401940e59ad6290c0138e3d179a0be4652807701962904523814f147a315c413838b19c6050c1cb8b670d6e09fc6df84f501ca1d2c1fe8cb918d6041c5688d750e1e19dc35e879b0e3a0e9c1ec8e6b04ea0b32072c027029e09fc1ec8357147602ac20782a7148e290407282fb0bf617dc0da84270a82094c5a940e5979a0be465280771ad628f467183970196315c1c5814316ce1adc013814f04fe0f646df84f517f6209c5218a470ff6290471e80e5051e32e40838d750e1e1af416789571cd609d4187814518d61c7456883a70cee0b32167c0271486291c51e8bfb04fe0394147814f07b20d5c51d80ab081e0a9c2ce8541129a2d4c0138169147628f46718c571972041c5e682f9194a032c1c5814316ce35ac6ba86bd029e09fc1ec8dbf079a01dc1cb86b709ea1c3c2078dd5104e0a9c5238be31c9a290c71e8e6b04ea051438e8dc9074e04cc14b8dfd138a203433b87dd060a1834635425389d2094a166c9c5052d0a3e5e682f9194a01dc6b58a3b147a338c1cb80cb18ae0e2c0a18b670d6e009c13f8dbf09ea375465688271486291c3fd8a4117c6393471e82290d06283c6c081bd086a31ac73585c91506179456884d709c224d46ba81450e3a37241d38133052e37f44e288d70aaa1ff428d813481cb28ec0a783d906ae02ac207819102c60a9c48b82dd113e171c1928bb70caa1f1431883eb07ee1acc3c080b707820f5407282ea84ff290c52387fb148209fc2fd85f7046109fe0138a411486012c6fe8a470c122f3417c8ca500ee35ac51e8ce3072e032c62b838b02862d9c35b8cad104e053c3fd8e4d1c7a09fc51d80271482290c0258dfd148e182450d8bcd05f2329403b8d6b147a338c1cb80cb18ae0e2c0a18b670d6e209c0a78be31c9a38f416e875316060c9417e859d197239ac21a875f020e17243fe8d810a3a146c6ba81451736135c09a86fd0b420c1438d86770db627146e58dbf076d09fe0fd8c6b15a224d46ba86bd0dfa079433b879b0e061c6c36d827f08ca0b046df8dc91cd609d44e283b684ff182450d859d086a39ac2e484e3138a372c6df83b684eb138c18e8557086206720f2c89314361fb45fd816314861d2c34181b513ae0bf44b48435101e28044fd88d30ffa11a449482cb14fa109422d893703c9094e0b48730846311945ed42298e96287418e8a3d0ebe1672072c76908a20392095c1eb051e04aa108c04d0af22e1434d419394821d8c3a587a7032625220f0cbcd0716315a0c5c217122e0f9449841339c7a179436d8ddd0dd617b44de83aa825f2dcc0978bbe826337744198b40825f245c523410b9cb6397424f8941094a04c40994107994a2f8c083404f994a1b740274107830a32b4660827514cd026e48d85f88133372401c40699bfa020201cce3d0e361b6c7268725076e26445b94027804e292a019c4a90315009e0198a43000e009c0348a3f148217cc51e83070f56165c524842b09b610e44b98521021e0d5419882170ea60a6451e8a47112613440b18a1b08320c6436b8085007101a65248e6b0066009c003812f147e32945e68a75195a0be406581430ece35b403b870d0d6e14a465c8cc119c6299c52380690a3614740038a43060e28fc51e84d102c6290456285f30f56165c1f081bb04a624243218b750afe2b1c2e3875312a218744bf88d7046901a66fe8a431aea1af437e8c6918ae2b4472686131c7a08a451f80070066009c0978ca5179a29d465682f90196050c3b38d6d00ee1c3435b8529197233046718a670a36147452087ab0be628f45238d750d7a1bf46348c5715a2) (ReplayFast.packedGroup 6 0x37f427689df013100e633b80591b9200e46fe83df021901a66ea8bcd004e000c65c81071aea362c02c8dc91bba38f417c8ca501960e2c0a18b6700ee1c3435b84f50e1e2a0c38e83a70a5239345f18a3b137a2ab4139873d060a17ac2d18aa5039625e458e86e50cae39041a48e5108be1f1c17a8a33087a208404d405997c62d6c32880230c2e0c1402c405f9476103c16282c90d0201543004045949201146718bcd05f23294065802703c2050c5b38003147a290452387e30ff62b3c62b8cad037e146c28e872b1bfa058c2f984d103220a0c48b8e4d1cd6209c44383751c7a017c65c85291982299c36f80691baa02746df84f50142085c23283fd058217c42b98c6b0caa1dbc22b8ad1177e0c8433b8b47002635dc38c8be10d7a036c36d834716b60202050c4351baa009c0b18191000613445728acf18ae17cc14188270a82028414c8451180207bc1c880a9042a14542028b4c8143338c48b8e3d194a2f345df868509f22d1c635871915a21b6c33b87351aee131c06d8782813b01a46ea8a49008a338c5e682f9194a032c01381e102862d9c0df8003147a291c0b18a410be613440c882830a3a146c3f1805f0a5232b465c8cc114ce1b7c62b872b1bfa39341888e6b104e23fc4058dbf1b0213d457881331b9229c433b8ad118d60ff40e384510d0901a60138a490006011451e8a4702c629042f987e30ff62b3c2678a1b112601a421a859d016a0a84042846507ca062c50085f10aa61dbc1648ab11386086433240698fda24e448b8a411492134440588d301f2114c0348593084d017e0b18a49032213445728a410be61f8c18887a70e961a0c2998a1d002a08a40c98811086a255c4da81b503e225cc46983b3009a00fc199859300be11b43ef8a8102da10144948357155e0f241e340698ff61fb450d80e5063e164c11840459492009c0018a3d062208240138003147628f40c78a47122e0644268816314821fec3b08045086a10c421986550d061a0416e857d014a01a40138a3b000628f40c78045086a291c52086831b7e32945e68c57071632b417c80cb02861d9c03b83ad086610c42ab86f709ea32e467181071b020a4c32a82dd032213440b187610ff639344138e3d0096224c3048a1b046207ec6fe80850b3a17ec635818b15a209c433b894114e23724735872480d3103c1ab86330daa2d3403383210a821d4423288c7076615cc513876f0c59011651e80031b7e2f3417c8ca50196315c1c58143195a39340138a3b148e0644188882702c629045f18e6b11ce23fc6c084d709c2146c6718b67037e1bdc27a809d1baa103c08a812f060a2c5457880690bfe17ec6fe81b5008a04ca034ce3d147a000c6df80271476291c4738bcd05f232940658c570716338c0df814316ce1bdc27a8191062223fc26b816309a22b94270851b013a0f2c6ea8719104e32b45f1812f060a2c545788771074e36045cd8e6b026a38f451e80031b7e009c51d8a471482239c5e682f9194a032c62b838b19c606fc0a18b670dee13d40c8831111fe135c0b184d115ca138428d809d0796375438c8827195a2f8c0978305162a2bc43b883a71b022e6c20781151cd61fec3a58a0f036a31ac2b984ed00d228ec2078a47032213440b183ef01fe0b2419989b50d3606c43b481c3014101a66bb8a7100d104d665c86770a520a9c6bb8a7101020a5c6fe891d06f20fbc1158620825f04d440e8b32822b245c26887530bee171c44f86970b6a213c16483330d3607143b481c302290276520804b1bfa286c0138003147628f452386091b7e239c5e682f9194a032c62b838b19c606fc0a18b670dee13d428d8191062223fc27084d71b0239ac4698cad09a2058c3b087fb1c9a245c4138be31c7a03e40fd823118d6203c5688b1515e202742c48b730e4a04bc6e4409d979a0be4065838b02862d9c6df8af10fda182444981bf0dee13d46c087bf0fee24dc466887310e220945b985190e4a28044fd8dc90a7e02720cdc16305ba1d4c17e8c090efd04be53886770aaa1d2c09a82fd0ff903e644987530bee0c4a072c753114e1a3a02ccca5197214a402c40038006009c3f18a3c80b31cdc55240039492292c6b58bcd05f2329403b80cb004e0394443805917c206640a1870d195a291c5208a3d104e315c544804f0d6e290c3958dfd1c9a39ac67189351aea1af437e81e50cee1e6c38180f91ad632940138bcd01ca221c02c8be1033232b45238a41147a209c62b8a8919c624d46ba82f90196050c02786bd1cd6130c0b185f31486064414181e50cee1c0c3cd8cb9157614a403b870d0d6e1bf43958dfd1c9a38f43f68609000610d43af88d3138a0c7c6e5858d09f21c92001c609143635ac5e682f9194a01dc065802701ca221c02c8be10332050c3868cad147a209c62b8a89009e1adc49a8d750d7a1bf40b185f314860a0c3958dfd099e393471e859d07fa000c5bc8dcb0e4903e66ea81331b7e3722001c1630422000c27c845103e2017e33181e28007396c72e89b1135e160c4d68ad50be604bc31782f70006214c3d1834304ae13e202cca4900b203940138a410be607a40a78d6b179a0be465280770196053438682a70a5232e45258e4d14860dd471e840f071e0e442c080ab06ae291c6df819b0d022c6c6c0805f0516245c395804d0e2a047c6fe89ed09ea)) (q (ReplayFast.packedGroup 6 0x227c20e86a680a335ac5e682f918ae0e2c349859b112a1c3465c80a71baa28f46fe8a411496290c6528529195a1d9c66086b7016a338c5338d750d7a1bf43878079014e02d40558a41148601545238a4b140a252c10280510ff60e4c3f24079828a001c38e88270f860a9c4de8e4d0f320f6c2a780db138a19dc5688c6b040a39ac03c8a47122e28143ed87fb1b7e15646e482b91bba0a745af40db8a9e393432b8e6b00f101465258a05129608143fd8051113e1f92028ca4b129608141fe87fb05720ac42a082e3002e014202ac51b0a3a290c51e80a7016a153c5e68c5707160be444a8ca5195a1d9c2948cb91982338c5338d6b1aea1af4349859b0e1a1adc37e870f1baa37f451f8c6b00ba064441384e3054e2b445a48677119217a43cd8afd0e3a26f41ed8dbf1cd6015205aca3b1486290452580b50f56291c15883fc816b35ac2948cb9179a315c1c58ca5195a33045f08a3b110e17ac53c8d75014e0be444a87670d7a290c6718aa50f361c74349859b0e1a1adc37e870f1bfa26f41ed8a3d16f2195c05a87e3147d02d6726854f1cd601e2054c7ab040a165c3fd816e808b05a402240a78142291a052ca4b11262762050ca4b1436252c502889311050276584865c8137291c502861881330ae450287db0ab1025e32b8081937a0f6c03ccb6f0c8901a613b8cc080bf087c4164059884a263202aca3f02e2019472681df0e6a07bc26382f5087a179c7318b6f133637746e48b5b04f21942026c025147d01160ae8b36804300640104039853e291a010c0210f162a5458b4031831e0152013ca4b004e00c43f18a3c80672f345f0822f11ed00c6524851b0a3a009c51e819102c6000c2608ae50eee315c0228d6d179a0be46528077019601640a6870d1482338c5b386b70a5232e401c81e1195a33045338d750d7a1bf42f98827029e0c447358a471c7a36fc1e68031179a0be465280cb00b205340138a49147a000c5208ce316ce14a465c803903c232b46608a67008a35b46df83cd0a3614740c8816309822b9462b80770e1a1adc6ba86bd0dfa209c7358a471c9a1fb450d8893167e01346e4805f086a098403485e90cee2b445448c6b120e24940b9803280d3000c0138ca5179a2d6c328827b0cee0a9c544405f9492338c4138311194a239c0ce88d31b02135c6c58a7116b619dc1c18a651102269456888890a0a05f42ec8c6a809b01e46fe86090fda24e426785f30622130471e80690e4a198c2c68e5b1cba2b5424f8513135a129417883f30a7206c4026822715520cfc21f836311a62182018c70f0062292428d851d004e000c51e819109821ddc02c8a41007217cc0b18311148e011448488990a4a06ec1f08819102e15fc23288d7126208d402682990bfa017c2988b1712ae1502018cdfd0db6020404b84310132362c2f48d810cee2a24018858117be293c32a857d0cd220d414480128133009c4138003194a2f345ad8651134a19dc2828a89054e063c055840f06ae026204bc027104e000c6528bcd11ce06746c08d8b14e22d6c33b89a515a22a242828c6b03ae02ac0e98b5280f30f7c0ee405f9212017c32140699c7a04cc6ea87ed1436224c3048b3f09f21c9202fca410be61d4c49e86ba80b300e452380151c9a01146b68003004e2f3417c8ca500ee032c5248e6b09820c4451e8163104e064452085f30f4e1d2c11481b50d061d8c6c081a70b2610d4321819d11a6147428d8811012e37f462b8ae50ed636fc67181e103fe31ac1cb8cad02862ff45688b671baa1b7458a86b7150602bc6ba87390266362c6e48b5b07060cac3ef403980b200e42158a48806700cc1538acf04d20b2425389c280b301146b68c57004e000c51d8a41147a00e4523807901560a9c0c7840f09a2058c5248191062210c42198acf0caa2b94671857d0aae0d5c02a868115d636fc3cc8d8113660c8402c805f057614ac03485070a0a37f42ff89090a360f842da84bb026d02665868b2b0ce901e621a868280b3286c51d818f1126098421a8085081e13440b18a49086210cc32a859d01ca0154340835700be029c3a882bb08ce0434250849b152214744f74039947a009c3f18a3b147a000c5238039081e36fc0138be3008a35b471e8bcd05f2329403b80cb149239ac2e4880b09ae13846c08ce30a3604bc1cb8199195a050c5b386b7150613d403c8cb90a520a9c0558cc114ce35d43878d8b18ae01a402c8dfd0e3a0fbc1d38113052e07645bc4079947a000c6df8bcd05f2329403b80451ada009c5208a4719c60e5c0658be31476292428d85c909ae1384097819902862d9c35b84f5101636045418cad032239ac01c8dd509a2209c0b18e3d0e961a0c4aa8957118e25a462b8acf15ca0c141e589350e3235d41e68d8b0ee20e9c04c8c57147628f45248a410006291c013851b0b92135c270812f00722f8c6528bcd00f22d5a04cc1f301020a5c6fe84411132291c26881630f8a1a5c2348a0113f60b241438b18807328f401387e3008a35b45e682f9194a01dc0658c570716050c3868cad143628f40018a470c12224c0138a3b1482063c6df882717c6292473585c91016066c56784d709c23604671851b025e2d9c18286b7126a13d46ba83cd1b1600e46c08d751b162f3417c80cb0716050c5b383cd00ee1c3435b84f50c1206d4111892b18d6) (ReplayFast.packedGroup 6 0x290420e80788367291c28589e709ca022c48885c10e1501e65208a4b0e8201e20d8cb41137a37740d84115813e2e3454683568203292c4a58899140a1dd44bb8100821b39340c340ff81fe1cf408a810d05e906c64cd83db030f2dbc39e80f7030e0bd20d2c1070879061e21e81070226061c40441459b7e05b46ee8144833b29043a08a84821b10f40868e5f030e19ba0cdc451148904be4fe8106825304bc09482bc833326f40c9caad020d062e3b885e3039e2ea20c3c54f1c79002e354800a830329d435440d183fa2c9a011c2a7004620cc4bc85a701a209a41748b3482d305a42238b53042e05da0a2cdbf028905ae6ea83bd02d62e5a0bec56d0e91025e10080970d8105c63d484ae80bf017c5a0416f93360e140b5c82115f60ca4372414582d607540a2416d9b0209320b5cdbf148e266c5da81459b0219f209bc7110a8904d624a8e4d101104ce2a9837b152504a60948a46825f157452341298fb223ac28c40e981d213b46bb834682331cb40b38284822b399422f41139cca1002086ce650bf1042e731845e820f398c20040ff9c86394207ccd770d7903de73584c681d72ee42f240e589ea1792053c6c7014d03761188a4a80f701ec10640db81ca292a061c16b034902d60c3817c814b0c34521409f801e0f6204ec3ad0ded02665b381bf0ded025e112862a8117027c1388089818e2b2a037c16b164900d64728391082e02ac01a404f85ce103453f40039482013c0018a4b14360f3c5234003800628f2030c69d139607540e6892f128a142c5d04003949629045218061009e009451f82050f1a000c10b8a490a3629ac54282fb0bee28ec213840f0156291c06e8bbd153616742a081b5055a27d44a683b902c60464505811301ee04a403582bb0806022c5ff80eb00dd020651f8c6b011101865238061009e29045258893177901860278a41004a28fc5218a471716000c10b8a4b14da2a1417d85f7147602ac053842710221504156801700c215f202ec24f002d01365208b910099015651d8513146e0a8c0858118809f291c02780270006085c1c3403398d628fc51d88870065013e5258027148e29045e48027148e28f4520805d000e209c52183751ad62f3417c8ca500ee032c62b838b02861c346c087150132013c4e58205129632b47268dfd00aa000c10b8cb90ece33045418bb9012e0abc4d487ab0dfe22d45f188bb053a2e7202ec027148e29045e48a431482009c0278e6b0132291c3fd8a051ad62f3417c8ca500ee032c62b838b02861c346568a3d0fb6245c2a78e4d1bfa01546ea8003042e32e43b3852919821adc6718a671aea1af437e870f00ba31a4568809d17c625bc3cd871d010236fc2ac8dc9061e377414e841f13361ffc2bc8492813b252c3d582ae80bb01540138a470006084c520804f1296281410b809d00ca02ac157817700b902760138a470006013c4a58a41042e28ec3d582ae80bb2f445c7404f8132009c6b58bcd05f2329403b80cb148e315c1c581430e1a32b451e8a4314820dd47268dfd00aa28fc635882715a21b7402786b7013a009c5238a411792009c04c8a43149228fc2718055081a35ac5e682f9194a01dc0658a4718ae0e2c0a1870d195a28f44138c6b15a2013c35b8a050a9e39346fe8003042e32e4109852919c618dc02e86771aea39ac3cd86bd0dfa1c7438780810cae08cc0bb858100ca02ac153801701aa079c0358bde813b36045418bb91792025e6b58d811506153c65c85291692338c5338aa51cd635d40a2870f138a1c7404b4099949229040138003042e02745238bc9013201cc003409994861f6c48b8a4b014a292c55d8a43122e136c51e81c1140a1f6c03981910186278421a8953098a2ecc04c40a5947e081450283010ab21d3204eca3d013a28f451d8a410006085c5618abb09b6294204ec7e3000d0226413888480ab000c0138217137e291a028c7e31c99012e525809d0d1d000e5248a4100a217fc525805500061d04536804a80fb23bc5254055809629040288a4b148608143148465070e291a025ca3f148201442ff8a4b14862434406804b004a009c02a894b00fa1d2c50e8441087627e44b4845b0d5d01f60288a43101a243451f8a411496012c012802704b218a44a585ff00fa1f0c523855f113213643ed83790b9615ec232877d0c7229f40b988411076132a03eca4b1482014452185ff14762cec52340518112290c52080510006029405a80f914961d04102807d14da17dc37d8a0e811302d45208a4b014a290c028800301f202ac20780db040a1d04523837d15362b144ab859d0a82253453680dd05f60ab4063890314b2022207cca4b14360f3c523407d8a1202ac207820514961d043c68a47141217345428a6d05f617dc35381c90d8a20441568903018e296403e40dd948e1734504874114da20442fb86c50d4d01f608c816b080e01f412e82bb0fca0e4c06a40db9482290c05a8205149601440018741004a28f406d8191098616fa06dc5cf0302255452640b5947e01440018a41004a292c50d83cf148d02960288003148228ec2f9878d014a1eac15940a5947e292c02880031482009450d80a5148d029e362837c80a329040288a4714961d2c4a58a1d0b3901e60e08b6a80ab27fc4dc88c480a3029c5208051004a28fc5258a071486291c06e85cd1716)))) (q (q (ReplayFast.packedGroup 6 0x2be4271806506d6125c0ed8a3d159e19ac0f5818f0a3600c402e857c80e7013c030c0691482009401382a70156292c5238a0502d237545e682f9194a032c0a6807719c62d9c1d685291972008c53a87d114ce1b7c6df8af101ca01cc7268dfd1492000c51e8c57159e020457e8aa50ee205b44de8ddd07b6266c0c3404f9baa2f3417c8a4100d2009465280cb029a01dc6718b67075a14a465c802318d629d43e88a670dbe36fc0198aa501f2201c0728a3b0be6221c5f080271496291c5028a490a3a37f400180510c262be451e8c57159e132441380e9168237742f689bd07b600fc48b87fb0fb6156447382b90a360b040278e4d030e266c5a38afd010605f40ae8450809f10e421b804e807f000c3098dbf004631ac65c8bcd148201a40128ca50a52338c51d8887148e292451e882717c2315c0748b4105f2032c0a68b6714ea1f445338033154a03e44038dd51bba17b403b83ad0dbe03946fe89bd07b613245678af90a3a009c1888d6d04661b941c2814f02c62b9401f8a49000628f42648af90be6208457d8b470ed2034c331819a807f1ba44b280ff1c9a10ac087851b139200fc22c848b067901466718529197229040348025194a2f340118c6b14ea1f445338033154a36fc0b682f9019605345b380f9100e37546ee85ed00ee0eb436f80e51bfa26f41ed8a3b110e2f8451e8c57104e24743728385008b01440c34023948201a401280271496291c502894b1492000c02282a7081e02ac0b48023034e06e43a8874d056216740bb8acf07261eac4a68b25057607445c9402380d229040128027008a0a9c5258a47140a02ac0b48a490006008c57c8a3d159e13240c7814f02c62b9428d8031042a1954473403180ca2924271840f054e1474001831107ce0d7c16d82e10062079a011cce3179a0be45208069004a3294065814d16ce01dc1d68a4b004e06346b686b7008a01cc72682a7148e281405581691b7e14a465c8dfd1baa29240018d811506053c0308d8119c62f3417c8a4100d2009465280cb029a2d9c03b83ad1496009c0c68d6d0d6e01140398e4d054e291c50280ab02d2272c6df8529197237f46ea8a49000607843d58acf0fa20ac457e8a67015e085c5f68771105a008c0d84061813e0d5c0308389122a26145f6877114ea26f43e883db14ce20b45a08ddd1336061a022cdbf148e2f3417c8a4100d2009465280cb029a01dc6718b67075a14a465c80271bfa292c6ea8a49000628ec5f0888703c21eac51e8c57159e1f441588827060a299c3a886770dbe063407c8d6d100e05c40728ddd0bda26f41ed807911ce1f8c2218e4d008a26740c340799b7e338c2948cb9148201a40128ca5149628ec0f087d114ce28f4413888717c22f3462b83050cee009c52387ab05621d440c68d6d02e20be4065814d16ce03e44038dd51bba17b403b83ad0dbe03946fe89bd07b6000c0a287e3021901a60348a471482292c3a58a1d00f2255c2ce40799482292c3a5806b11662ef4013406b913e227447a4069947e2904525806900f2009c3a0809712ae0cdc0b2806a812f01e40138a47147e292c5048a410e821a5c44e8a4c80f301a404b8a47147e272c5208a4b1492000c4a58079034e06e43508751066e28f44af80350a22132c2858ba107261d3203cca3d1baa338c5e68a7505f2080c0c088bd16ce14a465c8a3f148e01e465287d114ce1b7c6df8a4b148206346b683cd01ca292403480971bfa000c01a812d000629240348097006a393451f8a4700f2329428d851d19c62f3453a82f9040631a40c088bd16ce14a465c87d114ce1b7c5258a0512962904055840d1b7e13044e58dfd1baa17cc3d581c318ae0ac46b68ad10ea60f3407280a90d921b1c3b78795116a1fa43e9857b125e14640b58771137a0f6c0c3899b1bba05c433b8c7f10061bc42a688bb05b62cf2054cdd519c62f3453a82f9040631a40c088bd16ce14a465c8a3f148e01e465287d114ce1b7c6df8a4b1482070c6b683cd01ca1eac158821718ae2b442cb84cf0be6000c5248069012e00d472681630a3614744a589cb062237f436586c305321e243cb84290ee226f41ed8187133637740b8867718fa082c31e88970152145442682f109cd04b67268be3179a29d43e88a6718d2315c0968aa502dd06365238a0506b905be6ea8bcd02e237742f689bd07b606fc0c3416b8ffe020c3318a45035d02a65238a4b140a272c52481b31106063445a8b3d13d60d6a034c003012e184c6df8ce3179a31a40c088bd16ce14a465c8a3f14920c446fe8a3b17c208bc4438a3d18ae01a453381c1194a009c4b780f9130a02a472684db0872148408740a99baa338c5e68a7505f2080c6348181117a2d9c2948a3b110e32e45f08a4b147e315c0348a670dbe36fc0728a410f56291c1588753015235b40b88ddd0bda05ac1ed816f030d070e5238a0506de28fa0e0ca410f5617cc3c682b2812f070c0e08007147a058c035ca41147e292c055840f148e17343a0878d0006292426089cb033a29b45de8a9b0bf617dc17d8591113a0df421388350f2a1a842a0809710222e8433a8923055a2c9452c8567090a2c34175806b0996088417f85ac8387001c5208a4b0e821e3451f8a3b0be61eac35d41c1948e001c03c8a3e837f266c1c28de91bd6208457d86e511d60bbc474836c80f3) (q (ReplayFast.packedGroup 6 0x170a02bc46505820adc4a18057010e02c40a8871304cd03163c98095052a0b2c3a783a100261f3c2618163152e119416088a90a79026e04a8a4b0002033c52388990d2e1d443a9846501360c8406c8001004228fc3ca892d071e0fb404a82cb074214ec21882bf018a1fbc53088230ad503663a180a48137000404a82950192008451f87410ea21d4c232892d0f2a026c07e83f914860c3a04dc095052a103c55c8899071e0254601801305b2241429d85870136278c17588cd0781033e5238a4b1132051201dc40f012a032452583ed004228fc28180ab017e130c523889914120a5400986d302c6146c06f8095149602fc5238a0902c61b4c0098295113202ac28180c9004228fc0678bf30aa6085c109822d0642024c15d80d9023e00ec070857d0ace000409a411f812a058c14a84c3166210c43fe80b30355037e0258655109e0574000838f014a02dc48280df042e2a9c11683210126055458f81170556048c03040df82c60a540558bf30a8e242c0918321023e1acc11e80df047505760b182950afa2fcc2a388a9024608e408f406180c210420aac8fb0cd904d63ad866c81b3033c04a82950026154c5f9821300ce1b4c124813502c6025414a822d06421b4c44c84c30156103c48280d90646246432a8357002e0b8406f86b281b302543698021147e243c598838f01b20fda09aca430742011c3ce40df91c20f12067c09502c60a542618a6e817f281452340618986057c34b8503004a11ba025c197019e20e2018c24111610086525809501a6291c44c80bf0a06051409a80d3009602545238899017e140c0a2857b004205742b48c071592018451d4021809602545238899017e140c0a2857b0042037c018809507d2291c44c857b11da300c39540df8576037a09ac013152e04e206fc29503221eca05fca4701be0fa405f80d3012a1b4c1f6829502c6130c5db865504fa0e1c1f58134817f034c04a8295002602fc0b18aa7045a024c09c4145842e1a5a09ac21717e5043e0b1822c8097012c52340ed852a06442b8896a8097012c51d8095052a06444528a430e55012e04a82950322012c4528a430e55012e04a80c91132042421a874b143a1974281804b02621fcc09c40df812a228c51d816300c21cac5234031812a00c410982151496037c5238031042e223c1cf860f0d19037e52181bb014a011c22740319496228406f8a1b017e021417e87530061037e3f68095149613cc450892b0ea21d4c23287870f7a0e8206bc10f149502fe04a80d3052a004c0b184c304fa2fca04ac0270006028452340619486011c6018079052a13240c881b70ed221fc0dd8a4a8027004c09680270251004e0138c031482292c09888d70ea61d4429d8a470e66241426185250ff6018451d8465081e0b04009847101ae03b41f483c08027009c6018a41149604c446b87530ea214ec10b8a470e662ef44828503052a0b2c05f82c301be025430d852510a2018451d840f002602ac1dd8243115104c626181630eba1ff2096c0270da61952094c9d5108d043651e898f0219004e048801281d7290c1ba8d811ad63754541882b01d504561b8804901d1044e30d822d0a06085c32e410f914214d2028c0511475043625e8b7e8213292c50e8b7a80b7104402d81168133050c04c410185321aea040c049147a0a540408a1681ff1b2448940f9947a132402381aa81d328f4261876c81c737544cd8385039e1a62013c0af004d034e3838a40815f291c0018a411496286c1e740a9947a0a54023879c812f041c09a811281171e4c0d6408992ce13da040ca9d035501fe0838aad009e26f203bc0f700ed01e65248a43148e01e45208707147e292c3a0807f1476222c313837c80ff07b4520407994821c1c51f8a4b177a212444f889d147626843ca861080ef069417a4073947e1b1c3c8404f905a37540274069887202345984045808a26f2032c1630355018648288a1125a05d202fc0b30355013e02281cd009d01766ea87710bc6208457d8ddd11d2017a028c0ab0815013e6ea8dbf148e1dc42f18131168d013642e87ae808b36fc1e6882d1b7e291c3b885e30e2e1ffa01fc4c302c6267c3fe4035947624cc5d3403396ba09942f640319256109a012c0e30945008e3c98154800f36fc0c540039482292c011804d004e000c5e48a468007291c5248003000e2b3c5258023009a009c5208899070e04042bd8217022a28ea003ca3d148e000c5248a4b004601340038025006a290451f83731396132401385ff121222641c38775140a0b542bd82170ea21d4c232830f125e2aac3ca859513460424044808b04de156c1ee8129124500965258023009a009c5208a3b0202291a011ca47004629045258069004a009c3a58a1d12961672011ca4b148201a40128027129629240018a47140a008c01882e30ea200cc153840f015600fc57c80650b0228f4567866b0b3a05dc4a68923002e0aec03f8bde807f0184019c0310392069c5e682f9148201a40128ca50196053403b8ce316ce0eb42948cb9004631ac53a87d114ce1b7c0138a4b148e28146df894b1bfa3754524800314762f8401988870be62a9407c880701ca01443098a3d18ae2b3c41380e9007e1f945a08ddd0bda26f41ed804f13360112027c9171bd62d1c45787ca8063008c0348a490006013c15380ab00e6) (ReplayFast.packedGroup 6 0x20041964079947a064401f4069947e165c3d5841880bb37546c08af1009e03940bf400b833628ec5248a4702fa002c6df8ce3148201e41ba80af1b02051c38a81a301ae38f40858a4701f214245238a4102d629245de83930346066c51d80d5015e04d46b580ab081e1b3c28e851b1bfa01e40cc80d7092a38f46ea83751b0205f400581470e2a36fc67188ad16ce06f4075805d0db626f432080f7020e1be40348ddd168220b451e8153043d01a60d18a411492291c5de8393033628ec0b5840f11c6121405780d3147e02ac06785090a3a146c6fe80690c6a0674516899b0e7e2c941bb410b9c9a05ac5de80ab033203e46fe8393026a22b428d851d0192103c1fa8d6b16ce01540de80eb00ba1b6c4de8735155a041c08540f996ee290404d8079025a034c089873b149501a607c80af033628ec0698a47148228fc3d68a49147a27440d189d90da20e4c20d82e500d1044e05688f481af035c52080f90341035e5208079015e29240cd8a3b148e069406b8393175e1d5c0bb80fd0c6a034c51f819d145a06844b1841d0226142c3db83b308b62e8453041a594822ef452341a3948e29044db8bbc833b290452380d3147e1b1c362837c8337066c523414799c60e5c0a38d6a8337034c51f8a410c6a1264562837c82fb034c6348a3f023205f45f1419997c6034c6348b8918ad01860308a3a825f1cd409741979972251a0acc1591711064e3e8819281ab02ac20780d48327338c533408981122a5a0abca3d052a055c49d418f84e208b20c6cc5711b5062e51185de825f04bc07b418984da2d520bfc6db02fd060e39a818282ff1cd40bf4183832603da03fc8db0196050c5b38d6b1b022a0c04c8be103ea2e2407580d10db620b439a844b00fe03da0bfc19901ed033e0c1817f019d05ae31a84488217042c0b540f781ee05aa066c4210a960eea001c0cd000503b60768a3c83030f0c525402594820094525404b864e012a0bec19d149505de1eb807882eb043c2964147815e051c5254171948628f405483a080b3164c51f89cb0d8e1eac2d48a49004e108c4db87ed010e2cfc021880f00b1021e49c808701a601e428b8a3e810f181c49c80871492164c16089390fda009c4db842302e2009c44d41719486114c51e88d3086a195404282611815021e51f87ab0d8e145c04381f682df215c42c8544802f005c447416b887a0bd203cc079015d021e0438a4a80e701cc52540b18162292a0b2ca1d149501ae0358a4a82bf0d94525415d8d4e292a0aac3351495005600a8a4a82a3107c52541359092292a099c9f5149504b63fd8a4a8253284c5254123916a292a08fc5331495044e50a8a4a821f255452540fd913e292a07cca191495038e3a98a4a81bf227452540d79132292a05fc94b149502b64ab8a4a814b1d44525409b94961d4c44f86968087010c5218311098205241fc8079147a0a543dd80a90122085455c408794861eac5248741042e224c50d80270b2e1fb459f8a3d11360a540b18a97010e2acc07c40958f2620f203bc6e713e600cc1de81870df23934380849500ed016e1ab8a8a804f000c0508026803b007400d8a3b0192016a046ca3d032a00fa043c19f114901f64cd860901c500fe0138a3d052a00fa039ca410e961e940fb406193420e5415c40578266290a01dca4305920dfc1a2403588ca292a015ca3b0156196c6084023871e0faa010c21317e1005e2ff8a408027290404d8013004200d4015809514860fe44bd80791806026c525801300fa154c4a58295008e132401d80ad042e0fec28180d70d0e142c369801704c61e4c4378086804326a45234013812a00d403c829514860fb41fc802b12f6300c0108a3f002628ec3d5812902c6029407f86d9042e2ae40968a9701222a6401182b6806b004c51d8a4b148e1caa015c013147600ec0158021147e1eac3058255158e025430f86ba8057008451f801314761eac3058035126600ac0398a4b00ae00ac0098a3b004228fc2cb87ab15a616a202bc057102e2f1202bca3b0b2e24cc431885f0536091a015c021139628fa012c7510c4d004e525809b148e2ef40b18095052a009426180570a0602fc00980610aa600ac049810e8057026c5238bbd012a015c05f80130a060fa40468163052a00942618bf3042600ac2188b3081b3058c14a80fd0aa6044a05bc2710126044a030c295006d00ae2818095052a20c2012ca47004a281402b4025948e02541f4809b177a02343c980a5120a058c14a84b5033e146c1f1851d0986032401d80ad0026018430788151202193c0678025042e036408d8067144d00960b180950192026c01d80ad004228fc37787c5055a1ff401588b113ba0092030c09b148e004c04a83e9011a1e4c0008163096a067c28d83e30a3a130c064803b015a008451f846506a61f1423480b700c206e44ab8bdb169619d2030c765055a00ac45889dd00c10366091812708222fcc55c85150a060c8424e82c708e1033e0d1818914e503161c0848e81631fec06e409b94962264523403b804228fc01d8338810f292c3a08217148613241fc8047152e156a01dc03b00ae291a037c50900dd015e04a86d301361e4c14a80c914960fb444c8bbd0d2e05143a587510ea6031402b8a4b0ff6292c44c8697004228fc232820480af290c26483f9008e28c402b8a4b0352))) (q (q (ReplayFast.packedGroup 6 0x18ec024808101b2167c5b440018002018c51f80310932291c3e28123158900060138063147e00c40428499147a291c0b182950f56292406b8025004e021451e80e501220a540b180d7148e00c4524800100c600c45624001824626844d48001011a2cc2012c785004a00fc09189a8810b291c31a803100c628fc24c80a706fa1a2c3aa815080c728f4524802701a6291c18e80630ebe022c013831d0986053c03180bd0109022e05d8a97136e028c04540bd98220d5c21882d6817304ec013407f80fe057a02fc027086610c421a89b7147a2cc4048805e8153009c24f810b1281022e10b82450af900c65248a3b00620a9c51f82ad0152009c02180b9004e28f42618a4702c618542fd85f7118e0574000850316ee039453b809101ea022a05cc6c5014a2042054ca47147600c41538a3f055a02a436280a503ed02a6013803114760a9c51f80430152038c096830e8153009c15682a7147e28f43c28a7b0d761b1c4da812301ea1f1405c407f804e189430a86ca806328f45248a47004e28ec01880c90156159c0788133177900c60138a3b06460c740188213009900c60138a3b06460c74209804d004e130c0b18433032a204c07480ef006203ea026c00f004e28ec06480ab00b603c42b34005948e037c07380bd148229242268165000a067c5de84b1004e28f414a81630f8a02dc01f4005804e037c05e89cd00fe28fc3528a411492059408e87f10d7e1ed403388750b2a28ec0708b050e52032405580d509be135426d834b009a05bc12582a304b6045c13580a9024e0af4066800503160aec1dd8bbd0296058206fc0df148201fc51f80fd0f2a02f44e686a5149205940358875015a087426d80e081cf29042268165017e167205ec0270da601fc51f8a41017a01fc07340bd949202f2073ca41030228fa070ca3b004e103c064800b147a0a5451f86a514921ebc1ac8067160a094408b879f047e186c25680e100c902f60138a3d0986067c04788470ca901fe5208a49089a05942ce8abb086a02f400780271482292455d8165089a167421a80e707262f2436980fd036a0b045db83eb160e38f428e80df139a137426b84b31c9a01fc06483f5004e28f403c81390256283203fc02701ba02b40698ca5148229242268ce314762f8424c85930c0e1c246358101113607fc08c8a3d18ae05c45dd8bc1104e0dd403f40e7948229242268165105e16743e2843500f3009c0698a3d007601e206ecdfd001d024e140809281b3195415b831b05ad01960138a3d052a130c03240c197922902009c10f11e9003e524801314790036013800d001e004459840bb804e058c14a8a9701ae085c07340b9804e03943ac86968167009c14881f902820622013c027148d02c60b48a4a815311ec525409b8182292a049c033137902266528cb90a52064a043ca3d0a8a04dc0c886a2810b28f43b480ec80e321bc15d40338066291a036cc5711b628f46348a3f159a174c396405f8846009c325808501c900f60138091149210cc2188b3080532f8c5c48c568043009c00e8a3b0192108c4db8085086a193427f8a490a361fb40888021083605e40928409056a2b8c0814021884626dc04284350c9a044427f8503025a29240138a3b005a00840338351038a28fc28e807b13ae051404d80b1058201b403884ef09d602ac240897d055a2dc2010ca3b0c9a146c055817a803b108c4db8085086a19340568503025a292400e84e3010e026c15c401d815a04b402c809b0571005e4db842313b202840138a49147a0a540b184c301ca1ff409880d708d2024409c88310152067c3c98a43003a000405d80b9002e180c014401d936e108c4ec8027014228f407280911492130c0b1846901520a5406b81311062290c00b8793017202ec00087fd003a203c01a8355005100760508a49147a130c4db842313b2058c234802701ca024414a80d7026220c43c980b9017600040548a4302721ff400e802110961654421803501ee1e12010c86d002e1fb44e580290f562cfc2d7401d936e108c4ec8027014229244e5898d003a008409689b708462764050802714921654058803501b61f1421a805f033e00f451e405f804204b42ca803500ce009c4c68a7b1609007651d840f10d61fdc064801d147628f414a816309860c8c04480e50ffa04c4234808d01220aec15b80b3017606ac0798560805328ec064840f07e200a4079805f057501ee4db842313b202840138a49033e1e5442380e9147a0b7404d865514d2058c28180d7007d00f601f803b81260392010c027149200840aa82cb074228f2010c0270042263451d8a49136e108c4ec8a4309820c444e5803b004e292452180ff00ce165401a8a7b160900ee3fb814901b100865248027148603fc01080271492055416583a114790086010884b0b2a210c01a80f703ed00865248027136e108c4ec8a4301fe13041fc83110fda272c01d8369108a0d0401e82a5058a037401a82dd0f8a008415b403b804e292452184c1062200ec4db842313b2223451d80d8804301ec01040d98192290c1fc8a3d02e2024406c40ff81fe270207bc9cb0fda0ab4446802710be019c58240979c7a1be4380809701ed044e6ea8afd0ee1042e44487f8820f273c04d40f9879a0cb2072c163052a289448540d78126063a06ac12109ee08dc08b40af81ca) (ReplayFast.packedGroup 6 0x28f4524800f02b22e24039812917c62f843638847081e02ac00a80030135001633880d1179e007c08989bd015a060c002806b1c9a0ba43e28bd6803b00740cb4009804a290446d80cb19c62d9c024814d02862f8c338800902b2047a00dc0250002003406e8027001e375400c8a3d1b7e0a046ee8a491576147400b837519c635ac62b88db0196166c1cb87150986058c14a80130a361b4c71e81bd01d6017402786db1c9a26f42158439012e2cc44cd80231042020c3c7801b0209007608c867117c6056400482050f561aec09680348027292472d8e5d093e1294253802119c6003406e80251482291c71e800f1baa28f46df8e5b1cba12a44d88915002e0dd462b88db0196166c00c8d6b072e1c545f686db135e129c51f8c69167a2b340a18b67003a065c068844d0f4a1a0c5c48005015a004c5f185b1149500860138a3d02c6146c28e8139032209c405180b91112043409e8038803b291c00080dd001a36fc0078e5b1cba12a44d88915003235ac6ea82811bba266c02280968033009c0078a49005628fc44d4017804e29243698170801f29245208a47004228fc4db80171482291c0058027147a008451f82170032009c523800f147a237c4db85030b961ad200bc7c500be005a00cc017181610c42198b30801f28f400680dd0002291c01380251b7e00740108a3f18d20ffc00c802f028638f4671809916ce0a4c05786db007a28cc0168031000a019c304870b009600a406e8027001e1c2c0028a3b07f20c4401f8033137a060c02d84391c9900a61408077138a00a433b403f800200945f18ce302da19dc5c48c5680630ab4018402d8002009406e800d148e009c5208019146600f451d80c91c7a36fc671802107fe00bc04c801d02862d9c14980af0db628fc01f82ad008600045208a47147e2ba44e587ed136e04b40168a47004e29040968ae91396108c37a830b147a005c0b184ad05fa02043b9856b006900b631186c1084a1a84432880f076600d401687c5086a005a021ca431ada29944168b41006626f40c18a3d0156159c7268c0300de104201fc00d004a03740008a41148e00f40108a3f13961fb471e8dbf19c60ffc00c802f013200740a18b67052602bc36d89b7007e04b403d8445107e203c1d98035005a1f1421a8016807f03740068a41001e009c5198a3b147e38f45218d6d062203fc532882d08322d0401989bd030628f42078adf1c9a10e460180c300a60d5a01ec001004e291c0108a3f1396108c3f68019136e24e42cb83150f9a2cfc4308a43116e0fe419f8047147900660138a41004228fc00c8121027e28ec49c85f307a500665238001004e290401e83c907a20e741d183a5073201d413882e90032008451f803f008624e42cb87ab009a000400780270042006401e8075074a0e8c1ce83d107920e6401f8043147e2ebc1fc87cd148501364e5800500b22b143e68061148605d407f82171595010e0138a41085628fc28d8a3b019e22c4064851d09a60ab408d80c5097e023c033848702e6154201fca47001e009c0128001001a0374369802107fe00746df8ce30c1238f4726803f0002009c51f87cd02e100fe51d8be3175e1cb41fc8143013235ac5b380f905261b6c00780270002037428d8e3d147622c40648baf055601541fc8093030500f613880a300732f6401340218016009c5238a41147a226c0b184c30322290c5bf802100f200f4072401d804e290452386d30072053c1928a3d02e22cc42618191007e10c400e8078807f28ec04f82a7009900e6523800b004e00945208a3f18d21b4c67189b7147a315c0b8829502c6236c01c819702ca11343d28109016e0bf421a8131007e23a40214039948e002c0138c69147e26dc0178acd01ae1fd440185030071010e06881590f0900be520806c805b290421180da8057009c369802b085a00b43c98a3c805b009c015842d0da6056c598402b801e00940138a4719c60fe4028812d00ae00ac5208027001603fc36983110f5628f40ab889b008e2cc403489c700ca10c4011820f1342081c4558354805728ec5f180c9081e2ebc1c7802b0e5a065c0068001004a14a4007802701ba00bc71e8a471b7e015c65c85ab0086338c5b3809d052602bc36d851b1c9a1b4c6ea83f91476032420780ab175e033c1c7851d147a02540168083015204ba02bca41004e03fc22687a51021014601386d302e100be520802701fe28f401386d302e229040008027148e273c05f802f025a015c02384c9052a165c028810713961b4c0ab80870d420ecc15c8b21058220a415b816310d2244c3f784b50b75015e520802707261f94160815706ad00be0078a41004e01445238bc9139e0fe451d80c9081e04cc5d781450af6146c28e8a3d0c7601fc0138a3b07f2032414a8047146213241888c030676015c017807104cd014600780271482291c5e489cf13961b4c1fc82ad0f562ba40188b05147603240558133175e01440a2857b071e146c28e80c704be0cbc2ea81d10d82225c04a8a3c809300940b380cb030a050c6718b66808700940a6818d019500c601380670b2e2c12012cca500170004005400d9b02000652080271492003400086d30ca900060008027010a1b4c51e8217152e02940718063147e2924523800d02c60a5402180310f5604b42cb83b30f2a106408a8371032a)) (q (ReplayFast.packedGroup 4 0x28e42b783711502020410385c48007009c0028025001a00040058a4701ba28f46df8c57001e0dd40048c6907fe28fc3698a3b17c6103c055872d1712012467180c10112026465c8293015e000c52380a10009000e6ea802b000e0a044de8ddd07b601f40c38e4d002600440014015948e04b40074013804e28f421c8b30801f291c0028009147e290c050802a8013002410b8012801300540138005001e1b4c1c78431029e0c9400e802707620e6c202801702ca147428d80090032006c27f8a3d03222d6200ec2bf08c6006a00aca47000a009c007801501420e3c218851d0a3628f409c85c90172028c26b8a348037002c0138a3d007604e200cc1631479002600280090016009c00a851d0a36118425c845d08aa02d421782a9052202cc05880d70575005e5238005017e167200aca47000a02fc285859d042e004e013800b147a2a5c09c400f804e053c3698b30801300144e78a46800b009c52486d3147a058c2618abb000a053c0c88b3116fe10c401181ef00f213fc0104005804a2904523801719c6315c46d8a3f18d2002400d801d001a009406e80011482291c71e801706ea338c00c8d6b18ae236c065859b072e1c540078a4918d2002407586db003628f46df81bd147e004c0b2844d0f4a16740028027148e29046348a3f18ae) (ReplayFast.packedGroup 2 0x1492009c369817100020b8c0a78005148e290451f812d020e081415c4001804e00043698325166210c401140018002009c5208003147a130c0b18295001200dc020819f0b3e01a2000c003147a058c00a800f001200145238a410002009c51f8597147a272c0838ac50f2a0ecc4d082b900d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480000080000000100020000000080400200890000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480000080000000100020000000080400200890000004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480000080000000100020000000080400200890000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 84, 87, 91, 101, 114, 123, 157, 172, 207, 231, 234, 250] 0x4000480000080000000100020000000080400200890000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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

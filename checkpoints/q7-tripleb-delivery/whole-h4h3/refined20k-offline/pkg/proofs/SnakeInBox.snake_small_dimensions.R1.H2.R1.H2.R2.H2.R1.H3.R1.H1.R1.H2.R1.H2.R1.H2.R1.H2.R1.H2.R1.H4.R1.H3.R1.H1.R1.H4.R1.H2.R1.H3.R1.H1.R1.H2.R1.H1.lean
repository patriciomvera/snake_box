import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x145e84286)) (leaf 0x15629c51883)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2bb)) (leaf 0x1822e45a899)) (.fork (leaf 0xda19431845) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c8e8)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742d855) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1546a128e)) (leaf 0x1722c454889)) (.fork (leaf 0xf21642b855) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x1722d452895)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 42 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 46 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c691520)) (leaf 0x10f1a5)) (.fork (leaf 0xae14c23817) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1d432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x16c6d129c)) (leaf 0x1762d459833)) (.fork (leaf 0xc217c2d81f) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043f87d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15deb4294)) (leaf 0x1622b45588d)) (.fork (leaf 0x1b61742d84b) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e43b869) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x184f022aa)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe61ac33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 44 5 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x148e8a512)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xbe1642b817) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec39863) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1686c929a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xba1542681d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1498e2)) (leaf 0x1d62b45588b)) (.fork (leaf 0xc21642a849) (leaf 0x5a034))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d639471863)) (.fork (leaf 0x15626c45883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 43 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14fe9828c)) (leaf 0x1111a7)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1508f0)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1181df)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x160eba296)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf616c2581b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32462845)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1578fe)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3a472865)) (.fork (leaf 0x10e18d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b635469853)) (.fork (leaf 0x1021c436831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x144858)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1181d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1d432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1111c7)) (.fork (leaf 0x1d61b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x156ea6290)) (leaf 0x1762b4558a3)) (.fork (leaf 0xc21642b819) (leaf 0x87))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x118a2f)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce39471863)) (.fork (leaf 0x13623445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14d693524)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xee15c23817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de39c53867)) (.fork (leaf 0x1a626c49883) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16f6d729e)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2b84f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1101df)) (.fork (leaf 0x2022043e841) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c4778ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15eeb6294)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c31843) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d2394718c5)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437869) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 44 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x149e8c516)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb594)) (leaf 0x16e2d459833)) (.fork (leaf 0x10315d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15b6af292)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0x1b21642a849) (leaf 0x79072))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4b817) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619431823) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1478de)) (leaf 0x1d22a453889)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1a433827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x151872)) (leaf 0x1ea2d459895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x161ebc576)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2b3)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239452865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1d439833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x146685286)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1e61d439833) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2bf)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0xba16c2681d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1488e0)) (leaf 0x1d22e454889)) (.fork (leaf 0x1b21642b855) (leaf 0x85))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc33857) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c31827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e195) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x152874)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1021842c851) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14ce92522)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x14f86e)) (leaf 0x1e62d459893)) (.fork (leaf 0xc217c2b81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x121892))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15e6b5294)) (leaf 0x1da2b4558a5)) (.fork (leaf 0x1b61742d81b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x185703604)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14968b514)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xee1642b847) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca592)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43685d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d895) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x15a6ad292)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1b21842c855) (leaf 0x72064))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x154878)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe61ac32863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 43 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 48 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x150e9a28c)) (leaf 0x1622a453889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1736df2a0)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xbe15c2781f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2844f88f) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1616bb574)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b616c2581b) (leaf 0x19222424809))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x18c7112ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x103163) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12681c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 45 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x148689288)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xb215c29817) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61dc39833) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11718f) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x165ec4586)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21742a81d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43d85d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x157ea8290)) (leaf 0x1762b45588b)) (.fork (leaf 0xf21642b819) (leaf 0x5602c))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33857) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x153876)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 51 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1468dc)) (leaf 0x1ce2dc53827)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2644a893) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1706d929e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1141df)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14b866)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b61ec2d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14be9028a)) (leaf 0x1ca2d452825)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc29833) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x14e8ec)) (leaf 0x1762d459893)) (.fork (leaf 0x10815d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14a8e4)) (leaf 0x1121ab)) (.fork (leaf 0x1b21e42c855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xe619431843) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 44 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15369f28e)) (leaf 0x1722a452889)) (.fork (leaf 0xc21642b855) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d432855) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2781f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023846c8d1)) (.fork (leaf 0x15224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346284d)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f81f) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1626bd578)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2b7)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 46 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x145e84506)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2bd)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xba16c2a81d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x148860)) (leaf 0x1d22c454889)) (.fork (leaf 0xb215c2a819) (leaf 0x5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39857) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23a473869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1776e75cc)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1021842e821) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14ce9228a)) (leaf 0x1111a5)) (.fork (leaf 0xee15c29817) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x109145) (leaf 0x1ee3bc73867)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x16ced229c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc217c2b84f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x2022043f879) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10d1ef)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15deb4566)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 44 6 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14968b288)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x168eca29a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xfa1742a81d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3184b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x159eac292)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xc21642a819) (leaf 0x6704e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e6f52a6)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1c619c32863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15069928c)) (leaf 0x15229c52889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1d439855) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c31827) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x172ede2a0)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846f8dd)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43282d) (leaf 0x122894))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c4688b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1616bb296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda13425845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10f18d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c434851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227448821) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 45 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1448d8)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235469855)) (.fork (leaf 0xee1cc31833) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xca18c22825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c718a7)) (.fork (leaf 0x11518f) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x165ec4298)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0xc21742a84d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0xf61b43584b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1576a7290)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xf21642b849) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17aeee2a4)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619c32863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15623445883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 51 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 57 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14685c)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x110a1f))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822f45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16fed829e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfe17c2d857) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1121df)) (.fork (leaf 0x2022043c871) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xce595242))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15eeb656a)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b616c2984b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1887092ac)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31823) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2744680d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14585a)) (leaf 0x16a2b452825)) (.fork (leaf 0xee1642b817) (leaf 0x112a23))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14e86c)) (leaf 0x1762d4598a3)) (.fork (leaf 0x10615d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14a864)) (leaf 0x10f1ab)) (.fork (leaf 0xf21642a819) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3b47586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1c61ac32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234466851)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x152e9e28e)) (leaf 0x1622a452889)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432855) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1518f2)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8d9)) (.fork (leaf 0x13224444809) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17e2844f81f) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1626bd296)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21742d855) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2b5)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10e1a1) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 46 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x146685508)) (leaf 0x15a2a4528a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1111d3)) (.fork (leaf 0xf61dc39863) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x63e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xea19431825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1566a5290)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xc21642b849) (leaf 0x7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc2b837) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce18c23827) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23a473869)) (.fork (leaf 0x117195) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1528f4)) (leaf 0x1ea2d452895)) (.fork (leaf 0x10218428821) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ce394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1e638c69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 42 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(finish h)⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 47 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d69328a)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14f8ee)) (leaf 0x1762dc598a3)) (.fork (leaf 0xc217c2781f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043f841) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1161ef)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15e6b5568)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434859) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x15687c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 44 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149e8c288)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xb215c23817) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1696cb29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f42e83d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x120890))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744d88d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15aeae292)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xf21642a849) (leaf 0x73066))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1548f8)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xd619431843) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2444688b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e899) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 48 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14785e)) (leaf 0x1722a453889)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a25449815) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x173ee02a0)) (leaf 0x17a2d459895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846f8d1)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1942682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4781f) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x161ebc296)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18ff1862e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10c163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d2394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1d439863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x148e8a288)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xee17c2c857) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc31833) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d86a)) (leaf 0x10e1b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021f43d83d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x149862)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1b21642b819) (leaf 0x5702e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xce19431843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 43 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 52 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f69728c)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x150870)) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2844f897) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14b8e6)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1b616c2981b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15787e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 45 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c69128a)) (leaf 0x348390560a814a28842024)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x16bed029c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x10c15d) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3584b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15d6b3294)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x106a0b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x111197) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xe619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 44 5 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x153ea028e)) (leaf 0x1d22a452889)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x176ee65ca)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x10aa13) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a3144684d)) (.fork (leaf 0x10a16d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14c868)) (leaf 0x1622b454831)) (.fork (leaf 0xba16c2a84d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2b9)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1b432863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 46 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9f61e2827c852b22144408c6480ef313c62982950baa09dc1cc823100ee0bc602b81148457280c11542e79336044a170c99d15c62dc216fcca3046d0b5e5a08b4518c900de01b8c4a85a72b6c56c811285a30e7462942cf9d563b02143c4cd050d03e607680f9138d0b0e627823b194a083215ec2e3029d0aae857813521610aa665a82b0854f135431442a5a012111480542a3a0fe42045a48b4b02310a86174814e853f3f8c7fa4299a08604bc8224293a1a20a4a14bc2e302910a5662985d5073909be13790da852709bc86c428d896e314a145cc0317f23192143c6350c510a165988c5685070c7c62a427f91ee23c2075cc4d10e203ac437427d8c6a188a13cc405198a101a13bcc4f0baa083213ad07f0ad24202139d0c50c7e431a137d0d50272435a136c99b140225844af426b933e29c212ec9ff13fa044a11dc23b189d096e2958cc50a5909662ac8ccb0ab508b64558c0b11cd08ae50081128453267c5b942278742314a111c1390cd908861ab8351021d087e08f88a3101a201210ec1ab0aa5086e08f880d1096201210cc2b919720aca10bc443087e0452106c235189d082e5ee8b99185d0826480888312a1081e56f8ae102250816342826703ce0aba101c4cd0c5508061f183e5021d07fe327865111d907f60a98155022907ee30f81f987be0f7408741f787a60f4408741f5a1ee441a0c0c1811eb107ce0c08f5683e306047aa41ef83023d4a099c1331cd907b60998e6a83d704cc73441d58266399a0e9c1331cc905760ae8e5e83a3057472e41c382ba396a0e0c15d1cb106fe0ae8e5682c3058472041bd82c238fa0ddc1611c7906e60b08e3a836f058471c41b582ee376a0d9c1771bb106c60bb8dd6835f05dc6ea41ad819236e20b4c1691b51067e0b48da682d705ac6cd417982d636620afcd8b02f2057c6be419b82f235e20ccc0b9032712d40a2419187b2043a0c5c3370731061e3f287e718c9014e029810e830b3dac7b681838672314a0c0cf4d00023d3a0bfce43103639120bec8f511ee23e447d811913b22774632417b8462313a0bacc4f00da314a0b3c095011d05965718ae50225058671a811f1c6d05767298e550287313c0d6882d18ad05067218ca11c8904fe7378e710277078c62741339cc2049473140cb8266382a005c00b1c36382c09d800b02c605dc70d80cb1b96376c6f6800b1c3a380c6fb413b9bbe325c6f040cb9c1637046458dc2801705ec06581771bba058c6e781751b7e05a46d7813b0282050c0ae8161027e002c88291031a7d002e0058d4c827f04fc6ad416182ca35920aec1611ae5050e0ae8d82828305046c9413b82ce3682065c17702c603240b4816b1be237cc6ef8de11bb6372c6e68dc11b7636a46cd813b02be050c6bd8d7d1aee35ac0658d688277362c09d8d8482f7381c6fb417982f2359c08d8d6882f3050c6b541779ba204846e94163819205d46de40c982ee05e40b1815f028636346c78d871af635f46bb8d6b019235a20bcc16b1b3905de0b48daa82eb05d40b581671b3d05d60b48dac82d736540018d9682d3368c08e8da482cf05040b18d90828305740a08d8082bb05840ae8d7082c305940b08d6282cb05940b39103220234f20b3c00b1a95059609f8d5882c705040af8d7e828305740a08d6e82bb05840ae8d6082c305840b1910121fe34ea0b1c00b1a91058609f8d5682bf05040a18d6c828305740a08d5e82bb05740af90ff21fa34e20afc00b1a8d057609f8d54828705046ae814302ba43ec87c8d3482bb002c6a14143827e35420a0c141028643f487d8d368287002c6a241419aa604fe6238d4e8017310c6a04009801233b4005413d801233ac0054139801233a400541358012339c005412f8012336c0054007801232fc0054005800a31d40034125800a31cc0034121800a31c40034003800a31bc0034001800231b4001411f800231ac001411d800231a4001411b8002319c0014119989231146304115988e310c62f4113988a312462e410f9886311c62d410d801631040044109986e002a081cab3001503fe4c8800681f3256c00140f592b2000a076c955000503ae41d800681cb1ca400140cd8e36001a065c6c9000503263638002818f001c3628004818b001c36180048187001c36080048183001c35e8004817f001c35d8004817b000c35c8000815b000c35b80008153000c35a8000814b000c35980008147000c358800081430024355800a813f0024353800a813b0024352800a812f0024351800a81270024350800a811b19ac004408b8cd20022044c5ef0011021e262800881070d3400240818696001203fc349000901f61a2800480f70d0c00240798682001203bc33d000901d619d800480e70c1c000407183860012032c1c1000901860df800480b306f400240578372001202ac1b70009014e0c2800080a30604000404f82f20002024c0cb0009010e0648004807b030c002403b817e001201cc0bd000900ce04580008063020c002402f81020012016c07f000900ae03e8004805301d4002402780e60012012c0330001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6dc1558e10846308c4139433d84620cf219cc3390679104e83e908c882341ec8464407a0fa422a1fed07b21150fee82c906a87f3416483443f7a04e07c21fad00720310fce802901887e3401c80b43efa00a405a1f6cfe31fed0fa67dd8fd087cb3ef47e943e3830a3e920c0cf1d03010dbe78f818086a73bd478443459de63c221a1cef51e15002e0058eb88683002c75b415f8682057c6f343419bc637f20dad0df036907b686e81b483a3437c87141bda1ba438a06cc0d91d41067e06c8e9e801703640058ea282d3067c74340d9868206f40f681d101b205a47274341833e3a2a19fc19f1d1106d687081b484df434c1374273a18609ca19ed0c104e50cee85e836e846342641184339a12e08c20f9d09303e507c681a81f083df40cc0f74299a0620a6419e903c85330a6482441859ed206120f5cf6703d507567b281d483873d840e141819e5e06020e0cf2d038106e679581b8835f3c9c0d741d39d2a06fe09f8e80836f38940cd413f866a04fc0e981bf1c8e388c0db413f827e39ca19ace0d0557378c6fc41799aee05e20facd7502f106d60fa81b5067243b20dac1b521e907d60fa82ab067243aa155c1b521e508c611890ad0676428a118c2ab216d07ce0f990ab067642820f9c2ab216907c60f8833d208107c614c904c83df07bc19e903e83df0a64825418583de07c40c28f7683e30d047c241ef867e3e4a0f5c1eb03de06147ba41ef86823e0a0f5c33f1f2107560ea81eb030a3dca0f5c3411f01075619f8f8e8387070c0ea81851ee107561a08f7e83870cfc7c641818302070c1a98f3c83870d0c7a541c183e607041a98f3a83830d0c7a441b983e206e41a98f3883730d0c7a341af83de06bc1a98f36835f0d0c7a2419f833e07ac06c8e4b0385067e09f8e768337066c0ea81c1037239220cdc13f1ce905e60d78231066a067c0bc819b068907ee32681fa86a3315c3268350864b0004192432387c60c8a153c635054d0f861e2863504fa32e431442fb98aa159c17d43b3823a02541e3808e8313047c0ed81a9031109b6000826c826b171409a856b076617d21eec439191210ca15aca6f1a0229da158c2b1195a0ad21edcc5111a633dc468408198aa01ec040852a838b04942b381a3047e06540e243d98c5232e4311425b84b63152067c121019d0f4e2a98c56879f233c62843b1919a31421d7c00712a10eae000895e87532cb462b43a7966a315a1d1cb2f18ad04e609c8c26874304f434c41298252312a1cfc1210ee10c2e000830a873b000c391412f825e2afa1cdc52718a90e6608f8188872f04bc2644395824a211a1c9c11d011d048e0918c4a825b04b46254127824e312a095c12b189500d608d8034846f08dc62743918a5e31521c7c52518a90e2e2958c54871314a462a43878aba315a1c2c55b18ad0e0e09281c4870304d42fa42338466313a10ac2151899083e1078c4c810b000c042421184223132109c21318990dfe08f880485f3001c17c437d8736314a1bdc3a318a50de61cc8c528013002461c41bb823a1caa0d8c0090d3d05ae2b5857118c5013602686ed189903660dd80d91c52388470f815b189503660d88c4b1bee37ec0b58ddf01b237821bbc36506d6043a1baca6d1a3e29ca1b9c4d9021d0dc65bb8d2116dd0d161a28d8884e709cc865436f84e643220d8c1b11c290cd619a8db4846308c46e2436d8bae17146314361a14a2e7c853435f9f7e0ebc7e0435d9dee23f477c435b98a223dc40988d286b34024523900a86a73ccc1778f3086a30cdc2ae42398472313a1a7cbdd17b231921a6ca43147e31921a5c5d5039a168a1a4c9a30dbe271a1a3c84b10a2044a177c2ef189d06ce1348267021d06b61cf8c5282ef214c42a811282c7155c62b41618bb60c420aec11b0da5053e2168ff8828320a447b88ea826727bc4f5811282630524644814e81ef110421e8c6281973efc1df8fc0819329c46918a6c801705041a3813302ba05a47288161036606b400580c902c605dc7188e1f1c66377c6fb80cb1bbe387c6d880f71895032e6dc8dcd0196377c70f81311b81032e6ed8dc91bb237bc70180cb1c2d06b60d68de91bee37fa0d9cdf70366380c70c800b1c650d1e09f8e7a82833a3c74683471cfa050473f434782d239340e881ed037b04fc73c4169837a0d1c0d88e1902d206cc70243479c5e06c47098e0b1c5a388464e8e1e836305a46ff8df682d7057c6f2416982be06b46f5415f83620d1c1a4816902d60d140af4349866a36da1a3c2311b8d0d166298c4f1b0e01bc6c243439e7e001c7a043419ef200147bd433f9f0e26a47c4433da06e0a3481c433ba1362e3c84e427384e6315219cd0e7027a43a20dad0ef001243c20d9c1ad1bde06d411881631b9506b60d98339066a06b219cc2311b910cd66d88db30136312a194c1a3047e08e211acc4f0486017c10642319b8202ec6e14057989e08c402b8234864f048408a432586620d9418543238e6a1cdc625863509060c54200432191a2314218fd07f0af6420218bc0b1022906461ea819086230cdc2a9430f90e23132186c06907310c2662a85ad09ae149a183c5650ace0452182c0db01be043a181c4f109de043a180c9d713c2046217fc63509aa18aa17eca5514ae046217dc19504b50bde17181c904310bd662b832f0aca0bce2ae8ca50aad) (ReplayFast.packedGroup 6 0x157663185c9048a0832173c9a105cd156e0368c4e8ab3188466b86268a93313c0f08548834b1e4c3c882d282e7315c2b381a502c504ae0958c4a82df11d40b78173060d01fe03f81148aaf3b8c1ae8eeb1e0106de6258df7036d11fe0f9851b08fd0ca61948c4e82cb05944d283aa8aab27dc4fd81128aa727ec3aa81ba82d7055c0ac816b03f913262d484c885a30f1432982fe856f0adc64882ae835b314c0d68cc705a1111619883c30889154608783050069039e073854e841f3134160820e824700ac0178122832f065c40d8c4c8a9f02d41c9454d81a2034c087452f8ad2160c62b8115169214ba2a5c51b20c915262ea817a8a8f02ec2194545850614ea2a1c7930f22044a2a0c31b0a7514fe0a28c8f028d10165458a81080914f66068bd6886710d466384328a77102464184028a7325044734529989e14a429bcc53189e018c2ea82d1006209da04dc09b189514d644f8be317ad14ce4558c0b17ad14c60d483d28a5f000c08c452d930a0eaa295cc4f046e31f411c452980da01da293ca8b15021002292c2ef11dd148e174817a8a430554625451f989a065c108403b829200ec0a24197832e3152275ca1501361012234c79304550f062d2846881c70f0407184a909d5128625a80b9085d11ee0ab815918c5117e0418114882702dc1d9406f80de314a0dbc4ed036d0ffe1ff8cd308010d86545828d08be29da0bfcc5506c2104a0b4c17f1d26313c6268e7f048e05a474d8eae88ef0d8423b43f789420fda14cc4a105310cfe0bf833e835f12940d741d5894a07520f5c4a503d50f8e25283e282f305fc0b440d982fe036209fc17f02f204fa0dbc17f02f206da0afc17f02f2057a19cc361067108c61b08230867b0d8419e41f386c207ca1fdc47b07f50fe623d83f883df12840f741f1894240a40f8451d88f6415228dc47b20ad14660ed81df021d079e0f381e9021d04ae0958c770251145e241827887633f9c15283b08a2b078416e82b6837f05e40bf8e93037d057637a86d702b914461af850d9f663e547ce45099f923f2c1af8f95082d1416137833b05261412281c8e91a1a239a240c89918a10d065c68480833f23e43a688ea801705fc1a0819f1d22141c281800a833f067c0054507848e39f223dd04f08ae41420bfcc551c86391423d817f18a111ee0cb8c4c86c30d8462b847b189d05e60bc8c4a894312846254505a1ca06d2281c16901b113fe3c48751037503fe36f834901fe272202ec5cd0b4500de02e8037006905860b08c56850f193414344fd8bbe173c5b944fb891a124c63144f783c2078c5b84447847e111a27aca8b09060ad217bc0d505ed118625f8461022913ce6058ad717ad13c61468a9f08710cbe197843f07b913be4b08981075513b6710815b1c3d13ae241847889cf1e243c6811289cb044c169882b0435138e08881070801138603484db807e00d202dc03700b600d21cec315073913664e480ff138d0e76199830a81570a541ce409181560242268c64309a1134e47e81f489a318b431544cb8fc61f84632446588ca273a1dac3b5022913262d28c6289130b742444413a0f2104c23b84c7a10e422413a906d20e5095675282551d4d096662b81a30ace0962262c63b0445130e62888f90e7a07d21e7c63d07410bce23a82f287633fb47fe900e83eb31441d88d03079d057e6fb815e82f307d4026817889833a9443f8ea6897f02642218278848f3a941238ea6870b313408a842b008a08520b1cc5702c633241c244bb8176239a25cc2e3056512b657184ac85fb402417e900a896f2e345b844ad92ce0eaa255c36906c6043a163cc5111ee0b1a252cf5b05063d72250d02b092a40b223ac56308e9127e16282bf18c5126647a849888cb33cc4e6432191ee1192163cc51058e0b0419088131899127617285d903610e06129838089370b8c0a2449991f6319224bd001202502460488392891f0474087448b85c612260f082ae890b01ac2244481868e2dc223fd06508fb41dc843447ba14a177c8534477867207cc137833b037a0a4c0f644758ac2318a17bc2c105ed11ce47c811888e30b94631446f8dca2e344e48d17139511b647c874f11d903364b380cc88d71b640ae40cd938e03344e7434b8b5a0d2a234c5c10b45119e15f82d50431037606e80e1021d119641488ee884b0984212446396fe2de210acc4d041e327c10a4461863610fc204445d909a212408944598dbe057222bc4ed15ba315a13fc82904fd115648d884f122911463a688f9089f23c468488ec884b038c212444d8492093c10b42df989e0b7c106437389ae0dca224c03f01c2072c01a4447832a084a132c26504c6043a222c3150615110611f8243042d069e0d38398886313ac274810e885708fc12181148853137c213c6350c55109616e82c103920aea179c2f318ad108631f8c5484170a94809413d98ae158c3228386825b2a1c09e892f0415049e625812d1906049a20ccfc51fb5105e7cc8fae83873e647da41af835e070a19acefd1e210aae77e8f1684e73b4c773425f9da63bb20dfc1bf1d8108267418e9c83a73a0c74b41bf827e074c756413f827e06fc74c4167823a004c0fb8166827f06dc09f8e84811f047406d809504be023a003c927000e08220cdc92f027a2a3c5cc8bef185d057e0af8e0f03360cd471341b782be))) (q (q (ReplayFast.packedGroup 6 0x105a070c013001e10c2034c0e106d201a200bc01700260e620c4c26700260622282c013002a16420f5c99b017a146a0b2c0a5015a05920c2c1eb030906060c0818487c707ac1f1426f83020f8a0e8c26f03a106f613781bc87db14141f646518a0a3fca2ebc5051fe1036606c85d683833c6c0e0455f9d62157a2f9c65b182e315a267c9ef0be5069e26f81a6890f19c4243439d899e0e72256c9f3095915fe02281550486017c042457d8afa15fc0fe42cf859e315229cc7570a71106620b84191fdd191e0fe81488c8b072c0e3810e8bd717ac83f458d9122245223bc3fd1f9a11dc282858c8c7f2a0454f8a728c77139431046398c6a156231bca9f0bc511f61fe847c8c632a044cf8a768c532a7c2738a728423084c63b821082d305a42af458b8b16157a2eccfcb0bb1185e1ae8f008c2b11ac476439198aa0e4464f8388890f16d431884868c270b8c15d4487890e0b2c1d0444989be139425584488c1f0b4c1b8460388a20c8408c414199f20502300c3d7066917fe09280ca8a9f02542a74327a0fe420415185850b060c9a0d3c1c7034d0f1e130868706690e2e27283c6859f0e2c670838e848f39fc6268c4f1d26091c16745fd9502267c53745fb82e205ba2fccf19038117de757855e8be30f7c2f845f38e6a17ca2facfc90bb106661748198859f074c16745f3912a13fa2f8c0b5085d17ae2f59080872b23dc1ca451587ee15dc2f6408d811a0e0a226c2cf1db110e61678272862f085c18b4435889a1762145c28b17ad0cf62a590bb06790c5e21c843506560c5a0dccf150371117e21c851508bd0cf683b908703e60cf2185c331061517be5c78b788bdb0ff42a5847d88fa11da2f5c5830b0a04522f4cfef1ffa0a948074263815e052a0d3c263034d179e40983da8bcb2f8c27940b9817214fa2f1ca81133e29e22efcbef17d231921afc35f1f29177620b84188b97259c29645bb94a604e2284c893112a044a26dc47b026111367d58c531f3e3ecc2844009954a002219dc12102310a4e19d829282ff11340bf41bf8b76172c0df4477889a11da20cc4db08310fb626d83ec853f136c14f415f8b96057a167c5bb059d002e2dd800b1d923b82137c44d04dd0a4e22682928bb3136c7ef45d78b763b1a2afc5bb1d89141626d8fe088e718b4321862888d723dc239433d889a0cf428244558dea11aa155c273055606e203fc94111221152013c027005a0b0a017c049005e01fa259c4b30361144e289855e889b113462b90cd182e433a226d0cd0cb6433a129c44d04a603da0e7c1cf189d069e0c781a68b773aec2408ebc878f18d41e68620866b16ec30f41af8a9641da05bc335035d023e05b83c7011d174610b83c50815173e0ca8210827f172c70584ed027d17360898555075506de0db85cb9bbe03c46f045c79502171609982b48b8311147db45bf8aee11fa2dec99d1346044a2ddcce10c4914c644d889d022510c662b8431066e14c20c4c431031116e6429837e8b270f1410b832f086a02bc08a436f831e0e6a021c401008610220dcc593037106be2c981ae8383164c0e041eb8b260dba0c0c593030105fe0f5817f20c241721e9cc57066e0d4402c83d28b6318cc1d044898d0a1222292cc4b008a049a28ac439007a10ba159c06d02610aa615982a90a49122628a8c910911169e75288871d4d0f0e83f908116960f0a065cfbf1f82032c1da45a589ce044c4d08a74832f065c62845a1800a0462097c34d025d019603283908b3f267c54082b48b3b3efc1808fc086f3314c2ed806d06f1166e415837e8b332e3c4cf8b708b2f1e440bb44f3912e13ca10ecc570bb60872034c4af00d200d408581488b2b2ffc47d88ea8b273c8c1668f2081b303647498e9a89b73f5c1e48fd4878741fc1e1908087970f2c629421d98ae193c10e41d983b2136a2c8c54d02cd091605d8183147212d42174241848a0904631458f96f2342c5b74399836613941cc458d9fe2421c8009077202615dc2a5458b9cfe08246268eaf1d62091c74881d285530aa415945379822002228dc96702660eaa252c00103650d4e17782dd11d905d60ba817a84a7092c129821686870d4c1a18ef71df23bbc65d8ee287f7139431a83d887f3269c5b841f183e20fea0eac1f107f106e60dc81d481b3036475a43fb8a360fea0f5c51b20cd06160f584a5030a3e9a297c1eb1f4511160f58fa083df40940f743cb8bc6313a166c3cb059a312a1e5cc4d1262314203bc53700ed0dce1bb810f06e611121cec36307960e72270c9ed0a69111e2238c4c89b7034c27044ad933a12b2212c6870849059e0068166814702f405144d780ce136a1e1c5850a5d0c9626b83c3062a0c922c4c8950e5e1d2c0dd458791362034424837e84130cfc104458185de250410c4393912a0e4a2bdc9a7134a044a2bcc6850c4115de81181ee8aeb077c2b8c06b006915be343862488f3305423c8c568a7b225c29e456b8146044a272c4dd09be043a214c427085213740874479983230341ec84cc87271cd42a940f3895e11e2054c0f30725028e05480a3112613920a5c14b18fa05321fbc3f707f1136e06981cb09b515a62b2856318c501be0378c4e8a3b403c14cc51d203e0a6212bcea504ae3a9a14bc06d052d158e7df85631f8115967e08fbf0772314a1dec3b9077a318a2b1c3bd18a5) (ReplayFast.packedGroup 6 0x13341f0452b9dde3c121cec3cd0c6a0e743094287878a0a1a0b7c16f0a551aa649d89148677169c19d423b833a08ea0d0c1a1047e08e211ec063048608f22adc55b0d511b16627806d189e06a42ed817a80530f2c01441b18bc206c2361cb6f079605ea360ca711a4e29ba004cc0f128a2e740044175879605d235fc3c50cfd01065c68040840718d410146bd81aa312a315c25308b101c631a83c500e116ae2d585d50b4501c6329862a80b301c402c82388ae7313c12182348adb0c541b1416b82d615b42b9847a8be317c430685048d770f2c0d6467f8c6a1182107c11508560114107443b804219fa189c3c5042e10ea185c4e5021e07e4189830a84071934101439590260e5235cc73d073d14a62948c528d6f2b641ef4041933e1ada008c0df0082004211ccc4f0472320411d46b7909e187a1fcc6b5068e0fe44d3861e8d6b2b644d28b7887f30d1c1698b768677130419d818c86db06cc315409f9402280c115834707f1027604f809d06da198a142c28518ad15f62be847a83a309846288ecd03a11ace16283a08d63278c31842ab9dc60d74155438f890619fa17dc2fb071d1abe02f81308cd7050c2dc46138366184a2e9c5c30ba6318a0ebc6af0d0a075c62585d904ce09a462985d503b20ddc33546af8b5a3152184cc55062a0c22209c413021d0de662984b5066e0de20b9cc570c9e13340b940eb859a0b0407546a98286152234bc41f0a7d184e30986248d173154266838f98aa045418386a88203050c0d588e681f703ec080840080fb01f4041838e8cff312c0fe86970229199632186648ae331340ca823f04210bfe34282fe88b31a2c62742e785ce1162008c0110ae1198605686608c6f278c31b43cf879e313a2e5c3670cfd005e00780168b63124c2d843df93ca172a048c3df04d2036c04841098596042227fca0309fd10c621888ee80c30bbc030448586d212120ecc36b03b10626007818883d702940f5416594020592231c01d00320632223c023003e06321bdcb9b08c50a2e5c7844680e710ac1084053869e0a2a012c073004a014a113cc53044e32041bd46ad85060e42355c4d506950c3e443830e8d530c6c1c845fb839a313211ac063041905be62782e3046905b60b785fb02da0c1a353c4af00da00ea352c483012a10021c4c315071119764f1865c865b0cb462b468b85be08e4031868a805308e4014817a8c3f187c5b946a38ce208ce654823281cf025407346a1851a12a41ba4147896a051a196c32d04391a7e24c8891089d12de42784b68d3b0a9480944ff915e13fa1dfc1fd02d60efa22fcc5708be0452269c09b09a6314234dc10f062a0e6a34cc54d021e019c09842f180620bc2295cc4f085604540d1852a8d2f0264095468186ee1a0232dcc550b5a0dbe1b78c548a9f054c32d4505816a141226bc54d09ae153c0874695989e07342ea83ce8cb3050c47544a18ca61282084c493021108a6114861f9a622dc20bec69513a605f22e2c57b0b8915c628c85708807267c5388c4b0132101201cc039007a100a22cc11309ce1162093cc4b093e049a2e7c31d0815084e5c78b8d0425098e0a98262842308446264255863610aa03fc07f039231320c6cea51d4e313c12a818c80c302ec3e4814480ab0154030852a8b1b03fc08c457980da0b8c25a814888df085c29d43cf8486018c16f42bb989a085c22085ce821316d41e7407780ee135462a407780ee0d541b38c4b13522a0408482b514de19fc078869712ce1194036828d0baa0a5c0f0849b02a604dc02b8647076a0aea22ecbe30cb10b1e4328863138d0aee195837c821301dc1b389ef13d611744f689f106aa31440cd8c4b12360d941b589a90baa224434b81e10192163448a828d0d0a06cc2bc80b905de042430f842100da035429f82bb0be6130c323867101760b1c00288eb023205f42374697896a1e3c03680f10a86126c08f86908d2b12644ea817c8d271e3c2c6407980f20df2348c0b506ed117e18383bf865a0e1a0c8c4a900c601ac0c8845e876b0efc1da468f95020b9c15a407798960354347806d096a078424d8297026e054c03b406580ca0e6a347c78f109e314448d858c8ce30bbc33840d381a600d22c6c9410b190f563c7807e86c70f541b1468d85da06c2345c1a102291a060ec810e88e30b54238467f93522a0453b44bb9056161a126c2ef097506361268114802f06340ce801687271e441c94679953e1e3c1ba467780b201c42954671828605ea336c2ef064119ae18185a287a7315c32683d2817301b417480b88cd323a468888ea8ccf057408946658c96318a331c64b09651986103852c8c8f015c32340e198ae1934070407b8cc2315a03ac07500f60df2330c1a30ace058a05cc4b50171097e7668ed704be3142307c1770c1d0e9e0e28114850b0e9c68482848cbf23f4227413f989637dc09f45578036006400e838486c70d8c185442f806610ba0e8ced70aad06d60e881b48cbb1e3c31b465b815e053232cc2070a6507be80781ee8bb303542ec45e98bd207ba079c0d701e5185e2978fb68bff17fc2ce45b1859616c2218ccfb11e1097e12f861683db034421841bd837a07b232bcf9d0cab155c0dc461399c618822ecc2c10392184a2c8c15f03a5146e7e685d687333e541cc4431816a053220bd00320250e660e185d91f56)) (q (ReplayFast.packedGroup 6 0x1ec22f44b18c9212c4346406180c205920f4c1e909c3124404a84b6867f185c19f43e59f3a0f9226bc4dd0ad9097e161824304bd12ee4f685e487cb0b841f2423b847e08ea204c31d0c6a102225cc4a3072d12de18e863508010cfe28d8511067d12b6324864118c5129662685ad0ae10bd662b84cd05e912864298b70892b190c31783d888d31af414b409d89aa0272222c11302ee166a21ec2e305650bfe1e282fe81df1a1c0774437989a16b42b8867e8843176c1b74419973a14da1f6c0d509710596476816511d5032e0658c5286170a8418543e5867e0a867d58fb2816702cc03681fd01a20a820f4c011021d00de0f4803685a3098416843df8d0a13542d143bf91da19c433442af82aa1aba0dbc1b70abe3a4c0e940ef81de0b8c15743b588323ff2187c6e5061d0e7e2578c53189e1a9c294436d86da313a1b7cc4f00da0b8c02b436d888610fc315435798a60ddc1bc4343989e0b8c2a4430d98a60ddc186810e832701b40c9415f82be157c74985908303002c1048343036206021aac3bf18ad0cfe7e785d686233f3c328430b9f9e0fb2184c52f07c90b862978fb884e711141f240d981b23b6a104c0d91db9002e06c800a837f06fc13941b7836e08220afc15f0411083e0e4820e83173294629818b035212aa04ec3550b55024e049809c8443088418542db8b5a166213bc31118ad09ae1b3868884bb27b42f2425584ee313a101c3c5040500461ab8010849b1d3c1cf4245933a1ada00bc1db002d087e2aa8678840f03dc21941e794fa09aa0c0c5f90301073e5c681cb933e2dc20e3c15f067d06c6771835d0a55066603b85fa8253312c24a812882cb313c17781430d4503b61848680814b1e442a1857b0a59009632d868080270bb425e81b0801f312c1e28c53001e313c0368025096a2b5c4558c0b01e21e3c3c885430332098c0bb811f105616e40098197014a2b5c2708c50814b315431a8137022a31442c38599014a02d424d40bd989a31540c781c706de095410840a5989a315431a85710396139434d4025804a213c62681cf189e081c1e58c5300da315431a80ed0b6a16cc0528165014a3154012884f189a03b42db85b30b6a302c31a81cf189e081c5ac8b6312120f2c629806d015a02f425a8ad7115603c44f984ad07be259c0c181e706fa18641eb839115021a3c33b89cf1896098c1da4165878a312c29d80e508820832052cc55004a213c62680ed0b6616d46058c4f040e2d8c48480a5115603c4141825d02ca0f140f3c3cb18a601b425a8183164a0df4250843711ce021c05d87c1048a051416d866481db00944278c4d039e313c1038b631212079a012cc4f18a6000405680bd001e2b5c2de82e1096e2e3c10f828301da259c2998421078a313462a80f10f1e312c2fb824d0ae201941b68c550ae2019430d850500490db60e3861b09ad093662584b503fa0a5a10fc00f15ae02b405e85bd096e313462a82e1171e313c10383cb18a601b400080a5096a22ac60580f104ba087c3c784690a6605940cc8c4b08422c941318013049a008c03a846f0a6a3142126c1150ae2071c0e585f1021d087e0c18164840f02b405e857b001e2b5c5b7858f16f224246268b8f039e079e62a8ad71816079c4f9853518a1079e05e8c5315ae302c0f3846909dd079e62583c50c6a15c445580f10f1e312c09b81fd096a098c0cc8c51022a052c00180bb0c2907462b881fc801f003c6254137887e1502009c78f01e2148402f814b049a04c2007cc4f00261e3c078800f18a5039616d82ed06fd003e03381e5001e003425a837704c614a414b81370935004e628801303a2004c181878f0f221e4c1038c5101ca0f1434280f10976150c23480010a66043c2108c55094a0db40f384d1189e31541e282e3002e087c18d81fd0566314a10fc5f70a7610f429141d198aa313462781cd06061e3c07886350b5a07443c987910c6a081c455882b10a6087a0e8c5430002043c32d818f18a60c6c10884b503a1148e62a840f0c96106c0a5815703fa132403242858cee16142b383cb0509004e009801501cd117636581fc81cb31445f1845d01ca13ca22ecc510f2611721c4c38918a906660368198875f249c1d74233989e176c0d5852305d201b4119425d817a0974330446f878a11ba1d8cff907610c4632683108d53224448b86a8873f1cf447c8a45073d1b46448894108a10b4634282d08adf0f5c2b74523989e01b42ed85228667176c0c5421d98ae0ccc10e46cf86aa07842d5427780da09da22ec9ed08b91a2634480e28d9b2e6c5bf8b7a8a93313c036854886bf3eac62983e507d20d7c22246cb803a0cac189418b98a612a40c546638506271a21bc43707ba02ec2f988e68343313c0e481a08c4718946728622862f194c18b45cd8bc2198a18bc3c5062d164e0d08c4e8b1726142e6436186c204aa073c3c5021e06cc07343e587ca3eac7db425f8c9a164a123c1b70b16091c12f46c9863631520e9c1b703a51b1e03684af0a7d05460a980af02a1148e62781ab0a4517de011801d08dd0746131842a83733c340e881b885573a6c2fb41c183a2070212fcc511d9a097c13082aa8d1741fc27c8c5486ff03dc29d421f823e087c1bf810f189a065c18443a98042008c00e8c550c6a1a2a1d1cc57074634c41d440e198ae176c07046138c9a) (ReplayFast.packedGroup 6 0x572111c69504b108762c58112841f0b4c22240a585be0292105c20f1899081e33d84b083db0f1424a40978842313a049c097012503061e484ea80a319d402840378cde0302008c36b006d0036006801083af0cfc62941a3830e0eba02fc15500be04c203dcc570bb601ea039c31b00e5020e041854082d7035c0a98099029600f428b416398ae05ac2ed83550346058a0e0cc5709d208720d0c89106cd034e62b806d01c212d4326835703da02d422e40a5846e08340a182ef0a05019e03681e506d6034a032c7930aaa029202ac23318ad00ee1438c54800b001401d84d518a9001662a803b000a0b42028c5a90c7a124c359400583420f54002803b18ae1af40f082e318a60de43628691032500160d083d5000a314a027c2e318aa0f1433f80570cee015400b80670712039a002c2e30342019401d8c550382312c605891b0d7a07842ea832505660dbc25a819300da156c1a1825503fa02ec05a8005065608b4334890b08d60c341be804f00a202042ec8b8f061d070601d868482a312d40368150834300ec62681d682ff025413c406582fe0f54625803b0d0a315435e81e105c606841f086390c6a0f14321864b0512099c13481370382055c0ac81fd0992019418a81b300ce015c2e185d309f60e820e0c699062a14ec207841b029506860bf803b00ee314a0bfc03b18aa31343428c5306960d941b581b30c7102fe84380bf064d05be31a84f508c103062d785b08077030401d8c550c26315a0aecb8d02ba16320b4c011044100ee020803a819313042d382988077312c01d8c5480b32a6c53e8a708077314c01d80b9189a01643c783c50c6a04dc32980b100fe0b041c285710b2616cc2da82d905d609ec10340919ff2082a02cc059007631346298c4b0f1e0b0403f82dd133e024462a81a10aae0c5a048c28d0952032202ccc53007602e4625403b989a072401d8c570c9a314c19b85db078a0f74221843f02dd012e0c883328077315482e80912036088c1528ff91fce314c448803b12821b446258c4d01820f1410981c90582012c7ca8fab1dc60d7402c81691cfe05e410481b10382170428d9001202615dc005834507c60fa414f83ef0c2641b431a85572176423c1fb817f048e0cd431c85f30642152c23b847d003e1a2c237417f9f5641b47f390bb1ff20f941fa900105461a7405f857702fd070662681c10bb1088e048803b099e1e3c4a08891133e17f406489eb1416284c5508a9b02ee1a4c354861f123e2dfc24c8c6517fe04e44778b0b16220dc202ccc4d0392312c1608c530d7a0a6c11183c50c6a04dc02c4213817e084a02cc99f0c6a155c03684b500b2054442a8115051608a2111c0910076133c3c789411122267c54085fd019227ac5508a9b02ee1a4c3548229123e2dfc24c85df18ca2ffc477882b0b8a115430182d70b7502466258c530d7a03043438c4d090a0f5c0e486350906135c0d9856f0ab20e2c04880950766106c20586c900e5084e062859d0bfe180c13f84430be6151a039c50b0a0201ca105c20b021240020e8cff9054a0fba084c2a106210286010801f0032312c06b838e80b3267c25a806d189a05442158385042a08340ca823b00b200fc1e5821316f2115c1698389091d00ee62680a100763152050cc5718a60b8c0e484b504bd00ee0508c53096a01b435e849b016a0b8c01d84690182088c6258c4d058204240e842238182314c25a84690d7a01b4171803b093602d40508673051e312c0e8c635078a31340e4815702b204dc21581d1042a16cc01f866507f5028662a83c50182314c25a84690d7a312c050899f02b2055c62681c900da0b8c2e682f502121572050c0c118a6313425a846900da1af424d80bb133e19cc343867d189605640ab82e3039222442ae80a10c8618b42be82f5079210342fe8223121a197a17ac62d0c860f6422b82f50656112c1ee40b18162110c2194265802212441e28221002e19fa12cc3cf07960dc20d3c48509ae069c132841281830cbc020832f07aa3154629806d065e0b8c25a8c4b0a7e02bc62b85db109e1af415783070182315c19b85db08460e1c22b81ce8183073c22b82590181097e03685db0652097a197cc55065e12ec6258c5315ae0f1431a81370d7a267c62682c1039201b425a82e302a210ac1c2820d032a0f2c1098b7885eb31340e4843d00da12d417181d105ea191a197cc551896314c6268c570bb601b435e84b505c6054416081c90aae0c1c0f3cc57099a0d42063ca9b03cd0306197864c8047008c01080ca817f02fc060859c818b0314063859c8763006400d80ca85eb0f2c2f742bb98ae133417a825881fb315c26683d30d7d03ee1ff80fb01fa085214cc5a10319070e7ca839903860c420bfcc4d02fe31542fa804b0a19096612c81fd0a2105fe85d83b1053205fa025c3c50922012c2db84090aae0aea199cc5318ae19341eb83330952038419b842f0955148e2bb8521a17617b2209c0dd0825145605d8164877f22443a788f9077d14162aa850486670ccc629451185c61af4098406f80de050c11b45058b12044a23bd06d18ae16741e1847688633ecc0e98430889b305419043f59fce0f94800869d07ea1452218c44d0cad0d9e24c8430828b0d9c34186aa8107020c1c840e9895e12ac074803302890e7e6298367073d0126024827880f7)))) (q (q (ReplayFast.packedGroup 6 0x12d46294021804202e46294021878a315431a813700aa0014010800f189a315400e8c5308ae00dc01280390f26267c0368c15112218d401e88531212165c2aa844d08da13bc08c8003022a15c45c785b316f20f2c2da80e500ad00f63c88793006e003c6268c5500aa00740028c53133e01b460a84dd09be153422b82db06e215c402183cb077d00e662a80050c6a14ec007801d189a267c3608527012a139401f82c10882085201bc00f03923132010c01d18aa18d40078c4d079a008401286a509ca1214629402580e63132010c00f0392313200ec00f189a31540028c5300421e3c01281cd133e05141e2801d0d8200645458436803b00940078c4d039a314c62a84a5003a18d41e280830d2a0452012c00500422a7c3c78c550c6a0f140128037001e3134212801c806f110c2014025801e313462a800500aa18d4010899f078a020c012867913f627dc0bb861f171e00dc010878f00fd00de2b8820a804b003c6268c5518a6069c00e4021803a02e4629401d801e313462a801d000a18d43c7899f078a020c16080250132054c0508020804b00743c7807f00aa0014448800f189a314c60a8539028610ac171823880431b0435e8128803b003c6298c4d18aa00742d681d9004a315431a8c4d0042020c05e81f6804b31540078c4d18a600740e685d50b5a267c0028055182a01b41df8037094a18d444881fd007a1e4c3c880f1034a010c00c80e1004a313462a81cd0b5a267c00c80e1091a026425e836113ee1554107811f032e03b412d82110736029c12083eb0116033a012c14d0072029c1e883e7004900f60078c55189a314c00e8145133e001401b86350d822a2c032801901c203441e2803c808701540028c151122003c62681150856000c022851f041e27dc277805f0cda046201ec099189a16b40e6806d008609e418a803d08b6114c340818f0422090425e82ed0a7d019662681cd094a0b041c2401d98aa18d40078055000a267c081808d0f2203ec032801d063611ba032c005001e015462a863518a6267c081808d0f2203ec0fe80f1096a0a5a01cc1a501e230540a4814d05de02ec01c8503050620ac032410d85060872046c103011a04ac0468005001e313462a8c53133e1b04081863500da015460a8891032a08fc2b88b8f0c3e214c42a855514da0a3407d87550376029408688fd078a2a2c20084050a1e0e0c117869682570f14002899f0d82003c6268c55151618d4160855708c103ee62a8571171e187c42a82d301f50436334844f02860bbc11c4103801e0724626408d801e313462a8635079a020c02a800518a612bc06b899f011a003c0e48c4c811b02343c98791034a03ec0fe829681f7313462a8571171e2de425083cb043a19dc356408d98aa0f3462984af02d6003c6268635010610ac07d800f18aa267c02a8571171e187c002885310aa15540078c4d18aa314c4cf863500aa02340bb82d3043a26141418285072103ee1608384811b003c6268c550ae216cc0ca83cd090e035c24284830c6a01b402a8005182a224408e85530eaa06ec19180a50a2e04ac200810f0bc211ec287819d0119020e62a831b0105015662a8c57099a01540078c5518a6267c002810313f213d462b85db01f603f2081c00f189a315c1d48c550c6a314c4cf800500aa1e3c44889410eae0b0403f86bd02060f1436083d9151607fc47e81c500920e12081c4850d0e0e7207dc78f189a3154160807f0aad012604c80490255015662b8c5500aa1332070c01f08750156448800f18aa314c0028055133e038462a8c5318ae176c08140e1989a15fc1dd83b702aa090c0368c570bb618d413b83c501c212d419b810d01e215343608315151614ec07d841f044a051a086c15518ae14940a482c905960bb425682f28207315c0f3864d07a612d419b8313015e0c1a03dcc570bb6079c25a8263060d01566298c570bb6003c6268c55079a121c06b84af040e01540b5807b02aa0a5a03dc06d18ae176c1d48c550c6a01ec17d81150be619042d981c508f623f428a814a801f0f540074033801a07dc0f4400f8066091c08681e105c61af4002899f171a04b444f89f9109e2b5c3668b7b001e0e7c5ce86a90206014a123cc530d7a0b8c0a882e30d7a0abc086800518aa314c03682e309aa0a8403d410d909e073c17184570082315435e800518a601b42bc84b502aa054c29f842d00f500ce1ea8032800f0434265800683cb0ee41cb41dd9d4e0cec43084d880670b8c0198c530d7a0542019c3c505c600cc35e805e80670a4c629806d0baa315431a824718aa18d41498c5300da0a9c00282bb05260ab40ee81e518aa314c1b9803303250aee1508622848f015c09b81148463091c26381f3045a08c40da42a7800a314c036829318aa0a9c150c4b5085a14fa147c507055508ee7f682371ffa0fdc11d828e8537124425b429387aa010414942998d7a0af2149cc5518ae213c5c6899f18a601b427e828a851f0ff42bb833c8517315c32682ba84b3418412c428987de125c1fb852284f70c5429d4275846615dc0de847f0459097e24b85bf0459096682e8c55048e131c0f9822d037a08c6118841104aa09d483642558a96101a123c54b20f108ee8019014846f40041f9400b80160d12119d0bb067108b685d8292820729b40818a6e8377026c0dd415d90a2) (q (ReplayFast.packedGroup 6 0x13d42b080fd00c60fb465c82c5057e0a0404980270586127c07b80310971016e62b8c55099a18d413482671972314c2ed83d3133e079c5c681cb09ee0ddc192837300ba0c1402d850f08dd01963c480ad0aaa18a40dd840480c305e402fc2f71cf901663e287cd11e1015614781b68093315c65c828718a9011625580e28087133462a401d814615ec1a3801c80830ac431080df01b6139201ec375007e21442aa403b8c6a18ea01cc1e103c6187a01bc93f128e319200ec4e70ccd004e0028f0d1c1613b406a82e305ee071c6268e7d02be08240098c5300da00e415780b902a2064c77181b103020d74051825d0bf2010c7ca8b8d133e315413985eb003a1a143438cb90c3e423c80d8851026618c47668df71dae06fc32a80b71f3a0e64170830b20ba00dc4cf8b8d0c3e04ec428819b18aa097405d8c15048a2a6454e8509008a115c1bd858f093219640ba403783a202441fb857704aa08cc0da822d03e6421c0d7861320d9007600280390026315462980d504ba0b8c0c980b50566055c00e85cd0082012410c810b006e17541bb84d50b46019c26481f908e500de00282f7002600e462980b900860354171804904320adc82e8f951e1a382c73e815f1d9a3b5c32a8f9d06ba3b8c27682b31bee06fc05b8399038e08240d885f905c2070c01b901b030209cc1858151055e31542f5825d02b601b4847805506ba382c27681bf016e31547ca825d06b209341f885ff20ba0fdc7d585dd1fde00ec20b906d0aee00f202ac1d1012215dc0f88255046606f411681f3210e06bc309906c8093001417b8c4d0072267c5c681e103c6187a021cc55000a314c17180d5032602d4006804304320acc0838111055e088400b81fd063218d42e84045854209f2021c1db04423152020c1db04ce0ada01fcb8d133e08a201ed08f035e104411981bd045a07cc843907f2102160c2c281fd026100e662982e301aa0abc03d8c54806f099c03682e301aa12bc034820101d20a5c08880f2804b285c35c401f8c2e3e740e88fb307ee17d41fe809104e9006e05b83b50a39005647b85e68027001417180d5002a08140f0868508ce086424582c504d2006c30e860d0c3618146298377002631541e080f706fe0c5434c8107022209e200dc015000a035417182050d0a122c13481e10432006c629401d81aa129c0ac829680370ddc03685d5058a1a140f082e301aa0acc2e684b50216019c2a883030662168c0f683a50112136a00acc55000a0bdc626801d002a0f1431a813705c6035456b8c5300da12d44cf8b8d0b1e13dc1e58646802b005405c8c52802b00147868e0b038e0bdc73e815f041206c42fc835d03023b8c00f83c50c6a04dc17180d5055e3fe47f3801504323b3476b865506120a7c629806d02a20acc0c9811509c6042c05a8017063a0c542a8813f1f2a039c1b483e52036006a00ac3c505c6035431a81db03be039c00a831507f614ec20d819318a5007e1e2800505c60354012821918a601b409881930222041c20f82788037423c786801b003e111c04b85eb087241b405b843520ba08ea012c00505ee00746268b8d133e078c114401d85c60354157807b18a5003e82e82588013134c17c400598aa003c0048c5300ee31342d68005003a2a7c4f185cb0baa06641ef4021a0ba08c462a401d801e3154002801d09aa00244f188910042009462681cd0b5a15c462985d500da091435885fd0a86165c14680f1034a166c0cb803703fa0a5a01bc075010201e4167402580ee314a010c00f18aa0084626814518a50086007800900ee314a00ec01d18aa003c62685ad039a15c4629800f01a50076007800900ee314a007c009000a1974629800f02a601b40578298801f003c05c8c52801f003c0028009003a314c0368021182a0e4c44889e3133e091435885fd02ee0a3454c8a9d01e206942a1861f16de1b344158b890796126403081a08043003c00e8c53000a305400483931122267c12281770c3e2e245bf802115322a74532849905c61aa436385df069a319405d81390b2a2c2c5888b6e8043267c0048005072609140bb861f16fe2e2460a89e30bc61e4c30783cb173a0b8c0048a81095e035c0368891000a1b1c0a480bb02b6059447a817d025e126200ec00f18aa315c266801d05d206ac3278c530bb607040b9832d08be02cc322823c803b002462a800513c6315c266889118a601b42ed801d0d6217f414680f1004205540a4814b05de02ec51a810104ed0086002801d0012278c2fe80f118a601ec62a401d98ae314c4488c55099a003c06b82e318ae176c10384af00da121c3638149017605540ab815902c617cc32084ad02ca09042d988fd026a0e9a007cc4d0082314c62b85db18aa01b4145400998aa007426a8c55000a18d4010878f153e00241e28025001e313462a83c50012007426f84dd0906037402440258886100a004c00500421e3c62a8635003a115c0078c4d18a6267c1e28009004a00843c7807e804b009429d80370c6a121435284e4806f19e436089fb13ee149c0bb809505b6088c2728571023601ac08a821f0a6201f416e81970cd61b0a004c0210f1e001402a800f189a315400e8c53133e0f1422b837b001225043ab807f00da009401b86350d4a112201bc0590d822a1c34f402198aa00740108c5309ba137c2a6806d0a9e) (ReplayFast.packedGroup 6 0x417400f868720363f9c0308ee306ba002c7868f9504de3a4c0f6867d00520aac10481b10bf20d7c14f82a5078a028c31a8d31133e1a1401f88510ce6423c034889500ce3fe41f783f70a123eac2e08b8d007217cc309906d210201cc7ca80051e1a018410481b10bf2170482e8009007218d4309906d054a3f9c009898501ea3fe427a83ef07ee0ff411981b5045a07cc84381af0aee125c28d83b1009d01ce1fe83a30466050c0da822d03e6421c0d78577092e146c2b28563019615a423882490471018e03183c3054612fc3728a8b01f213d2031c3fd046606d411681f3210e06bc2bb84970a3615a406a846680bb00140f6801f0cfa00a41f085f30c2641b4343901b0d0a423c3398c530012028c1528fe700c2004c7868b8d133e00fc01c83f90d6a2de4428905d023a1e243a888951d260aac1048181036217e403180051e1a01840f680291d260aac10481b10bf206041f085f30c2641b431a83c5054a3f9c009812111f2067c282805d06a6050c7fc823904a614ec18e8f9504e60a7c1f783f707fa08cc0da822d03e6421c0d78577092e0f9432a8ecd1dad018e0238f9504e60a7c031801907e20fdc1fe8233036a08b40f99087035e15dc24b8ff9153e00f200cc635078a0062031cf9507ca19547668ed6808f18d41e2826509220c7403183ad008e102412980a5010a17240b8837e80cf107403340699fce00140308ee306ba002c78683cb001201b47ca826f1d2600a41558209036217e41af829f1f5617044cf8b8d007234c42f9861320da18d480d80a3078a0a940098069002e3fe41f783f700e6146c24b8577035e104411981b5045a07cc8438019a0fe42041e182a30b0a006425f86e508de2a2c33140738b3a050410940299d4a3a9c1288072802f0f2c1e28635026e004c090874d11f2067c2288353028619c411c802900d6094c08a853b002e092c1248315021e13ec0bf406d878a138413284910812018c1d6840f082a0df200fc01f18a9009e4a38aa10831008e1f2851b0372008c19d82aa803f035482e80050c72099c6298269008a406c7f380611d9a03640d88ee306ba002c78685f9030a016c7ca8273053e0a94009800901460f8403a8ff907de0fdc00f899f171a192c143906d0c6a07b41e28027000a016c5c6826704d2011480d8f95078a18d409b85f309020a1c83682a51fce0024030801303c2078c28c908f16ee0c5429d841d08863fe40c683ef07ee01741fe8233037a08b40f99087035e15dc24b83e503723a4c155402788ce01b400284670c9617cc2408635078a004c47c84510b02009c16285c90cca0dfc07b84fb09460c5413c81b3022e041c2ba838d072d01b6036807307fa01dc1bb805106e60f042ba866506fe03dc27d804d09460a0c13c89cb020a079203bc2a51fce423c11981bd045a07cc84381af0aee125c1f281b91d260aaa03ac4810c6a0f143ab841d0a760c540d9811b00d201941694073878a118c223825709f619fa034c99f0eae10740328067821a14ea02ed08107862c2c0cf401f81aa00140048f0d00c23b3406c81b10bf218e41f08c5300b63e541338269008a406c7f38ee306ba002c0c28273053e3eac749805d20ba267c5c6864b0c6a07b41e28467003e0ddc0288373078201ac2ba866506fe1aec02682830772272a00fc00508ce016c7ca80091f5617047498b9b173a267c5c6826704d2011480d83c50c6a04dc32585f3050e41b405180610026423c03388f911ee16740348a870c3e0ad442881dd0aaa0aac0dc806d003d019e1e5826704d2011480d8481050e41b41e282a51fce004c013844f08a223bc3ab821316223fe428d806680db0c7c1e184fb097d01a647b88f90b3a3e541e28009000a01840be849914fa11944e4805505061b940dc853b0546107400f4067a1020a2202ed05d078a18d409b8269050e41b41528fe700c2078428c908f062a14ec20e84431ff206341f782ab07ee06e41f28f9d092e3ecc2bb81af001e104428e82331ffa06f47f6822d0bea07cc1d880be804f120431a83c505de33e42c088eb058a050c338823900d6094c13d81b280130024009805d13da009c343859e804f315c013820318a9017e02f81b680bb315c3098c548013315c00484cd18a900c633986330c4900be1298235042d00ae17284b280130f140138c570c9a004c62a820304fa19f43398c530bb60cdc1e981e702da225c4cf802f178e2b8c5728bbd09ea139c0b786a100c600ac1be82bf05aa093c0048122805f315c326802718aa0bfc629899f171a09f444b82030ce619f42ed81e702da05840a183d3078a004c10d84f7013e13d433f806300560b5412782c28057158423a80f709460edc1cb402784d2099c62b864d00263154266802718a6176c19b816107a6079c09e856100ba2f1c5718ae509ce00ac2cf86370322062a015ccb90c9a2f1c0098ae315ca139c350849d0c3a267c19b85db04d2099c0b7804500c629b41be84f10062021c017802b024e0a4414e82c280bb315465c828718ad012e4f1863e804f004c01384cf18ae315426682670902193462985db066e05841e981e70286086c2bd8a8100ba27b45f1853d00960ad202ecc5718aa32e4143405b84d2099c0b4404983723e72013cc5718aa13340028cb90026012402d813b10a2212c1158c530bb60cdc4cf81e7027a))) (q (q (ReplayFast.packedGroup 6 0x160416683db058e2ddc5928b21033d005608c8829002a0b3443382a916422dda00cca81171a028c267857b019a007200bca81171a09a424080a3099e15ec1a3856b05ce046c1a480ff03661394141846b06c6005c08c882900b216945068a0f03e9005e3a6845109861ecc0124007878a00ec0038334802319342ed8337099a07ec0c481a90a26189a003c4910c6a0f1404a81670836173a001c005078a000c00382dd04c2194c04780110c220adc0ef842918a9004600980050012000c0038c55078a115c16e865304c212240478c53006218d426f84dd078e0cd409b84e50a320c1433e806b08ce0ae401f899f1096163c1e5836d041a05ec02b853b050613e42808019016210cc178811504e20e0401684c5093e13ec25c4007800a002400380030c22186c5c6899f00720b8c15b400798aa3eac0028c5300c20d74771800b0012028c0018457078a0a947f380131e1a133426a863509be1374836908f026e0c140198f95171a267c1378e93000e417400886870cfa19cc303803f0072406c4288467002e007c14f8027041206c42fc802307e20fdc1fe8233036a08b40f99087035e15dc24b8ff90aaa006401084f5050601ac1ff809507f5008600184d5133e115c2c783cb00122e3401c86730cfa1a1c31a80a3078a004c23c8757003200840524011800a01841ae8ee300163c3426f84dd00663e54137830509aa423c266906d0c6a0f141528fe7066a01043258643058a0afc76680290ad2036415583e903623b5c14f85f90caa075c7ce83f11f6617d47f684170021009e155818d05c60542011c1371fce17040eb851b0caa031419d82ab1d9a3b5a00fcfab07d20d7c06285f9067606c41558208803300fc428899f153e00f43c4821c800f000c0028c5309be1374019899f1d2601841ae8ee300163c347ca826f171a0c1426a908f099a41b431a8fab0012028c22b83c5054a3f9c0098481197209a430581b30a320114766811b00d6119c80d80d9036217e41af85c1053e417400f83f107ee001c1778cf90b02173416280190b920dfc07b80228033406c4cf8457078a0a9467c801905de160402b82c5005d0066011853a800f406c152800500c23f9c7868ecd01b206c42fc8f950b82007c1f883f719721204004801308a2006400383fd04fe08cc2ce81bd045a07cc84381af0aee105c7f685f51f660154024402385061a2c1fe8233037a08b40f99087035e15dc24b8ff900ca087200fc023018a146a008c1d5002206bc2088233037a08b40f99087002f0c7c345837e80230a942bb81ef20363ff4022814f0765001e1e282a51fce02ec3ab8ff908660fbc22183f701920ff41558233037206f41f2825e80073154002800304c21224329800907c22b5c00880030ca60f8413080710d0e19cc33e800907960014130848918a60f1431a813715ae0b740098b8d133e073c01c885110960db411584f5056a12fc13c8a7d08b2026c4258851045604b44cf8b9b173a2b5c44b84f3093213fc0298bd9068e249c49f8007110613bc1ad81a3023100464cf858e8007315400f800518a6002456b80a3171a267c01c805d00122e3400f8c53133e00e40968013004e225c6058ad701460f141e58b9b00061a14343867d0ce6182401f809f10a22f5c15a8bd914fa126401b844f11de02ec3a88757164a10cc08983ab04da094c4d689b70c0601bc0c380aa80070024051801f15ae314c0028b8d133e0f2c0018b9b007204b400980270c6a225c60583c5008e09ac0288b65002e001402883250796267c01c8635112e0f14009826704d218340d9830506ee00ac08d806b002200d423383c10d7608ac027401789a2109c15b864b05de005c0318a0109de2f5c15a860317b229f40c3829518ca12641d740638012225c6058321171a267c01c812d0026009c05184e7018e126422788ef0ea2044c173815d00de1f14545825314da03045df81f4808f0024051801f15ae314c5c6899f173600e40968013004e225c60581cf013e21445eb8bd9008e00142b680e306d206cc0774047856a29f41a78499006e113c4778751164a044c1368603030e011a02ecb7b16f22144342822b00ba001434286cf0baa014419280390c6a225c1e2801304ce09a430681b3060a0ddc015806b002200d423383c1009e06b202ec2e3056d013e0b7804d06fe049402b828305de272c2288300808f0a541d74003801200e444b8c0b078a004c02d829b09c20994036809b0006109c17f84ff0cfa19cc04f8341008e13bc67c8602803f007c62a402184a6151200fc05d000a07b400f867d00520f1431a861320da0f84343901b0d0a423c3398c5300c23b8c1ae800b0012028c1528fe700263c341e58d311f563a4c0368f9504de0aac5c6899f007e082401c885120ba06c42fc835f0b820a7c03488950a12019c7fc83ef07ee018c0028c5307c20f2c004806d20ba007c343901b1fce0184771835d00163c347ca826f1d2607b433e8029055608240d885f906be0a7c15283c5014618d4698899f0d0a00fc4288673211e01a444a80671ff20fbc1fb8d0d1f5617045c680390be6184c836801302421d340278b1111d20bbc82e8e930042146c1b780ca8043125c2bb8021035e4184208851d04663ff40da8fed045a07cc84385eb076215cc2fa8e7d0861013e090800518a60f841e5800900da) (ReplayFast.packedGroup 4 0x7ac0c182451ff215ec5c689cf000a01841ae8ee300163c347ca826f0002314c00a8fab211e0bf402f82090c6a06c482e85590bf2010c26f835f0b8241b41828e9305623b3416082c5057e3b5c73e865503a63e741858fb307de006c24b81d5001e406c25486010c96190c1de822706d2039a00ecc53002a003400e80db09ca18e200ecc53002a0034003401198a6005400480030026133c00283470ad6046c5c686df002203ac15880db09ca18e2008c009000a314c00a80030026133c2b5811b003a028c5408b8d1f563e5478680611d9a03640d885f906ba3b8c005826f06be3a4c1a4801120da139c847801f01b6139431c401f85fa41740028f0d00c23b3406c81b10bf21704009835d1dc60ac416082c5057e39f40db81d31dae19547ce830b1f66007c0258601071610b40b3401f9ff2074400d849703aa003c80d860107ae0a0c31a848307160254054841b0815006e08485f5078a15942b186650669003e82e8289092e0c9c2bb84630762003c21c85f50035007662980150006004c26780090ad6046c00e80db09ca18e200ecc53002a000c00984cf001215ac08d8006802b000c0048013000a099c02d8019002e00540008304802b2a045c682690902028c267857b002e00044f58ad912ce07ac2778519138e11ac00a8a8108a2)) (q (ReplayFast.packedGroup 3 0x18e2006c0df06d615d2003c0090146000c00980070d0e133c2bd800b807e21442e3400798a6000c0048013002a002c00c800d000e036c2728638800f0034003400b98a6005400480a30006004c267857b211e004456c801d171a2a04122896703d6271c00780c309820a8c82e800b10522c9c58e8b7510c20e52005d06d0016037c06d84e50c71002e7fc800500c20d74771800b1e1a3e541378fab05623b3416082c5057e036473e81b11d2606dc0e985f91dae10e41af85c10caa02dc7ce843503860c2c048823703aa14842bb901b0c02192c32185690bba17a2007c0030026133c00e8a810012028c008896715b2) (ReplayFast.packedGroup 2 0xc511896313c002800105ee3132000c99f171a002405180050002098424482dd0006004c01c82b70d0e002a000c0030012315412e800318a6001c0f0868509aa02744cf8b8d1502003c0008967138e013400681b30c71003e629800700260024001868503c2027400c84d5002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100800600000804000100000000008000000a000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100800600000804000100000000008000000a000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100800600000804000100000000008000000a000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 87, 115, 156, 174, 183, 205, 206, 219, 228, 235, 250] 0x40008100800600000804000100000000008000000a000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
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

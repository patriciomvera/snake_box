import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a232463889)) (.fork (leaf 0x1021842e859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda19426845)) (.fork (leaf 0x114197) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd8daa248)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a433849) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb9d6c236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023fc78881)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de39c578a7)) (leaf 0x1ba2f45089d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe3dc024e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1da1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc9d8c240)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21d42a835) (leaf 0x144681286))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdedb624c)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61bc3584b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc2d7e23c)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x72064)) (.fork (leaf 0x19a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf8dea25a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1298a2)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04406)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619431843) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23bc738af)) (.fork (leaf 0xfa1d439855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdc5b124a)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1b435863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11d88a)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7)) (.fork (leaf 0x13623445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ce1a433863) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021e42c839) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe65c5388)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1a432863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2d44e895)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc33857) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba372)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21a433865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10813d) (leaf 0xb5d64234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee19c1b827)) (.fork (leaf 0x115195) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b264)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d234464889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c2b847)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12589a)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21a432849) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbcd722e2)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023c460881)) (.fork (leaf 0x15226444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17a2ec5a8b3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x128820)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xe21bc35867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcbd9031e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1308b0)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x10a163) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xea1942a835) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdfdb836e)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce39471863)) (.fork (leaf 0xf61ac2582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc4581300)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744888d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfb5ef25c)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11a804)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1181f7)) (.fork (leaf 0x1021f43685d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeadce252)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123816)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x107607262)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xd619c31843) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd219c32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x10d1ef)) (.fork (leaf 0xea1cc2a835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdd5b324a)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1141df)) (.fork (leaf 0xda1ac3182b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc0d7a2f2)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5702e)) (.fork (leaf 0x15626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d8aa)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce19c31847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe75c738c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xde1ac2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e003fe)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2ec4f89b)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe2dbe24e)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xe21b435865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc7d8830e)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x18620c21803)) (.fork (leaf 0x15e27c4780f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433849) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb7d68236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeedd63aa)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61dc39863) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1622bc1882f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10a60d264)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbe15c27847)) (.fork (leaf 0x13225c4a889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd9dac248)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10e1dd)) (.fork (leaf 0xe21a432849) (leaf 0x125643484))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbbd702de)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023fc60881)) (.fork (leaf 0x15224444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17a2ec568ab)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe45c124e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcad8e240)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a2340e80d)) (.fork (leaf 0x11518f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346284d)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d81b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d432835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdf5b736c)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc357f2fc)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x79072)) (.fork (leaf 0x19a2744688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12e82c)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb2d5e2ba)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1021f43d85d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe9dcc252)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c436851) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605408)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1121cb)) (.fork (leaf 0x1c61ac32863) (leaf 0x134838))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de39c5786f)) (.fork (leaf 0xea1cc32855) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdcdb224a)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61b435863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xbfd782ee)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x4e01c)) (.fork (leaf 0x15623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf5de4258)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe6dc638a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a228448889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff260)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234466891)) (.fork (leaf 0x1ca19431825) (leaf 0x114621440))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c4e89b)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12789e)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4888f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f82e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8cd)) (.fork (leaf 0xd219c32829) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f4768dd)) (.fork (leaf 0x20220438841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61d439853) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x15e2ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x153876))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x109e0c264)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 23, 85, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c32863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1422644a889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3945686d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdbdb024a)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a432849) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbdd742e6)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x118629450))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe5dc4250)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3582f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x121892)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224446889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3746688d)) (.fork (leaf 0xea1a432863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe05b9370)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11f80e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44888d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfbdf025c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb4d62234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee1d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd45a1246)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7e0dc17827)) (.fork (leaf 0x10e195) (leaf 0x152874))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1328b4)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3346588d)) (.fork (leaf 0x1c61ac33863) (leaf 0x110619430))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde1ac33863)) (.fork (leaf 0x1b62744d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1161ef)) (.fork (leaf 0xf21d432855) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12681c)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61bc35863) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e80c)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf7de825a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe7dc838e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4207c0e81b)) (.fork (leaf 0x16626c49883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x105603262)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca1b432825) (leaf 0x115623444))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da394568a5)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe35bf24e)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120810)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12b8a6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x10d197) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e264)) (leaf 0x1131c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232463889)) (.fork (leaf 0x1021842c851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xea1942a845)) (.fork (leaf 0x117197) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd95ab248)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1d21a433829) (leaf 0x125643274))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba56d236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x2023fc70881)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1622bc568ab)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe3dc037e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xca58d240)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba1340e80d)) (.fork (leaf 0x11318f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac31823) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfa1d432855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdf5b724c)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc357f23c)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x73066)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf95eb25a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c698cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb255d2b8)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021f43d875) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe95cb252)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x108a0f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c336)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a2644a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106605262)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xd619431823) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d439835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdc5b1360)) (leaf 0x1de2fc578ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbf57723a)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x87)) (.fork (leaf 0x19623445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf55e3258)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1a433827) (leaf 0x13783e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1be36c6b8d3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc6250)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xde1ac3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1541a815)) (.fork (leaf 0x16228448889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be35c4f897)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc33837) (leaf 0x144858))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12781e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x11620c05803)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf225c)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c32849) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb6565234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x110a1f)) (.fork (leaf 0x2022043c841) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea15429845) (leaf 0xed5d3254)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x13e2644b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10960b414)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d236464889)) (.fork (leaf 0xd619c32863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3946686d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdb5af24a)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbd5732e4)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20238460881)) (.fork (leaf 0x19226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43b839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1288a0)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21bc3584f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x121812)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0x10c163) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d432855) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe05b924c)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc4d82302)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744888d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfb5ef3dc)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb4561234)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613425843) (leaf 0x123896)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea1941a825)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10760740c)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 24 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xd619c31823) (leaf 0x110619268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x114a27)) (.fork (leaf 0x1ea1d439835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdd5b3364)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x116a2b)) (.fork (leaf 0xf61b43582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc157b2f4)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5d03a)) (.fork (leaf 0x1962ac45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf75e725a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c31827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738e3)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc8250)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x131832)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda19422825) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be36c4f89b)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe2dbe37a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3a472865)) (.fork (leaf 0xe21b43584d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc8589310)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21a433829) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8569236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc778bf)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b826)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61dc39853) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722d41c835)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0x10218428821) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c27847)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12581a)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21c434865) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbc5712e0)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e460881)) (.fork (leaf 0x19224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c698c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17e2ec578ab)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe45c1380)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43284d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcb58f240)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x130830)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x103163) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1d42a835) (leaf 0x145683286))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdfdb824c)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac3182b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc3d802fe)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfadee25c)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb355f2bc)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x112a23)) (.fork (leaf 0x1021f43d83d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea5cd252)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c436831) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd2d9e33a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xea1cc32835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdcdb2362)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1101df)) (.fork (leaf 0xda1ac3184b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc05792f0)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4f01e)) (.fork (leaf 0x19623c45883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12d82a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe75c7250)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1035ff3fc)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0xd219422825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba36c4e89b)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc39857) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21a433865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11b806)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee5d53a8)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x109e0c416)) (leaf 0x38c3986b0ce18e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac32863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722844c889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21d439855) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdbdb035e)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11d80a)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x85)) (.fork (leaf 0x11e23445883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf45e1258)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e434839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe65c5250)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21bc3384f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1540e815)) (.fork (leaf 0x16224446889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xd219431825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x146685286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639471863)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfbdf03de)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x139842))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xb5563234)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021fc3783f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12a8a4)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x10f195) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346584d)) (.fork (leaf 0xe619c31843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61cc35863)) (.fork (leaf 0x1762744d88b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21d432835) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12689c)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023846e8a1)) (.fork (leaf 0xde1ac3182b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11e88c)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf85e925a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ce19c23827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x102a03) (leaf 0x14785e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x129822)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xde19c2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a62cc49883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3945a8a5)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe35bf37c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x120890)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x15222414809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746689d)) (.fork (leaf 0xf21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb956b236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd85a9248)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xba15426845)) (.fork (leaf 0x110197) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ae0e41a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc39d89b085b7369c23b8da885b337b42958dee833b37f40ce8dfe85af1d743ad818885ab210441f818885a71bcc52186f085a326543ce82a084ab09544cd42cf8f761e2215ec84303110aa61998a07065d0a9e0ce855282c7058c35f89a0854b09744cd42a38a0e2692150c99510f6188c326429f85d20b940c3429d9342111422680a508e6062a143c2ed050d0a6e0c987570d661ab214cc3c70786062a14bc6d105090a564a9838085272654043826301e10a4645888b303110a3e4af89a4851719444ca42898caa2652143c2eb030d0a1636288b30d5909f64cc873314821cba13dc12b025a062a13bc9fb0ee109d629f850284e70db41b5818684e308444f8820c84df105445789a084cf0da41b38186848f0ce419f818a8483387c71741cd839a31ea11dc1cd18f108e60e68c76846f073463a4235839a31ca0d0c1a1172908ce0d08b92846306845c8422f83422e3a116c1a11719069e0d38b868457069c5c24229834e2e0a113c1a7170108960d38b7e835706ac5b5422383562da210fc1ab16cd084e0d58b64841306ac5b1420580162d6a101c1c1160507fe0e08b0083f7070457f41f983822bf20fbc14315c106ee0dd8ad083d306ec56741bd837a2b0a0e1c1bd158106a655981c303522a920f3c1c3154107964c785ea83bb027c1f9811c83b70b9c25a41d98c621e420ebc6c30e61075626882cb0655074e4d087e711de231a0e8c7e711de20320e7cc8f059a32420e6cc6f000231c20e5c11d008e048a0e4c07d00e9071e1888053063106fe37c8a290ded06e656c8adb036f02244ce41ab96be064c5b041a796f62df40bfc9990d8e05fc4d141a5972e2e640d1c6d7133106865c481971715032e31280cb133504265a58b49163a279c58f40fd81fa2cd2005c00b168a2cd40a2800b035a07045a2810915e62c0c58a800b0382050c5a28109168e2cac5968b1d163e2c4458081c715e1051658389e51611042659a8ae913b22baa005c1c90212070458281ad15ee06fc57381bb15ae05140d181a5034e06ac0d0800b1c5a38ac533400b801629d20d0c1a1150506ae0db8a8c834f06ac54d41a5834e2aaa0d1c1a3157505160dc8ac8821307040d68143037606f458c8b1b160e2c245818af315ea2ba45718ad1158604240d481a515462a9454f8a93028a2a42084cab3155a04220e4c1c1035a050c5978b31163a2c7c0e28b1516062bd40e3cae115b2274456d41c5963e2c7458389e11611070e0e18a8f031e2a420e1c1a51525070657c819515f506b60a181bf15c9050e0e081c3035a06a40d28ab5156e2abc5518aa5153e2a4c0a18a90838706f456241c183762b4a0dfc1bf037a06e456341bf83762b520decabd00062afa0ddcacb03222b320dcc1a3035a2ae20d1c1a703462aa20d3c1ab034e2a620d5c1b703562a2a0dbc1b7037238ac7148a648373002c53941b783422a020d6c1a303522a9a0d1c1a703462a5a0d3c1ab034e2a220d5c1ab035a38a47138a62835b002c53841ab834229fa0d4c1a3034a2a520d1c1a703462a1a0d3c1a70352389c7128a608353002c53741a7834229f20d2c1a3150a06940d38e231c4229720d3c00b14d506960d08a788347068c0d28e251c46297a0d2c00b14d9068e53d81a1932229da005c98d14d100260048a270015067e0048a25001506760048a230015066e0048a21001506660048a170015001e00489fd0015001600289c1000d065e00289bf000d065600289bd000d000e00289bb000d000600089b90005064e00089b70005064600089b50005063e00089b3000506364c9898f1359062e4c8898d135506264c789931351061e4c68991134d061644e800a8307202c00341819012001a0bec807000d05ee402800682ef200c00341759002001a0b8c7ff000d05be3ec800282db1f5c00141698d92001a0b3c6ab00050596352800282af183400341558bbe000a0a9c5dd000505462ec8002829f1754003414d8ba2001a0a5c599000505262c98002828b164400141438b1e000a0a0c0070b16001209cc0070b12001209ac0070b0e001208dc0070b06001208cc0030b02000208bc0030afe000208ac0030afa0002085c0030af6000207dc0030af20002074c0030aee0002072c0090aea002a070c5670011037e2b2800881bb153c00440db89d2002206cc4070011035e170800481a70b7400240cf85b6001205ac2d9000902ce16a800481630b4c00240af85520002056c2a5000102ae14d800881530a4c00440a7833a0012052c1970009028e0ca800481230644002408f831e0012046c18d0009022e0c5800480f3055c000407782aa0002039c153000101c60a8800080df053c000406b816a0012034c0b30009019e058800480cb02bc002406381560012030c0a90009017e053800480bb028c002405b80e6000202cc0710001015e034800480ab019c002405380ca0012027c0630009013603080048093017c002404780b60012021c059000900ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16e647089a28b5723a44d1459f91c6268a2cec8df134515ae47389a2833f067c2b540f181e226522cdc64d1329166632589948b2f193c4ca45958f16266a2c9c78713350aae00082aa8b23000c2eb458f90e2267a2c6c869133d162e435899e888b11144d04159832605621bfc37f13390e0e1c1899c870b0e144ce438987122672204c19908110e1e1c3899c8b13064403a40eb81d6265207ac0f5132903b6076899481df03bc4ca40f381e626522c3c18f00690b8e00282e2889b11344d0444988922682223c4471341112e22589a088d711ac4d1446988d2268a233c467134513ae0cd84ea80db000c036458583261ab22c1c867133d160646389a08aff23244d0457d919626822bdc19f12ed15e649e89a48aef25044d24575801225f22b9c939134915c63c6899a8adf23044d0456d928626922b4c93f1349153649d89a48a0b14144d2425984b2266a12dc25b133511f60c885e088f31e244cd421f8f0a266a0fdc0090ae106f623c847d135d051610f814516a62d2c5a481fb028a2d4c0848b4916962d543438b3516722c8c0de8b0701962c220fdc995026505162a681fb166a05142b6854d0ad206f45928b0b03f2139c0dc81e90386143c0f38a9d138a2a7a2b6c54d132a2c7c59185690379051658e8b23028a06f22b4cb07017e2c222b3c27f04bd0ea669983a91a6915964cd8787148e1e2a1ecc99b0f3a0f622b1c2ef05e2061a2b0c99f10ce2944216455f978e1cf45e445538826061a2a8c0090ab615c20ebc9990e6a075a0b4c99904fa05a439c818c8a1f143c55841fb83f62cf216cc2d91be5153e16c8df08a9b07ec59f41b983722b72273c4e715d9152e0f889eb03e9151e670834119c50fe60d583f90cde047a29cc99f10f60ec44348811031114de17988688a6700140c5452398aa06ac629451d98463004604451b932a03b44ee80ea8a231eec3c244b38c621e12232c2cb08d50f5e18c89c306290a0e2598a0d095508164d082b70a5211120ffc9a1056611cc22441f7932a03d44e180f0838b268415b85150889070604f8545040d06b610a820e835706ac3df899883570a0c4cd41a782c610120d0c3d71339050e4d0840f097e1112090c465134503f60c7859c81f304844eb812681ab0f141e089ae8017144428d81a1034e06ec5bc81ab03fe07dc0058143035a07045ad8b4916ba2c1c0e280f916122c1c5a58b4915b22b6c06a863d132903e65708af501fa2c1c5a48ae901f103f65818af116022c5c59580fd168107de0fb8b11040a042459341ff840a04240ff8b2b1686002c5ae451b834a2e8a288cba51765088e0d28ba08377088c28881fb168606ec0ff8b2c8a232d640fd8b3d166a2d5c5a589e9169107ee0dd8b29164e07140dec1a9161906ee0d481f7162506a60fd85110a3606ec0de850f0351146e0dc8ade8a23139c577450f955a0144557400798c2001c6314509993a001464f450799560bcc65645039abe0fd46b044fb89f626846e1890d1b8913ee6e184c11b890b6616c8def091637b216cc2d9134113b6707819f1c21080e70b80091c3107fe0fb8b170406139c0d68af283ef07fc27681b903ed13b62738af089d302144ce44e795d2028457544e596922d2c34f86990319138603f80748647267c425832289bf06540c544d9858a0bbc15544d78b521bea269c6130b4616720b4c999080605a439744cd8a8a10ac263c4290953025c0c5442b82e610aa0edc4d103b5129e24589a0894b14244d24499848e062c02282a881630ecc05883b8892f0fcc24ac04b0655122e4a8851b1349121e340818c88db12ec26189ae88c7194c4ca44518f3a03c2221c27b031600ec07b44418a42086c0f8443f82f2081a21ec21702b607d221dc47308ea062a21cc0c10186061a21bc4230842061a21ac247062510ce28a840f0a1910c646189a0885b21b44cf442b842e083a214c207041a023c213c219031510963ce87a1132a0f8c04380ec883f1a6c34e89b0881b23c447688eb11de063434a86971361101e6d388f31b5110160f789cd03e5100e3958998880312cc50784ac85f30d8417c43ff8a7e1432137c26f09590ff635086a313610af642282bc87b3266c36c875b0f0d0d362ae834d0f3a266a1eac55d133e266c311879d0da61efc3c443d1901e06221d8c99f10860ec21e4cdf50a9237da1d8c80f10d10e5e4cd879d072d0b6616c899c874313441d043ad8f3a1e1a1d4c85b10b206321cbc99b0da618543dd8788868f0e5c1a343a791ea23dc4d8439191220e421d2cbcd17bd0e8e60a821d182d0e861658336873f105c1cec4d109550e6e48a838e82a305440b2818887331cd436886af0ded095e12b899a872f21ec4cf43958db20e4e35a86ac87231f144be438f8956286c257430d89a20c321c6cdd7033637621c5c79d0f66095c4cd436b9a660f2469a43679b4e36a447c88fb03190d761b0850886b7275409043579a0a346a1a9cd6b033235b21a5cdf906950d362ae899b0c2a1b4c167419d833a380a1a5c19d1c010d1e4cf8617064720ec43642df85be2672190c8ed11d626c218fc6170c9d0c7636886c505350c3e4ad895713610bfe47289a285770aec17f430d881612aa17fc7e913410bf630885e085f3145428342f78a32142217ac7510d590ba628c850885c3267c311886c85bf0e14501838685bb)) (q (ReplayFast.packedGroup 6 0x1432359c2c908c11ac604980b68d5f16140c446ad9a2e1aae6958d3c8d5331f415c8c7e8d4f09fc12a46a59b3e36ba0d0c1a103151a7e31e8503033a17a40f3834b04551a7636886d503111a6e5fa8c088d33169c0c446978bce11f22d0c5a101f91a3e4d285190a0914b626584b6894f1e74347414f8a5a129a0a6c14f029a165a15cc2b913391a5643b887d06411a4e0c4868901f91a463cc868f8da61e42346c4db095d198e28a86628d171d7433d867705ad165610f8a450b2916962d280fc8d131b8436f81888cfb26844d88321120a160233dc6db0db2062233cc99904fa1cec39b830e8cef169c07e46758432025c10546738db20e4a338c8a5114e0622337c7e50b7d122e24585150ad1015613589ae809f013c02a80f28cdb14fc2a485728cd723bc478818c8cd3105420584171342253c2a64667841e276c10846658a32198e245854c8aa710442a94661855a0aaa17bc2f71349197e15782aa8cbb20a441784308a57027403d841e8917122c29589a084df228c13784bf1341196e5158995007a195c07680871339196645588ad0311195e1f2899c8cab34f469f836b1a4e3424689465393361b4c3cc85708ca3266c3708639043d14c625f840b03b511c64d184710a6211aa327c99501ea273c077464d897e0b9c258464b934615140bc84608c87361c6ce46419b0e366211bcd7b1aae08da31fcd371a8d17de0f48d288bc3343c69445df9a1e348a2eecce719f9001e0038cd08bb732f46684507997a335a11ac2350a0d176660d8c2e8baf306c61a44e389c630122eacbf11809174e5f88c0a845b08b45ef45d197522f020d2c1a51775148e5d48bba8a13089c2f08d38844f07a42ef8d2483d307a42ee8d1083d3073c2ed8cfe839f073c2918ce8839f001c2848cd2800f073c0f48227000e32120e7c1cf197d07a62d881e90bb2311a2d8c4fb0bae30c227dc4ed0baa3072276c4e30ba6301a271c4e30ba22fca271c22d0b622f82116c225045a2f3a112c1a5044a2ef20e4c1910026099c0e441a5841206945d54035801e00340c7804b053e00d21cac3f5112901d60c880c100fa01d217ac6df114e064c36286b705e90bf642085e703221d642fb82fc871b064c456875b072908ce4b98896836b138c0da41a9835208ca0e1c1a91672070c27d8b50841306a410484ed16750b661c682d88bcb179416c45eb871a17aa31ec5e50bd518d66d28db48c67368c6da462b9b4a36ca312cda31b6518666c08d928c2736046c8460f9a9e08ea306cd311a85182e6978d428c1334c46a046079a5e3502302cd051a39180e6838d1a8c03337467945ff99be33ca2feccdf19e917ee1188cc8839b30ec0e645f9987a07322facc11184917ce6098c268be32fa45fe400b80162f62119cb39041106a611981a9161d08ce5858b248407381c101422b9c0a080a111ce071c15079e7028e0a828b05145e1400b828a002c5e241bb83ce2eb20a2c5f1044608cc115814503762dda2f8c1e7176117b60f38bae84073824101419d9bf6067216ccdeb05b117ae6f482d88a9f379c2a745e99bca153a1c6cdc1071917966df838c8a1f36f428745039b76143a273cdb909cd08ee6ae823a8473356c11c43539ab20d4c2818d6486a70d4c6b845e19a42177e68685dd99f6176e6728523999e14260e78cba8463322c118422f991208ba114cc870451141e6418226839f001c28385091902073c64945098a123282283c507195d073662781cc8427312c10941f9989207e211acc4503d1001e2ec8235000e310c2918c56800f001c63245d9985a175e60c85d59806174e5f785d197ba16c65e5822d977208960d28ba684132d3c0e141a589f60694116822516e22d3410441a5834a2e6a27dcb3709db2c2c59041b9953e06e2120ca9d0371080e120820309da3852101c2031c39090612084fb09da384a27dc2031c350e361c68dd509f6372a1c6c38d1bbd143e2878dd309f63722287c38d1bb9139e2738dd109f6371a273c38d1bb508ee11d85031ad108ee1a98d74847308e42818d6684730d4c6b94237846e140c6b1423786a635ba118c231046e073c64d42378a1232a2118c507196d08be1178231039e3262118c509194d08be2838cb4845308a411781cf192d08be2848ca48453141c6594227844e08a40e78c948453142465142278a0e32c20e6c1cd044e148c62f4227800e31b2109c23b0426148c62e4213800e31aa0fcc23903f2148c62d41f9800e31a20f4c23703d2148c62c41e9800e319a0f3c1e7046205145ba822883cf06945cf41c3838608bc113821316e5070e0d28b9c837307e427381b903d2070c0f3850e883b16c401e8994882b10744d18415115226822e7cdcd09b6373a2e6c99d1aa60f946aa45cb8322026403a45c9832201ec03a44b393361eec2594465934614ec23244d98002136226bc73909ad171e0c880b9013201d217cc2f91349134e0c784d28727064c1c9441f832201d2206c8eb11da107c2064391832201f41b18074801300241c8436f934a0dbc13a425d9336098c12e41d1800a07422e2c9a5129e22ac49d428583260a1214bc193052d1386063819101360d8c27045c3877a275c1db435b86b6049218ec8b3063917063c4899a816f065405b450b8a162692230c46113450e061c0899c8b7f00043f145bd833624822ddc8c51341) (q (ReplayFast.packedGroup 6 0x15742aa855909ee266c3c986d313311e4e4cd879d08f206ac04f820d042a132c06a4147932a0f8c01d81470996035231dc63b0f251e960ac879701460a622dfc7f50b7d1e8e4a789448f270a644cd870502b2028c2ca81ab0ccd18ee3aa8793053109a64d781990641051e4ca814704d203aa072c06f0ccd02a6072816d0aba15542ac84f109fa13dc17380a8878b188c31d877f07891e86455866e8f2f083c4ea820a8f27056c0ac808f03dd1e3e4cf86230eef21ec2c6466f901e19ba1e2c99500760f8c07942bb87c61dba054c99b01520aec258807113321b8c1ba81ed0f4211e4150437593361d543cc8564857701dc25840a9815201dc25840a99336267c31c81930c6e0624318863b0c461dd4258807113321b8c1508777132a0f0c4cf89350eaa02a40f780d5042e0a6413d83c5101e0aec4ca818b04f6014c02480ee85770aec4cf880f0cde0b341bb42bb888a0aec1ba85bf01e60b3402183308eef194c2b887a103d9193e13681ec878b0d641f1803b06250a860d582a081cb05b44cf855d133615542ac84f109fa13dc24d877702b20f143cb80e501521e3c2ca86230c7618c44ca876704f2266c4cc80f90da615c43d0815b0f26193a3cbc3c1078a11b23c9c04305311e3e0d582a081531d540d68215015207c23c6c7a10f3a03ac01d89948eef01bc3c9899f13361d543cc816b053212ec3bb878f0f191e4e0f781ed015612ec06a478f8c4626523c6c99b0eaa1e642b289988f17195c1c0404f8c4618ec027470582d60a62150c09f040d03d6311863b0efe03d20b6c2a10936267c2ae899b0e1212fc4d0890d010e26543c6899f0aba266c0db87091342021c4ca8623126a24c4495878f02fe05e44cc89a30da611e43de87b50f1215f42b5859f0e0a05b43c587428f1f021c4ca84fd09ee05640f1820f07aa26623c6c69f13311e2e2d182d68f13265434a828b0af610323bbc0d5028e1ddc2b289988eef266c311863b0c6203543bb80430c9e02ac054853f041a027a3bbc0f903561dda1bbc331066a2722150c55d13360ddc384899b036e267c04389950b5e0a82168c9950b5e0b423c3c4db09a216723c2c8a312be25123bfc623025a26521bbc99f0aba13c427e84f705ce0dda3bbc65313310dde1bb837b0632071c069818b0b1e021c4ca458f9336188c3bf875502b6085c0b5899903e60564371858f0eed1dfe4cd879d0aca26623bbc7a108f11dd631c82bc8a5b14b40e580b1031514b60958095024512e625c852c84eb09d44d2477387e61dc604f83b2890f19fc2434295929e0a5415b89a08edf0adc25f83108ed707b405181f08ed30ac418c4767825e04c44d742c986be0b243304765897e268435e890d0de51d8e3dd8690872302741c84205934212fc1024761841204ca2c7c1ab041d0dfe4ce858f06fd1c364ce80870e6214a42c7ca11070103be1ad80ef0cae0fd42c742cf8c620b3a36bc87f110226c234fc99b0c4615922e7c69f0b9e1b5a34fc9a10b9e368431a872b0d3d183e2e7869e8bcb173c2f245cd8b9a183a11bc70d0b9a08da273c5cf09cd0d4e2e683528bdb09042f642358d5208d2114c6a9045113ee12081b909f630d2117c6a9045d17ee35485fa837709040dd4145848205120f4c1b90d5209040f48d22800f06e412086a9000d138e12081b909c513b612081b909d9089e0dc86a90482089a0e7c1b904821aa40e78cfc834b06e412081a48b6309040dc85b0845b09040dc822c841309040dc8208821309040dc81088be3002c2f845f784821aa40dc85f68c7b173c31e42d98b9e0b622f5c5cf0bd5143e2e7850e8a07173c28146198e1a1862309c70d0c2508e62e68238847717346a8823a8ebf1c346be47538e1a35fa30dc61b0c3e062215dc2bb13391d460bc815884bb266c13f825c8a2314444cd474f835e06c40c3474d896227dc25a474b874630823a4c85d0ad91d0626b85a90e721d023a3c71f081226ba3a1c6fb0e8328f437a473f87960f344d74733867e00ec18b4731933a021c294837e8e5f2d2c3438b4883872674685836b03851cb60b186bd03e91cae6d78db1080e365c6cd47298b461eac3794727933609fc05e8258844b06e41208225074a08b42af8bb68e4b12b450e84ae8e430c4c38fc33b067a26ba38dc219042e126412382c1066903be4ca80ef139a03ca38cc081043207d238bc54719dd1c562a38cea8e27173c6d086d10c6a17ac2818711833a1c3e2f4834b0e15120e479848313451c263ce80871329002e1208ba50e12002a386cd77082a35e2120cb6d02c62dba0dcc1b9083a0902385ce0d04051c260dd81448c5f18bc2db86768e0f268c165870389a21182020c041006e161a380c903120206321f3c3dd07ce26ba37fc3f5111e0ef2342c62f0b6e03f2161c2c30786170a099cb4b02662d220bdc17b0ad50316062858c8d071a0c34289b08ddf242435e82d2898313044d042ab858e0aaa376c3e513391bae04e807482f705ec2ce46e780fa171a372c4b9135d1b7639a818c8daf368431a869f0da336bc6d882db1b2a366a367cceb1a011b365e88bd30d97157c5db85228387344c0d4cd271a7504260d4810903851b2601e85af01d91b1e67586c19982335235fc0f1009a03b216fc99d01060f1c16f43cf9a660f3c69a41219346048450384688d7736246cd46b78a2e) (ReplayFast.packedGroup 6 0x30e0618760883f053c3e042ef8daa18ba175c363013a01fc20f41c9801a0722155c2ef05550b2617584190591126e2db849a8f43210c3d04147891e051a3fec41106be0abc26c45958b2a266a0f2c1b703c91b3636685d18bda17423fdc17f04fe08423fcc95f0ad9049609289e3023d1fde26589ae8fe3106420d81868fdf1d542a647ed8996135413047eb897e12b2155c41905551fa66a5823884c3099413089ae8fc7265401c80f28fc309fc13847df81e6277c07540cb818e03240c340bf817e032c4ca47dd8b9a184a3edc4071345049e09189c9024d017602e805f03e107de4ca808103ed1d7e69d83538ebe35241a947d98042006423c81ab012610a23ebc06500d607c2031c06300ce07c23eac021003209fc21447d3932a0a2c51484628dbb1ce436e47d180960cca358c021003e006421386b08e572d2c5a481368e1f26846c18d891b4218d431e819d0e160d2c2f4872b0a05142e031850a8c7f18fc11b46439b16368438986351b0618f4321819d1b62140c387478f88f206ac1064777933e1e3c1e8c81107a1142e03381ee8a0b26942828a150a151d863bb899488eb268c23a81730241189e3b086271612042459a872f017a2c741044761932a2c7c05f8b090ec11f3e2d787b30de51f366048c1e8f97265458f87608eef267c31387768d6309ec3584427842e109a3e4c995017a0a4a234c5190a1902ce23080b308d1134e41c883d03110bb60d8800d05da00e426947af80720c420dec12f026206f413d46e5933e18c432f44bd897a1b923d3c2e703a91e261d881888dd30d8429f84328cbf267c41d888f0ac1170e1988a05065d163e162835f0cbd13f613f821b0a6a027c10644d3830e10e42c344a38daa168c07e44a1932a21ec2d7859689371b54269443f8a8a10fa1efc0c707bd11de1368263059f0b3c4cd4435862a27fc189405380a6015c07543df81361622134c0b90176061a0a3c477091a268c0c588f9028d06b61ef89ae82df195c21641438ea63632054c99f0762163440882d680e301c405484f109fe1f02044c087133901de158818a80e30224054855d133613c427e84ff132a050c2e1892b0dd201dc038806f0f3a058c0b788b7121a241c0d6416f82be266c4ca879d133e188c21887c902dd01de27e84f1133e02244ca84ff09ee15744cd80a90b8624ac49b862303261d7429c86e91262050c2c7826909fe13dc27e855d133602a44ca84f1133e02240a185c3126224ac49b862313321ba403b81b70e0a267203bc0770ea205e4371879d08f20a8203bc99b132a267c311899913461e2421a80770dc61e7423c82a0886b26544cf899b0c46064c3ae853905ce0564258817f048e1e9c0c584a1092626744ff843500861e941f9426985ce091c13481b7070509a6134849b06320c543ce87ae84d326544cf899b0c46064c3ae8539048e0b9c4cc81590ea205fc4d188f30f120c6418a865705c20fd43d2804303160b8c19484b0835b267c2ae899b0c4615542ac84fd09ee0b9c25184b11346132c4cc83d50da6083c0d6847904361ef43da82688f931b6c2d186f28f5f107432b859a8f13266c4ca8623121a1e7436984790f7a1ed43c447a785622672382c9ff07091ba64d0815f040a26722e1c9950b8626543ce899a8b87267c4cd86230aca2662240c48111e6268a0a1c99f1336265431189350f5d02264cf855d1336022449a8143132a188c3d745ab8c7218dc0c4459f823a277408f456f8cae0e121f2c99b0c720f920e2c1630add050e0448935133e15740a1859f02be268445185aa828726642ae81c5011224d427884f70b8605e44d188a31342050c15b899c8b87267c15086508b57268c037899b0b2a06ac0e0459f933618e431b865902be26820e2c089126a24cc4cf855d133613c427e84f70b5601dc24d8999038a18dc2b283750b2a193c0d581b70b3e081a0e2c659038a26722d5c08909e213f43a889a3114626840a182b71339167e050847c811313fc4cf80a90aba266c04484f10c461f044ca43ad89b613444d1895f0b550226054855d09e213fc1d6870502de1c144ca83ad015215744cd84f109fa13dc27f859f133626543ce806f0b8624ac2ca85930356057c0b185810dd202241c281e3041d170e0af863a8b3f1e742cf807703460a8423c459f93361e743a887a7134605640bf899b0b3e0b342e187f505ae15944cc416f933626543ce8193133e0af415c83890cae16340b782d70aca26623d3c9310f4d0ede1dc8a05076d1f0e4ce8389139e0e0a382c0a909e213fc3e043ad8152157427884ff0e0a24ac3e08995021603a41d647c1933a0f8c0438384875b266c33d83ac8e0b02a42ae84f109fe1c144ce80870f851c164ca899b0f3a168c4ce808907120ae43e043e5821603a4382899a811326741f289ff0b3602241c147c78cae16323e1c3e307091f0615b863b8c76268238dc3f50e351efe16682cb0f6f268c2d58a410b3d02a6054899c8f5f266c4cc879d0ac91eb6022835a8f4f15944cc47a5865e0ccc26d82cd0b391e4e022818a8e0b1e6433d85928c7716ec51e857c8947134432684b1121a10c40b18750886b0b9c21a416d82b6085c202414780060632054c99f0aba266c27e84f702da02a42518147078a1c143d241478152128c0b6855d133613c427e863b015205b42aa8559028e)))) (q (q (ReplayFast.packedGroup 6 0x1dca0a0c1550ada268c0a081350cd623e44ce840f13420adc1ef4075813a0d8c03a43df8a2a113216fc62110f620442c5418385ce1c7c4d784cb066905ee15b831882ab210c4d181830eae0b9c0c787551336267440081710f9a12fc3fe82df132a18843d585a302f6136c3a684130aa60f7c400884303061d5c3aa899b02aa063c4d181710f9a0b7c4ca87ab0b46188434e868510c21db42cd43df84fe032c1ef81dd036e01442cd8861094505ee42189a303061d5c4ce81710f9a1ff40c78755133605ec0bf86eb02f6200442181830eaa266c3ab818f134605c43e682df133a0b9c4ca85a30f5618843fe84bf056e001430189a302e2057c3e646038b1e1b3430188610b3606dc1ef46eb8dd6200442181830eaa266c3ab818f134605c43e682df132a168c3d58621133a1ff425f82b705ce0014366860310c2166c0db83de8dd7154c0c3874f02b11b364ca85a30c4221ec2cd81b707bd0b7e4ce87fd097e0adc173800507c61bac16f8553030e1d3c32684db02f605fc0ac815d0316091c321c03b0635180e0bf86210936128c028809f07e609fc3fd812503ba019c43e80cb031606bc20980a302b1060e0b889a310e21f343858871163a20ec68f880119ee24dc0b2875b185630046668db7174a35140bb8d351a1605d46718bdb17da17c410485ed028a2f9c5fc85f3039a0e8c6068c21186e084c117860106ae181c6f081711bee268c3668be30d9e060c61985d503f217643d2823519b2330c677860319aa340c6c28ceb1a2e23bc4668d011a5624240e18d3d19720d4c11c85db046208ec2ee85df0c851c2e4ca82bd02aa210c4ce87fd05ce168c310818f097e1a742af8b1d041217b46db88950f3a300438e881110c232e42cd8d45036e1c2c61484e1030e222c0af8245109d1c2e0bb8d351076347c685880119ee05d46718ccd17b62fb42f8814517ce2fe42f983a3181a30842fc85fb0c020d5c30389371bc237dc0a0813513460d9c6ca8c3704261d8466c8cef1a06345c6958d3d0fd208ec5da8625177e18f45e8819d17c61c2c367834b186617a40fc8503198236bc66a8d9f19d6217c118471d8f3a168c0c780fd0936014438e87fd04fe13840ee825311151c7623c87230e3a05ea44ac99d057a0b9c4cd87fd031e12fc44a89f709c2154c0c3864d02be056426d817f02f522564ce87fd031e1384445c5530e9e12b22efc5df0c7d2216213818b010a07d2438c99d02e2268c1f188710f9b2684477863a83030eec4ed83bc82eb05d40c087b68d9f2fb41d18bf50f99060e5ed86cf0abe0e920bbc17703061eda441c3e310e11b3e1048523176915ae311856a8c0737dc0a0813513460d9c6ca856d100233dc6858d030c0633346db8cd50d9e378468c86090fba189431e819d0e160d2c2f485031b5e367c0a187e91a7a34b46858d128f97109c10842098a2608243e54513960e2c2405f417d97ee3024289417182e205f43db435d8a7e0d7240cc09f103122063b08cd88e5f1d9c1ad42f78a7e0d8428c82a3143e0bda282c40f0a09082610481090e5e2cd22b5c79d08f10bbe40882ee85ff0bfc527856a90ff0adc4ce487d809a015c18a4871933a0adc38641ff93420acc0ff89eb08991dc62a287708b4b18842d2486f859615143b9486d93361e6c2b2486b93361d542b24869813e0eca433c1f9183e30ca432c35f030d0ece1d98a110769216e42d857290bf34040e1835283f31d440fc42358ea208d2109c751042517e63a885f8839b1d440e640078ea2001a0e7c751039d216e525856c8d07251c3414387933a062c14c82b1070d216630b887b10e5173e0a7856c896f154c25f84b688cb36544d182311b3e173c31a8d890c1e36142038dae88c3268c1658465012211821b2c3651339016602c820690af016402d83b290ab336c38b4853934a20ec2b945c986da026c2e4484f8a5207b2424c14f129e07b2241c4810906062a30fc5b70c3d144e1d18c1e833f144c0cf45b99346167452b85b8908f36ac6d684071b0a19020a3cda71b5223ec0a3483f933e02a43ad85aa907b1bec419ca2d0df11e7e3ca879f136120c63aa8762905709fc106808f040d20a610b81f2903b029422645998fa6166405f826d04b11ac604086b0903309fc10347038e06268a3eac0930fa9205610d8215135d204e0498126901b085c0b987968eb30cd44e483308eaf1d5c3ac81889017265413181f7932a04ac0fb4809848e0cc20d6c3e903591f5e40085728ea331041368c3e828b05145da8bbe8c5b33e467b83651339051e6d381471b51187e30f85a482cf1964357415382a6059c0c444ef829e13bc2bb45bb88361d422d0c8110b41072613481c88aff26842dd8a4d0afd18a6314862d0311018e0c58427010a017603187d700ba02da353c6a71335201e30a8790900b1cd435c86f89007021c0f6480186ca26723ffc1f313a607d23e0c99f1076223c2c1425b933a0e1c4e9838884af266c12b89e304b514164d285170a0917ce2f98c0118191ece4d0894f08611d4e2cb81570b351c86131825e8c3302fc2c9461388da1c822e6c5cd0c3108ee11d8618845308ec30941f983f208a20a2c14517ad18663a9861884631d4c6c7422f845e1aa41188cca8f4b08bc6634761845e331211ccd4d047109b613687b3132918be15487a48b1f158c0c385530b1d) (q (ReplayFast.packedGroup 6 0x34f46958ccd10f924761a284ea90bf06ec36588cb0412217c5df491b8e721bda37dc79f0df52466160818a922f1c7c2368318922b1d8444d485f976e0e5c58f45438a860fc202ec42700ba062a09dc85f0275080610081f28c371e7430d48078f3a201a30dc61b0b25226e660885519b61d2c2fe8d2b0c0a183444d490f884e1cb2485c79d0c2a1702339c99f111e18c42b0444b8b0a19cc0b1844a92072e943654461934614ec23049019b6e140a040c08108a123fe31c86370cdd23f64d086b911e2160202ec08100b91ab630787610d59067e261819e8d97174446586cb0dc123de14885be902704ac40948f5921a12d2474c21711d123ce1f9884691db0cfc2e148e982c21012473c56914b6153230cc2530c312396311859291c7307c10948d58ec221f2356ccd90d5904ee09d818a91a7082446945cd8fd217320f4ccef0c0906e60f481b891a717444654203999a151c46a419d833a080a0fccc0103f108e669d82388d1f0d8434746af8f4a3362356ccef0d5919c634486ae8cdf19c4337818887fb2d2c1fe8b4887ff14641b083fe912f20c430288968e271f74389422b8e96225a0fbc0bf03ed079e0f3822a913b266c3aa879b0d3d0ba61b082e8912b0424291487d99b221c6677874a8417146404381f081af035c213820b0315035e06b82bf07691426284818690c3011403645f9906222722e9cbed17ea174c46943559a5a34f21a7c81506aa0d3a0e4c013002a0722176c011001e0bb2117c5f9045d07360e6822e8bf717e42fd4223839a17ea0cec19d0445079e0ce81e68c0b2184302483190c234623a5c8611a2d05160a28894842730e410946e197a621c2228c26d08a117762ee899a8c3f1d2c4d242f785ee26922e4c6e10c3d1696318883089c702ec43e42df902216920a9c2df133d02e605c85c88297052c0a9423589c608d23d6c12d0f5901ee03d85c68b9701fc2e548e1810a02da44cc8991b4d226e3ee8d3d1135217e09b885e8aeb25842ba48df835609fc10f48dd983e175a46ccc0102f90d3e1a7842689f7058c0f641f989f607e2453c61d0c42062244bc6071a561f7469e87138fd2183e6ca89a31342360c203860e86231f1418845d9874a174a271c4e30746176209fc503027d1c0612682068d5b218435687e8835306a411c462d99da225a2a7c62d114d0d2e5a5813b169104fe16c84e7033a153c111834b040504f609e813e89bf236411a448d9b4e36a41b3848f091a137a31acd9f0e2618d46c48d85080e1c0246dc2311b3d166e20e859a91b3230c2ec48d7997233342a3872291ab335446448d38746307a467c0bf04a6087a0cbc1970315233661b82129167205445948cb97a221c233ac675048d1da619c8768919333ac44b434f869e2052463c523074909764cd80bd04b9226644c8da8918b0e945fb48c3874a1752460c2990779082e048820a916f153c1a548b599863352459c1b70a9522be2ea8154915333ac453c8971a25144e289889689530afc19c8332877b0ef41dc82bf09510b8e0c5824705c522861d28bf71811227e04f882a913b34ac30686550fba226e3f486250286367c380cdaf0a061c0209fc13f135d102634384088d4b18b444b45b18b6208d2307c62502861a943074899891a123c0c544839b4e120c6d448938e6a1ae437b446588ca061a43ec0390069211e04f859e87d305ac123419f84d60fa40cf44438ed6110a3a8c0bd04c6159a2d9c27b024d16862d985a08bbb1eec2888a4908f1001e00385470bb91c8e2ed85dc8aeb1ef42ba47158126062a229c15f02b1070622981c08d870d5c3614449889226820b4c1d7133206342da81688d8f1ce42d486f48d87181c3ee46a9816210a2316cccd1972151c36345e98a1e1c02289cccd1986335438a4311912615d2145c72306220a2a284c0370d8506e631f81b906d6342226ccb490e5621f40c5446584e613621e4c9a31b2a366c42342418bd20d2a11bc3c908c906e6316851317b61d4411b86a9037209042848d468e1f0f24387471387921c4a112cbdb0a260892307c3c90c1d177631685dc89f7144c5ed84fa8c0b18b430243578c5a0d5a0f4c62d0a262f6c3a881e8800f144c5ed800689c7144c5ed84e289db144c5ed84ec844f18b45ed85130ea2089a0d2c513034916c62898bdb0b6108b62898bdb045904262898108874b2f6c1d245f197b617c2005cbdb00162fa45ff45f78c5a2f6c28987510bed06761e4819c86970f241a548978c5a340244acbdb17cd21c65ed8be290c318b468146c3807e161a17fc9a30d8623c417f485f8126047a188c6ed06211c460b58158839f2f6c3168513199a073a380c3c90bd61c42241c483032a1c02427c14f0fde0dfa3fdc8490fdf021c4ce47d78baa175e2eb81f88f5f26944a787ee8edb057c427474b8ad229643eb43f187e207ea28ecc0f0a39198e34487bb0f21145628a89a5029e198c52d85688e470a2c51582888e3b26942bb857b061d11366008c0d0e9505060a0899e889311344f584488e17109c2a5414182822672375c1431b3d05060a082f713490be64d2840f134a14fc17c46cd883a0c42321c2a1103211e2301c3e30f5d128e4d088ef0af90f7e4cd827f019609620b8c3e30c8505060b889a30f9a12fc0a041558bb208d20a0c155134615b40a087b7059a1fcc29f899d06c2) (ReplayFast.packedGroup 6 0xed22dbc1890b6e1a4a33dc2e70d9910ce00a84328ca705145d281ba8367068c0d940cd817e0332328c2e7122d10c61bd843088971b64225413b8d0e04ea145c28b132908b6116879e8c9f268c0b98797014e048230dc61b1335185608b88f68bd3257c4a6406180420182098c8a50261005e3cc80168b8f185449c45bf91ca266a2dec90b13350ba617489a483ef188c0fb4575922615d22cac9a50aee29542a6421f843e266a0efc943134901f61b4807c816f1b7c0ef4083810602da0d0c1a11a65021604283828af71fe44d243b58a8a0ed212dc99d05620f0c12d4559908a1a5a2aac03d01d914be15e893a89ff0cd4024832a89f719ac0c687f30f6d071e25f81c689ef12fc3a64465920e252c23244f1922216f21cec9a511ce15344d184150739130645187f8895b252c341446d925a2692235c16305a5119e47389a485370bcc14d44658f6215ea218c2b906f213ec21843dd84da1e7412c43d59b5637842f443cf934611ac4f88466834334d41e781a087931d544a7857683df02140f742ab855a0aaa1c9c9950b5e1ec42cb421f88f2292410f438787ea15821c2c79d0da61d021acc65913490d36400825a80fb01f42e3431b933a0f8c01d838682f712fc0bd42c386d634f214bc6b5052d0abe48684c08537131425642859056062a0f1cbb513322e942af88c682631f942df407182620fb4091401580e224d400a899c8157203405540b5934624fc0c540718aba266c4cc86d3133e23944ca84f103c6026c2b8826d00e2006400f802100b901c62ae899b13321b4c0f1899f0136233c4728995096613fc27884f7143e01c405c83f3013e1eb406982bf016a0efa069c427031610140458796816b158c1f982bf016a034c3e8846483c715744cd89990da6267c472899501720fcc25984ff09ee287c0d5809f108e0834022804b0432085c0c58071057e119405a83be83bf1d6c142409b93361d543294077836e021c168401784da1c240f6401580ee265400b84f109ee1574043801503de266404f80a2802b086403b8995013615542ac8a1f00e2085410b821b069e077c156801483bf0a1c4ca83e304d2061c3f18039026209ec23682b1063504163aa87a281570b9c08240778aba266c4cf86230f3a077c278855d015613fc27b85550ab2266c0d5899f0c461e743bd809f040e05fc3c7834f042e24c417383f30c5e011403b86a883bf11e43698998820b134424c801d0f6502ae4cf855d13361e7434f89988147266c3aa86530356083201bc7530db9005e055803709fe13c427b855d1336267c2aa855913321b4c08289990156005c0518087043202da051c07104d2028a082c9950c461e741ea80f50c86022c04f878f0a5e078c1a7821507060f0414c846d07e604141738434820b0134021811e814713dc27880870146041444b84ff03be0f0c1c141df84f601c40c58187007e0d6a051c08b01461e5a082c08709fe13c427b89d707c60e041c280b5106602ec01c81df07aa04143f141df853608340ef80f6853704b421440f59336267c31183d911ca1d7429c40ab802e26642ae899b133e1b4c1a682cf132a09b438480ab01e9018600c8061085103e6406849881eb13fc27b807b030e01c403782190f2d02ae4ca83e30072146a00bca1f055a005600b8011002a119201bc4ff09e213dc2ae899b133e15542ac8a1f126620ec4218845126e267433d88e5132a266444b80ab05361e64384864f0416058c01b8799133a1c243278163112e0a840bf806f0ce2063c0c382ad07c60e0201bc595119e19443ba867103260f240bf89a30586109c35f80f507ba00dc40a80f9030d0a6e055855d133e24dc4218845133619ec4728995133a24cc27884f70ae2164c150877502fe0a6c2c28163100503e626486b28157267c41d899d0aba266c49b8843108a19ec472899513321e1c44b893309fe13c427b8559143e09b42b885930c3206ac150877502fe064c04f8585072608340b189a1011e02ac10c821b06a2062c13d852d01f20fb401f84bd030e0abc2224351933a0ad439340f9933615c430c81ab01f10d3e10b8219069e0d441ac818a8f6720341c4c18b048e0b043ac40778cae267414c8383071213a403b43438686205237fc3c3057e1bfa371c6bd0f65072637184b08137026c0e44833912e0f1c419489781360722419c071030d1e164a7883b0f091e1e4cd8689096504ae0d5812a87931b14338413f9b2a362c6cd83c91b6204fa354c7d908f206ac321809f02fe1e3c10b89270c5e01140c586a912420c8c3c347058a7e1dca1c1c99d0e0a0e0a095c17f040d025600f8019012a0a641dc40b7878e025409580b68f3f08242f68bbf1196236237ec5af12121bf237dcd83112d0cb61968a0f0665162616e86d30b121e7c41945898da60b7437d4267801a099c03fc07f0b1125462af8998929b152404f80b08f8726944af88528e4f20041e187c28ba7188c4cf44ed9336098c39343a5841217b45df88cb0a460e942e98bed09da0e8c2eb49498e9e1d424a0c5ad0e8524fe21d82c108d524f61f981d492770b5c33649398f76129a40ec81d088923963ce88e48fa7121c3e9492d85ae1532490c339124124a61ab8606833f15540cf452f8a5e086c1064927867a0d3a492c4270692205237cc7990d7a1be2490c2bf0669247e0d5859e90fb))) (q (ReplayFast.packedGroup 6 0x106c3f8856300560752174c2e7066502de12980b7134a14fc174899c838b07144d040b7816e265405e41d1934216043c3857c816f2674125809f0a5e300405f899f0c4e17b40a2800b016e0b3402c841104a6134c3aa875d0eb62fb438883a317f232e42fa8c0d184217ec0e880bf133e134c3ae875b0e2232e431385ed028a002c6008755074617d45f68bf9181a30842fd841100b226741b58d0b1a8a02dc1668d1f1b06094c5088ccd10de1c142a38de10c020d5c48186070d9e1f74109876119b233bc3a58d2b1a7a1fa46db860e83a332e404f899d06d6342c6a28d1f1b0633341f9854707660ed4300853f06ae240c3038db70fba078c0e8452f934610fc16480ca89a7104402c809f017e267c4ce8627133202dc166825309a615241f983b289a70fcc4ce89a109a6228c04f82cd1a3e0ecc3b8853f079217b40a2800b18020e8c2fa8bed17f2267c4d088a30cda211429f899d06d6342c6a28ba5052e1b2c3888cb9199a151c0f18db70739134e40083610c3d128e0e9818c88d310444d08243087201cc3fd445b886e0ffa1c1c99d06c214641c1415397da0e8c2d840b782a6268c05b841b0832032a1cecd8317ee14742fd81d10c021b0a1b7c2ef05ae0a5c15e430b861e26c44a3894482a702f458e8209120610444d08d8300b2347c05b89950192031c3f88437134a378405f830b082a15241e489990f6e2fb46ca8d45080e30041d186cf02a602f458e8209120610444d080c9016e031c21b89a5133e105418585490792300436783a31b06016468f89950fe237844cc8bed1b2a351420386c506de0e720a9c39d133e1e842b0815305ae211433888b904e90e762f6814500162fe42f9844d042608bc6db8cb90ec2078c3eb889686df1e840a9852e861702dc02c830b019602b40578772861701e440c430786c22672141c53b08d107160b181c514b216020e9c9a111461f9c0e984a302c6212205bc253049e10044cc80bf0506135426889a3073a32e41b783070616130c25d899d082202fc121899f0ac221144d088a300ee0d341bf83c1029e2054396865d016e220a1b7c36f0ac10e7612782530822016414184d118022ed4329800b1332157c5d281bb177e232c5fd85f30a8e36dc68f845b1332094c23d824f0802131420889a10d7a0a0c26889a305ea0b9c2698755129e26744cf83ff073a0af405e87291329134e22a899c88b72fb422685fb07461b3c10987610bfe26741b5899f07fe189c6f081e30baa175c66088551a8a080c37d44558d1e2692215c2c50cc109d62a4853f0aed081e10c866683a3378438986ac80b301641298207134a09d41b0899c82ef2044342417593461fcc0bb817503a1081e05e820704a6016412784d10505081e103883b133d081e58e89951332094c02c80bf041210ac25387550eb61d742088db70eee35144ce83ff040d10ae4d184111342228c12980590efa26744cf83ff0f850fc63bd89a487570bfc4cc431783120f4426942c386720c5a02cc0591346094c127824b0596151450e82e707e212bc25d84c308561a4c123833507560fac40a8270850f26943ad87c280b3105405f899f050e1c245f685f10ca62fe42f9899f0c4e240c2268cb90bf601642a38ccd0c0235146db841104a6032406384371bc226746858c0106ae0e8c36782130ec23364677874b0586344c1018cc10bae078c2ea4287817a03240638995086e21ec4d287c3076220ec41f420787462fb42f8865317f217cc481844d197217ec2a38ccd0c0237844ce8d0b18020d5c36782130ec23364677874b0586344c1018cc10bae078c2ea40598496115422d845908ae106c20c842b00b2083c1038287030e017c01588088b1b162c529858c8e23267c43d88828e131c243aa89a5084610840654709933e1bb4211842101951bb620a89a50f8620ec44d44ef86720cfc031416182c220a2227c54909dd104622784110826032a227c2e70e210fe6043876c82771e64384876c81fb26542d180fd0b2e014409d83f886330584227420188a6057c100428b86321bb4452428985120a2a452c315083a0f5c2cb47eb85221dea388c24f04a61faa23fc5af0de505760ae871088f71b4c4cc41bd837a11ec23f8766913719a44d146f193361b4c259431785620c5a264ca450de111be4d184c908de0f3a44bc99d1a160dac44d488387a2162a423c0bf0b0520ce441899c90070d8414c83be8ff31eec0d581dc8fc7008401182e7048e0b04268875888bf365422f8d968e8b269445187ae8ddf16bc377467781d20f4433b427d933216d439c827c81cf20dc3a284f081c7039c071837e8343158c25540038752000c0d047d184fe211a2cac5951349196632c87ae89a7134c09846ad84261ab23d8c3610a99165632c894f0b29122e2a4848a8dc7242437142858a9217a404a82848f47027c3e545b384fe16ca3cfc99504c603c2389cc0102f90b0e6c18d2d0c1a0b0c389478782c61fea371c6e313411dee4af857b149615ca3a0c8a3129e15ea393c3910b1d1c661a986db86d634ea366c08703da1fec28c856c8cef1b6c33b44ed812e238212ec99b09da27dc12e46bf8d8a2662359c41b09551aa613682430b810a2620e82888d2f0af44d243bd8a7e0ef2325c9a30596192a349c02100321332343c20903c51a0e131871883df14a40f743b58596) (q (ReplayFast.packedGroup 6 0x267c01f83f300c223fc16683b3133901864d081f7133900fe1d18c01077a2cd408485ed028a2fb45fc8c0d1842002c2fa8ba50d961b3c109822f03c617542eb87a50bfa04cc4cc855f176a267c3118b1f02a6330c42a86050072257c05c85ab0002094c6148d45013e347c4988549017e32e403082031062070c69583530c1619543f4823b046233341f985470f5a02ac0dc80d71b2a369c6cf862b1b6e04fa01cc039134224c414b8998807302fc1de8a5b12621b640c98015081e033c27a827300720c744cc403991d21afc2c2838d034e086435f858502c6103c01c803f097e01b2067c5490d6d01b622580cf088900fe0c5827b007e0d6a01cc21b042a086420783ed07ee12f422584450072067c15989af069e062c13d80db007e01b21dec631133d0ed613f809f04190e7605e827f1025046608c82d50c290df668f81c286cb00f437943459a1626742f086da85471e0c054429d932a16bc3a9428384320f1c27641f7802a1ba202bc34506690126024805706b501de28c8077002a105c28640618c46265405f880b03ee1ac4030826d133209d60d586d30ae1094e2ae8948849f18b466685da83f70fec26e81fa849706ac263424389921bda115c9a10d6a18ec3f28188840f02dc5d281ba83af1d6c3dd880683ab268c3f8870683a7021c22041d1818e172a0b8c9a1056e12fc205881d053a091c0b8418386c20a0a0c0c27f09a20fec2a0855082fb33342a386008253007415f8802824b02f413f8705013e14fc1f982bf105600c40c580fd825a011409440e78b6a1642062c8110b91010e1b280430301030e26a8182816f26645da855f0cd902b622688cc806f00dc37a4085855e076a03bc4a5143e0a8a026c0190042018a013c02704a636dc4cf80ad082226840ea86270bda05140058d4500b2347c0f1890317f6113460085f3074605f4109822f133a0ffc6f08077129e2fb42ea85d7009901de02c8027015a10444d081d51346228c1298999133e02fc03b8d951b6e189c0f18903180205f42f6814517f61134109800b0be608bc4ce83ff1bc20dac68583a30f3a11ec6a28d83016e0fd468f824b01860d94431885d018a1d545f685d50109031625382970aee09d415e85e9017a027c44f80fc818737844518d45080e1ebc2338bed0eba1d6c2ea87770bae32e448a40ad84a6009c22a899c810b175c0264079853202140c54077932a02f203ac6870ba901366858ccd0f4a17f466c83570e2e013202fc2cd065901366c18074804f009c17b899c80870f0c4ce4031812e017c1064027933e090c1258027006226740218411134217fc44f4043842e199c04587fe8063267403c8077067e009c01880b707ea283c2488999086a00ec0268043132a171c04f812480f301641b586270bda051400580770a8e32e40ea8411016e0fd468f8253053202b46858db712062fec0f185f31a8a33341ce402780ee30043138755004e0b5c2a381d512061b3c05e8cb91802189c2f6814500161d541d185f517da2fe46068c210bf6084c3b085fd134610446db818f1b2a016468f8b1d199a33646778605074630044d084071b06031c6a284371bc217e435285d70d0e175203bc0270062136c0ea89a30822268412180bf133e266448486d300f21de43be82d703ae168405e899d05a2128403b8157094501e620889a1133e10544cc86d3121207544d180b7048602fc05e899505a221ec3ce85af094e06dc23284a10ea61ef43da81d30192031c0c2840d0dba10dc37e81630d7221240c680e70e3901d64ce8d0b06d608aa013c001022e046420a81d5134610444d08243016e267c42180270fca0f443d089090186267403a87771329009e4ce82530c4e240c6db80010822075405b83f500b2092c03c805906d600c450782530c4e240c2488db703aa104419f843503c6009c329800b17f617cc65c85471a3e342c0638ccd1a8a10dc1ce4079818a032c03c82170ccd03161b58cb90ca6002c5fd85f3089a17ec4218547180226844d18d831a3e0a640568de10e8a1b3c10987611a8a17f468583570c0e1f74307887d0fd101d603a8469018a074421b88d10e9102b628083bc8063031c1038031015a032a057c14f129e267421380af00c5081e173807900620afc05b824f0496094c3338543095e12ec2618815124a109c10a821b133a0fd41ed83c10e8e011c2e141f58a9220620f9c8450cc502be04581f280630df42a4841509f210444d083c9133a01644ed80b707ea090c12581f5016e0fd412580af006201e41038667042e091c173833483eb06041e181f505320b9c27f41f58036085c0fa87ca86fb016440c877300f202bc06541f5811607cc1be81f480630fd40c38031076907560ea824f04a60b9c26884aa83ab106c02c82cb016e0fd422b885703a9106e17384d10836093c12984aa88e7168c3a142c193460b0423983ce8d1f20ec400886e8bfb17f46668cd88a47082429146718c4621b20cbc72b0696065c272466d977e232a2e7c617163d082e04381f10416173a330c83b133d197645187c28c3f14a447445ff929e15144d188a304e90c7e4ca8487063d160605f86d30d5107fe0ff84268afb1ce42c8453b981a3082297c7b90f8a26c2269c687115d0ee61818cb880bf017c03583b8883701644d180b707ea0b2c2a2885703a90ed6015832a83ab) (ReplayFast.packedGroup 6 0x14a40af815d0eda0fe402687ff048e06dc4ca8215102a0a2406a83eb00ad01ae03589990c621d8c1fc85c7132901ae03f858e80af0f6c2044025800a020c4fb80270c9a01fc2a940058106015c17880e1004e0104122852902c2018c012800509de170a002c057132a020c4fb802705e203842948041048a058403180250b0e1074002899f0c62016c26d849300d626640418057132a267c2ae89a510f6036c15185c680d71da432b879d0ea601aa012c99505e2063c012899901a2267c31880830aba269443d83b105ae171a068c4bf01a1015e04180e1004e0bc402082450a52058403182b5057e267c31885570ab6074c1a880870a960854176802505760e1c02b84cb07ce1c3202bc37700ae0d0a070c0830aba26944cf85a51331033602581dc810726740138083019a038420981af08a601bc1338755004e159c0f083b50bfe0812070c99d00fe163a066c08304ce1d544cf8027019a265431189990d221fe402540df933e265431182d110f6179c3c440cd802200344a44083804e020c4ca8263133a1ff4294807f010e187c0e9874f0a961db412f82150ac61c9c140838f0082132c02e829907ce0ad4398409d867204a2041c99d05ce03343fe802700fe26644cf8267010612fc0eb82bd031e222a041cbed176a0f5c0fb8267027e30042f885f3004e1ff403f874f1332027468f8de106d60e8c6a28547097e075c2af85c70eba33346db820708020c343bb8bf5010632e42348c09163a2e942fd888102fa148c0f488c30c0e237466086a519aa10ac6958d3d0fd208ec11b837d06a503363fe802700fe1d3c294899f07e6027c13f87510ace04740e5812704da0994025858f0aa60574229806f0972033427e850b031612fc25b876907b61fb206dc99f1086031416b85c6813b1ff4013807f0e9e099c02d826f01b6266203fc09d06c601fa06dc99f04ce20ec02d895f03ee1ff431180270f860a1c3ae82eb0eee1d3c1cd84bf056e159c11e80db133e05bc44781dd0096222a06dc769038e109c266866702fe16743fa82d7031e222a068c33905660c52066c9950c4612ac27e84a109aa04f2035c9990f761b4c0b4404183620102034c99f0c2e21ec2c5405b93460b2c20583cf00b610ec26883f3008a0b9c19f833680b7268c4cc84d101b600644cf805b00d2266c3dd86310da617042ee826d09d21c2a034c9a300cb102c26882e709ed016e17389a309a2016c146801901b6133202dc9a30a8a0fcc4cf809713321344165840b08e211bc110805b00ca01a41e5806b0e7e12f425a874d01c2037c4cd86d3019a03444cd86230a090346078810d041903361ad811f017e06ac0dc405b87e6267c04b89a30a8a266426882cb0816192c1df84bf0e9a12c44cd86d30d622654311812300b600bc06680d1036a06ca091c12300ce1412091c99f13360fcc04b8123035615aa282c79d0f1d08864d18545044106e64cd81b9043e152a280c33b07d60cd227cc03b0315045608a81170eba186a0ffc219087607fa104c2090dc22ed429144f5807221aa279c9a10fce1f32276c5d90746219a26ec2310c6a1c3a264c889098f21d44394057857e015a20cc419058e1c0a1e7c9a309a20f3a260c10910be2cd2061c99f07a2030a253c36100ed129616583f309290d0e1a18924892b158c24a8186844309e41108093041901de29e807689471eac37744918a46230a234cc010746302447144658eaa00542ca410982121b845da889488ab054c05b444b974a157c46940ad8be202b20cfc3bd078217cc226819e8617228c185428592be0a12219ccf10e9510ae6788830883733c430244118f4a17f2206c7a519b50fde3b085fc87db1d8466d43d78ca62fe21e4c65317f5002e329800a828b05145fc43c1828a2fea1dec145001508961128bf6841308242e8438d841217b2084c1090ba10dbe421836e82e30b9c0b8407980f226720ebc6d903ad0d7e3f589a4845708ac2bf422d8c5216da0fcc22d03f10d3e36987b50f2a1e42067c0cf13350be604f87e0808720ec02141f783ee0be2160c4c11349013600f804c852f19744d2413b84da04ea139c3c91349099e28289a484a71b8c4d0421381f619da08cc7df1329042e085811883c7216c4d241cd8b1a267a0dcc0bf0d51069e4078839026102b62f980ac833f23340e640ad815a073201fc3f3007d065660083a30be9054e08485ec827f30041d1853a824b2e940dd8145180204941d185fb184230345fd80b682530acc1eb41259802002c1d185f4820b0d7c21540db9346102c16040d7829e145c0ef40cf8dbe1442061c99f10f6188c2c640839436020c2a940b18026099a055c6c50719029e0ca889881070adc301406d8e560d2c29984e480c3029c2024039807218c44cf403987e6027c29f8039017e018403689950f5a267c31b863910760a444ce80a306c214fc28c84270866020c4d0810501a5028e011812880db188c4cf4061817e267c311899500c20d844ce4061933a049404f853f07e602c43d68999012a01b4279806101a501b600a83fe807300e44ca8623133d018604d80a303560a84047852c807f027c13f889f0a5900e60cf83bd007202fc4cf85ab000202e4129803f013e24c42a4879907e61eb423d82e7133215c405181ab042a086c2138071057e030c490403f92be00e404f892f0a92))))) (q (q (q (ReplayFast.packedGroup 6 0x4541ec80c319720d9c2a382e7056e12fc660840d01ba0ddc0aa8507119201c446b8d151b6e079c0f78157014d030e4cf89950f3a1c4416884a110f60a74061818503ca0e5411985ee86cf2c741c68bed028a0ccc2268c29119a02b45fa899b133226544ce85d30da61e746008c090746219c20889a306ee0554661840d01ba35146ca8d85134232e42a382e7056e12fc102850702c6232426b80711b6e235c68a81e706ce12340abc33f00d6055c14540a7814e07ba1a8c27d06a21b1a1dac5470e450ec606580cc86ef2ed41bb8998874f09fc00f80210faa27c4070439b87660afc214438f8a8e07a21bec3a311c50dde5d2855f0921072e0e58d1286c711cc0c4435b835e1aca1a9c7e91b0a18243af822905b107be6d38147085e08640f7406382c2018a1a8c1ab07b90c366d7830c868b362c152431988760c6215dc23105750d0e0a18633080e365a16dc2db0fb50b666c289a11b120a94368850304820b640ce43378d460e9a0f3c36b03cd0cce1c680b6864b269442185c4862b36bc6c48d9b06190ad66cd819d1b620ad2186c14307a90bc6120819c85cb099417242ed87e6027c07e42eb974a082216fc36b0c120d5411482de8577099415d42e5856a06720f3c60906aa079a171cd270a8e22a216cc2d90c66050c16d8d948547362415142df8c4a1fa413286eb057706746d782b483cf1f743f486250dd609946d781e7056b140c12042b38c8236b2118c2310c550a961188da08287050c31542a382863682144cd2b0c150a1e6958d3e85030ef42f9400b801617ca137c5f10be509966f0863c84bf37842f542419bc2090212ccde30c7908f66f1824083ff07fc4d042378c3a1562113c56b1335045608a899a80830bc402042258832268a082c2e50209084e31c82128443068c346421d84120892106c887098d081e1ab8608840718c405f88128403089c1b5863e83fb0abc2584195801606520f0cb350469077668f865500e234aa0ebcd1f0c16181c695836b1a12020a038c0710855025e04b83c7076d074e40087b08397330c10141c3982e087460a40df81be0d4a0dcc99d1a160dac2ef41b5849e344a0d9c755134900b6600802c83631d543c24131919210aa097c0bf00b2164a017c6af005d020e6608082805b2314016411d918a1762041c40d010503be2a388d481b32694451827281a322dc6db84e6812330ac0138c28811b30041d184de80ab13d44cd4033912a1eec59a402f8a8e21c2016cc09004b0e8c4334011868a0d4a006c9990362266c017802d034606cc00687f90ae10036008800f001a009409d89a2804b068c4cc89a5036606c44cd82cf031e0b5c6148755176a2e9459a88950abe06ec05b88c517da13b41d18c01118605540128513078211344668cc3081a0234215819f08220374019802d005e015446b8d151a5a1834666854719723784008800f001a36dc09d8d950ff234544cd8c290ad6265458f8d45026617dc69f87e9047613741a2835280ab22ac421899b059e0044007800d101e1e841668055059a13441f9849480ab268c09881dd013e1fe41f98497133a09e4146856b06b60ccc26583b3132a03642a481fd0a6a0154105408d999a3352014c909100a1b744a0818c804b06c44cc81b30346063c017802d005200cc07783f3134203444cd89a505ae1d5402d89a513360b3c1ad89a1097e210c45887f90b8215ac3bf8995084e09ec09788e90a4a147c06b85490f2e23cc048808d051a1d9c38f802481df06c44cd811d0c46265407783e3133903be0d8899b134a26640d181b3059e063c16b8755134204743118995005200b40178843101e03bc4ce861f04f60ad4386411d831e26940d8899b05ae210c4cc81b303460b3c017802d0b8206ac08e83f50ac1047604f811c836706c40178029133a10944cd4169835608320aec659134904f6010801f003209b43cc879d00ba265209dc4d1094904de66083ec8253267c30b865e8247330c283411f86c62192078c99b054a27dc12c40e18e2a1f2a06fcd1f03850376038841a81b70b2c2a283f310d102762af88951185020e2198071999a335202bc99f0c621f02021c09f03950016002899c804b132c2754005810609340138005019a01c4002809f010627dc013841302ba010c17384bf013a010c15b84bf05ce267c041855d13ee091400283f3013e093401381dd008a009402b841302ba0a6409385570ab6188c3cd864d09960ca4192828b026e04f40c5848905c502764ca809d0b6501c603f858e80d712fc0bd84350cae166a021c99f010615744fb8245000a0fcc04f824d004e0774022802500ae104c0ae819300a226644d2805b0da601ac2d982bf00e2010c28a4071810627dc209815d004e001404f855d134a09340ee80510326267c12283f3008a009402b89990da601ac2d982b5024e04bc038805b0276155c2ad83510e8a036c0b1806f107a206439e85350ece12f426584851239036e06e85350bfe036a06ec20d088a111c06e84bc81b712f4222406b933e265416f80de80af104c0ae805b0a52057c1008063057e0ecc14b8204804b0014041824d004e077402880cd0ffa27dc3be878105d6061c2a9845302fe100c26d864c800b0094041849d0996283c2498005133e18c43fe855d134a09144fb85570ab6009c03582b7004e1de43aa82eb030e) (ReplayFast.packedGroup 6 0xa2416881ff0d75032612082af1b5607fc1594097812e005417b899c816302c44908428812f025c20783ff133902c602288ec812f027c29f89a1133e26544cc899d05ee129c1ff83610842108c17383f3012e1c1405182cd0162188c3ce86d301921a7c32180df126205fc10b84270b72091c02282328163266c05881848467136c2e140c9813e02c40e080c904650cbe375828883ff07fc6c2400b85d6002a18ac3d700150bae17583c88603047401242398bc2079c11c40e78b52039a172c88d0ae9030e13f80c2814f02144ca80a7113108ce1b0853f046506d609181b485bf265430b87d2810b268c04284a713390b6e267833d066908de1b5823685b304741be42818b520a0212fcdb104bd0b466d88900855f36c428742a59b5e097a144cdaf120109966c58d9a84b3330c20642519b6e0962127cdb704c909366db85e4848b0d5c14441e983d2181a11bc41b0c11087610e851c83cb093c21541dd919234520ebc26d04c6164a0eac5551329037e06f899a83a313440eb40cd8f3a0772065c0cd134902c60d7874f019602c20e0c36903a103ee4d2894712b215b2042c999132a07544cf862305ce268c3f1879d03ca342c0428b1d071a2fb40a282a5000607544cf813f01f6112c5fa8469045e05f41ab8c01181226542a38ccd0c46269441d8d450eb61d7429c8cb9110221c40e0837683cb15142b282bb07e603e20e0c99d03ca342c6db83a31b2e268c46e86a51a26079c12281ef11ae05546148065046d02160ea8085133226943aa89950f36267c34f824d04a20a9417386ed1346019426889a109620c9415786d30d7a1ca405040678126049c0338270810b267c4d281d5054a265431182e70eaa1bb44d189990da61a440d58085134212fc43f84b503821122042c623134a1d5434881ab064a1af405080850e510aee00c83a6806b1384164803483ab26744cd89a309a20b9c16585450592138424b81d502f204ea15ac7d50f6508de13f8d8313420b7c6d38da909020b2404f84e1099a1d3c21f80c981960322050c9a5129e1eac35e87570b2a028411b42818b6a0a02025c83b133d00d617384d107e61d3c1ad84af0196061c025803506020e82152c99d1346036a14fcccd005d0a7644e899884ef347c1b586aa8373347c0dc4267934a0a742b9423986d608e2122c7e9048a08ec16d8d831b120a9415d8343080e09946cb82b480b7365c02d82668143179c050827704e10a7652c856885031a041a0857c84cf236c6c1831484af0b2c27f42458fd208ec46d82ba84670fcc44f88c0844f342c0f741a99a3e0dac0d4420583ce1fa20ffc2db1b0507be2f0871883cf0dac1aa41e586d618220eec7350d721b4c37e41d789b60eaa0e4c42108461d3c0c2c99b01961a9a0abc27f07fe138421084230762116a0a3c26d0f3a095a066c75d108215ca064c29f0a11000e4ce800305ed030e06480cc80e330041d1837711b9000e4ca800313320e5c4d08071000a30aa038cd45028e26741b58d1f0186151c6858ccd19722c741c68bed028a0ccc22688cd110221c435580710aba26642af80fb0bf618041ab8bf5176a36dc1a98d271a261a942768ba50a45051e4d0899d0a5201c44cf89950006185c061888f0f8220ec179816f028e30ac122816109de05ea0a3c995133e000c30b883b111e05bc3e082f31a8a26642af80c30a8e342c6668cb9163a0e345f6814506661134466888110e203ec2fd860106ae26844ce82b717ea01c45da8d85132a36dc03284bf0aba05ec0e3867b134636541a0814717da13b45d28522828f1a9468982df091a039e340873901cd03ee0a282808007000c16583f305ce26640a389a1097e102c26881c902ae26544cf809f0a8a13fc0ff80df8c461e743c740038006365458e838d17da0514199844d0502030c65c85fb02ae30a446683f700e200542a38d8513422fd46a28ccd110207a41d18c011812219c66086a503ba1fa437581d7045236dc07d80df1b11057e5a58b4909ca1a8419b40038186055c614807107462fb458e8c01002a35146db838d028a0ccc22688cd1a1632e45fa8c0910ce020c14085fb07ee0d5c4ce8d95134636143528d1305be369c00184d311ad055e0a38005134103764d0820502be03720a3c99b134226740ab8413028d055e4cd899d134208140af81468187030c17b899c818b267c3bb80c50579000e685899d1b0a268416f8da911f6123c00186090fba36144d083550bc21fa43af86eb1b1203ee31986d105c9030e4cc80fb132a266c4cf8623072e1b4c1ec8227022a1ef406140fb80e203ec2ae89a481f72674038899501f62c741c68bed028a0ccc22689a1133e185c32f800518562334056817d06d6347c66683a31b6e351400a8d8517ea300460488670d5e0e3c30387dd06ee0554661851303ba1fa406f82d881f7268407d8413028d01260228049065d03ee4d0814702be0812074c99f01f603a43108538828f09fc3fe83b101bb13842c740a7867e051c33f828a80c709b4031407180e209fc4ce89a10ffa0014270874f04aa0324065855302be0812038c0710a622682038c07104ce2682038c99d134201c420783fe80e326544cc83971b2a268c58e838d17da0514199844d185223340568995133a266c2e98d8513422fd44cc86d30f3a17043de8c010746302443384111a8a)) (q (ReplayFast.packedGroup 6 0x6e20aec99d07c60ac412d884f03a5054e0e1886682932fb40a9814508aa11345da8999174a157c44a82d8825f08244508523176902962918895163e16f459a4061814a0182001c0c300050486043826b0a4e07c206ec02d010a030c001866b0f6e1fd434489950f3a0372061c121133a266c061855d03820ffc093c99b0aba0722090c121133d02d643888a9016904864ce80c30242005417b4121933a030c1ff80c3005a021420789a103620bda08cc8770ea503760168085132a03643db87350fea0d8a06cc02d09f60212061c0c3134a1d5406c8999132a04644cf40d9810a030c01689a512be036400289a0818726744cd89a5005a1984042895f0186266c01689a5132a0bf409040c38186049c4cd84e1134a00b433080850aa61d0406e41279342228c0f14121934a00b4330808507e20d7c20a88a3031e037205ac23703ce02d2018c03f133626643698030823319c44cd4031807e266c08c8031133a087c01c82f68233267425389a2806300c44ce40e3999a00ba018c03f133626643dd803101c607dc4d040318a7e027c1f98361014600c2071c03f1336038c0d882f6813b2ed404e899881c7268c2688417134614f401f899b13321eec0d5846107e6027c47982cb008a200c4ce405580aa20cc4d0405581c600fc4cc8055133e2004079c99b134a1d541f2815d0c6e0dd2071c05506c2267203bc27700ed02d63ee87e90c4a1bac12880b481a3236c14486bb049a36ac068819c80630fcc04f81ab02d20a844798031011e1e4a05ac289047a067203bcd1f03fd01564cf899d05ee00fc4cd879900ee0b9c4ce83e313321d5418e809b06ea169402a83e5057a06ac05f82810e8a027c0a78295083e2684093837b01c61dba03bc077134621ba03bc99f133a02d44d28077134502d64ce80b501e6267205ac03f13361d544d1883b0cd2134417383e313321b4c3cc809b06ea16941f28619035618dc4098465134205c415b81c7016903ce01f899b0eaa268c41d866913321bc423d889d07c614c40ed89a1098a130c2ff86bd0f32026c1ba8087025e0d940d583c501e6204c0fd81208143267468588a90471019e16e86f6807f097403382730eaa267c4cc899d007e001412e403f934206c44a788a30bfe074c2d2803e80cf266412e86d3134602842ae841700ca0b9c268839f134223d412486f904e6267c4cc825d0b4a1cf409689a309a20b9c20b80bd00ce14f43278388814309cc4cf899904ba169405e87990da6268c3aa899d07c60464179806509a226840438325073a1a3c13f80db030217fc334874d098a130c3b286f902921cf4050812d02421e7a08cc99d07c609cc4cf899904ba16943cc86d313461d5403282e709a2268404383250d7a0e7434785ff01b6060433487af0e9a22b426284c30eca16ac37c8365039a1cf4323812d023204860de8120816b122c05a41738996135419483270e5d04864d18121079e05cc48c4285920a1cec37b4281863a0af42334273934a15744ce851906b902765d2809c84cb02f413f82ec84bf0db4295412d825a00ec19f8860846b0a2416884071b2e1aea102c7e3093100fe05e803e83ff342404186c103e7342417182868373225418040b588ea02d20dac123036a08dc0dc41e5904613c20d0c4d1034107862d6891a83730814064419f8fd203263ee8232814f048c0f24097846e1f744548205046501b62038232805b33342a3802d18522c741758333133a07fc5f680ad0c021134466809701b636541b58d1f18020e8c34d88670d5e07a41bb8155116a151c6858d4504bd00b6016899d1a8a025c06d8d95163a002c175833306d6333468f80851802113400289a11b06101c0368bed07461a6c68588e3045e05f405387dd04661fa4355802f06ee2372021c04304c9029e4ce836b1a3e342c494406d810a025c4d2802d000a2684451827f07e626744cf80271332027c3a2827303e620040218284805b26746a28c2b163a0bac199836b0a8e333404b8d1f071a3004226819f01b623343008d951a1624a4152899d06d6347c666854718562c74199838d033e180468589291a8a0a746c287dd134226543d589990abe036c6ca8bb505d611344668c01133e025c0428ba50a4600b4357802f04ee1fa4053887b0b5e097c11988b51b4e36a424788f911f601b40f040a7933a036c6ca829d1b0a35146668d0b18562c741998bb505d6113446689990abe2e94291802d005e09dc3f486eb06d6347c2a3838d033e180449487dd13420adc25f89950f563004173899f012e021465c86c11152349c3af80c90d7606e418688d71b4e36a424788f911f601b411a8b350c2e121c053828b00320a0424642a597da0e8c34d88670d5e0ddc0aa88b504bd078618f81e0853b025c4cc855f133a0dac68f8ccd0a8e30ac58e8333071a067c3008d0b1252036c6ca8bb505d611344668d45132a2e942518523197200b444086c104bd02c604f83f3016108ce37581430465097e1b58d1f026209dc3f4823b1152097a064c097134a265414e8345019201946ca41f3934a02140f988430e89099604f83f3073507fe0ff899884bf349c3af818484670a2415282f081930994319825f019206720c2c8db0c66093c0c2819c83ff025c4d28995113a267a004c95b001107ce4ca8617134a02143cd875503e61d120c2c24101bf) (q (ReplayFast.packedGroup 6 0x1f645589a480bf21144d2405392462692024c75d1349011e45189a48083252c4d240398eb62692019c80d04f6027c213818b05f202043c7401d933600cc05240198712006400e8498802b26740208c29133e00c45f68015163a0e340a280e51346266c0608999089a23340568bb5005a20ec4af8547132a0e8c6a288a3080e36545d283850da6157c05583970b7e0454063852301ba03d40468c01166a24ac0a08411009204e465c88d70246333427283a903ba04c411b81e70bee1fa43af823b046203440fb8d82802b2664020899b0da626740238041133600543728cb901ca268c01c899f10763334614803117da223c21682cf0c922c7c1c68145027e23344408547024a18040608c0101fa360c1d18d45080e36545d2855f025e219c3608131046e1f743128d0b1152079c3f480d103de235c0aa8376802b267c07289a3006201044cd8039002a267403e85190a7e027c1f9845b014602ec3d6805e808f267c0238031002a014c4ce405f81c2034a029c3f30172027c29f851906c2028c22d809501761eb406940478a7e03f44cf80310082266c07289a30182228c01c80bd01da144423b892b12621d740818089133a158405483870eee14641b0804d04161bfc32b856f0f161dac213843109f2014c41680eb02ee011c02f866e8207040c28c899c8207040c043899c82070b9c020899b133e03944d180390a2224ac018847701fa0304451876b03e20864123899d07060d841f1831b070210d4262843081fb005420783ff133903b649b8510818f13045da89991852266c0b48301166a1eec05240c19342103c00a83ff13390106020899c80ff2e940848bed176a225408e88dd18020272020c041002a055a03ccba5176a2c7460085b0808326740608079005a010402c801507fe049a03cc0c70083010403f899c80830054020812707fe2672020c53f0182267c016888f1076265400a82e1060e195c4ce825b07fe146403f8437008201e444f40c1802a03b42108423087203043a7827f0e4103b64ce801507fd0306060825e81cb005420b8183133903864cd813d0fb102a64cf899b0c6202a425940318062030a06cc95f12260c42067c79d08fd03364d282910af5032616b89a4818b26642af8bb5174a031461586310c462cd458f813303f103164cc855f174a06ec05b8bb502d20c0459a85cf0a4502f63ad80ce80cf134412b402180ce269200fc019003e008402e406d9b0626844d18d9500d902ce17387328123157c4cc400992260022047c947134901be41d89a480cf20ec160404997da023412c40438262268c6ca8407012d00f634c822c80270d444cc400f91ba00ba002cc29185626944cc86d3000a24240d7808f134a266461581931852003c15e821305de01441f987d0801f30a41318c2b133a26940028087133206bc48481930122003c3c1875d0ef20f443e386c908d61fec2dd89a3114600f4160856d0a9209fc1f98042801f30a413189a5000a099c037899d01b630a401f89a5133200140d78c2b04ce16ec0b1817909a2004c00787f1133a021c131843d0a922424369819301220a5c4ae895901661c0c16687a10b56012443a88790cb6019a024c17909a214dc339842d07ea09fc02480e080df268c23387fb00de07d2047c995010a00b42d7879d10f6188c06688a3052e257c0d3875308d60b5c2dd85a101b100164d08c29000a30aa039c2ef062d00f64ce89a5007a20ec1b5899903260af46858d1f1a8a101c666803f010e098c3b68d83017a0bbc173827702e21fa449487dd01c900f60138631134a2664451803f133a021c1318441007a223c3e081b901f6257c16087c30aea10b4366820b12961de432b821500e6191c0ea407380e60bcc0d7874308d60b7414d81fd0332155c2ad87f6807b18c466680c9004e26644ce803d11120fd46a289990f76009c31889a5133a021c13181930f021d743bc808f01520f44062865710f2196c07686850cde0b344cc88a3007e098c417830505d211ac02886790d9903262b08171036a351405e899d04ee1fa41b58d1f0c62101c666803f04c6021c3b68d830ac2160c65c82f30a8e22040f487dd01c9023e4ce836b1a3e101c666803f010e098c3b68d83035e003c0098cb902e2151c17380bd036a09dc44087e903d203246ca87f10a8a0b2c268808f066900f644488910f761b4c31889a5114600fc04382630cca15341a781d903da252c1858163050a00f421240e5835e08cc6ca81790a8a0564380809e817b333401f83a318022fb407289a5199a242405e8c01007e2674043826302a6228c3b6819313320bbc15e85611122222412e846d05ae1b4c4a589470ff6099c1a782dd02c60c3c190867d03ca1bda072ccb90a8e2e940dd8145027e2e940dd80b70d36238c4408d0b10e102f64d2899d022e210c0de803f04c6021c21e8193017a097413f83f3013e0f8c173877701fa1f240728103095106f62a38cb9199a342c4388881036b00fc1d18c0117da0f5c09f88e30d3602dc5d281ba82a700fc5f686310c2e30ac58f833307ae113434d8153119a342c01740e5910a109c07240a7814e06d20cfcd1f04ee0dac494819e83731e043e1415989a21aca047c03f011e1a0c1f48158811f056c03786748117023c04587fe83431fc40d041719972151c092860082d304244cc8bb50abe) (ReplayFast.packedGroup 6 0x4e4cc8013072e2652009c0c317da03d4137813f026a0e8c471822f132a00b40708cb907ee35140348d831a16004c3698c2b10ce0a7c07987dd018604d41d18cb910ce151c5f68c0101da2c7466686c1115204a43f48143002a0a24151801111ae05541bb4013800600b404280470026267c03780fb001226544478617085a21dc0ce8041133a03842a380c317da03d4137813f026a0e8c471822f19720fdc6a285570ab601a46c18d0b05ce067c01a826d0f3a1ea45148c2b13621a54433819b050a04dc0b187ff199a2054360804309a21efc2804035800600b40428047133e01bc07d8009132a223c30b842d10ee067402082dd0e8610744ce802d00062654070854701862fb407a826f027e04d41d188e3045e32e41fb8d4500d2360c6858b1d199a220401a84d10056010a01ac995002600b4070899d133e223c037861702de0b9c1618003010a011c07d8009085a21dc0ce804105ba067c01a827f005a267c0428003033a0cfc19d833d006e156c27e8260806f02bc3d14035886a1d6426281bf11721efa015c0710d81004e03480850006011c0168995006a16bc484801311fa224c1cc881b0daa02244cf888f10b1004e05e802d010a00d401b80590026000c48489950b5e267c43d80ef0d6a01cc0258085005a000c1738035006e267c0238995017a242407786b500e606440cf87f311de05d405187250d6606843df830300560cc2025c27f009502f6173899d005a00dc11f81af00b20f7c08282c5093e043a025c995090e06342f18598806f02f401a899500d2012c0d1899f006e0f7413f404b805a012c05e8995006a16bc0428003008e067c1c580d301b21b4c0ab8743011e1cec39b80c10dae165a069c25504fd00de4ca887b010a002400189090b5e011c3a184a1006e1cec06084f2817b265430b899e8027000c484802d010a26540738817104a034c05e80bf0c221a7400940bd810a26540738817005a2094069849b106e20d441387390d02000c48485af008e067c0a6839308c6051c0d1827d037e14bc35a8151011e022405e4147932a051a0cfc0dd051d00fe06e803e80430374010419d81ba00820ccc0dd033d033606e80cc80870374021400581ba001206cc0dd01b1029e06e80a680130374004418581ba06120c1c0dd046503ee06e80fa80970374025417781ba099a02dc0dd00b503a606e80e91349032e06e80ca81c30374070400d81ba003202bc0dd00ad02ae06e80aa81a7037406940d181ba03420b4c0dd058102be06e80af1349031e06e80c682cf037414b415981ba0dbc4d240fd81ba03f208bc0dd022d030606e80c082af03740ef415381ba15ea04dc0dd0135051606e84668283037442940bb81ba02ea05cc0dd017102a606e80a8814b037405240a381ba028a04ac0dd0129045606e83588217037434b408981ba0222064c0dd0191020606e808080fb037403e406f81ba01ba02fc0dd00bd014e06e805280930374024408f81ba023a023c0dd008d010606e8040817b03742bc408381ba15ca01cc0dd007101b606e81b2806b01b401a899c80db32e40618bed163a01c42a3806d1a1603d409f81350746238c041812911523334360406d81ba030c5f680f504de04fc09a83a311c608bc1fb8d0b00d2360c58e8071010603cc114806d1a8a1fa2034c0dd02820b9c016808502a626540348821103e267c43d811500060a3c023806502ea12fc05e80dd010a000c023802d132a1ae439a82ff044206fa05ec31f04da03740a0899d005a02140a28153132a267c43d80bd022a000c147804700ca05d416f81b702160f7a0a9c02d111e267a0a2c7fd1339050606e899d000600b44ca899f00de185c4478141117a22fc0b78062828303740168085000600844cf406385ce030c29482b7097e071c33d876900c60b4a089c003132a09b436e86d508e5043e0878113065504d60618bed163a2e941048c010d35046e0e1886681bb03744ce40df8476037a072cbed18020e8c072409d999a0272077c5af05a6051a014c11b0051005e12180170e8500a648486d3026a0784014801782c6005a06fc8db0c66037c00a409d997203ba007cccd17da0c5468f8149013a08bc0be82450386003a09ecbb5174a05241d2802e82731cf4096412f85460d0c11a80148253079c4ce4127869201141f782a8824b347c13b81f2824702441d240f7810e0f8c07b411d836e191428d41099b061fa411480b59b2a268c4d08d83080e02d201fc03f1336266408482f50d2d03ce685899d06d6081a00ecba50da60072072c69b01c900661f9801881cb237404888c280e32e940dd80b71332157c5da8523023a01c205ac625065e005204bc871016a025a018c031007e03ca00ac01501ca093a08bc1e30d9a269208ac55d068e2692085c03f0ed904260188744820700c40d889a481fb015412989a4813700fc04d89a4802b00540ce403f807e030a02ac055018503d60618bed163a0e340a240ed810a101c00140158482005411e40d981b2269205ac0150169002600489a481cb0054128404b80962692070c1291349037600a82f680af015c4d240ab81562692069c10b134903460e289a4818f1a3c4d240c1895a269205ec6e5134902ee0b389a48173113c4d240a98eea2692052c7a11349028e1d689a4812b1a2c4d2408985aa2692040c8431349)))) (q (q (ReplayFast.packedGroup 6 0x9ec00183e3010e03dc0758027072d010e001806d13321b4c23b803b00060f8c0438441005a268c3f1818b084e01743588093024209c41e9837904f20a34328401d8abe2fb4614801d01190016614800509c204ea01bc833000500b600183e3003d00ae5d28122804b000c1f184c30ac20c4a00ac003133a0f8c043837f055a05b400a40218006011c0ae401f800620cc0018999002609744d080ab0da62674043801f02160d341e1829904f602cc3c681390b4e1d0a00fc9990026007c4d08003133a021c023825d0da60fcc04f884f0042055c2a483b3057e09ec0c5802504ca04b4027878d08f1007e00186b1078e2672009c01313420adc4ce40138006003412e801f00de040c0b4899d029e0ab4009816d0029004e001804704ba007c4ce806f02d21fbc1588103029e004c001827b033e2664173825d07e6027c141818b048e1b4c096804f008a1e34196862f08f20ebc095401f8006027c1f9899904ba007c4ce8087056209ec141818b0da60994096804f008a1e34167891f08f1009600181ab04961eec02288f2803f011c4ce8023001a0adc001899904ba0ab410b809f07e60ae4173801502d6056c36980fd04221e5c20287ff024206ac00f8003010e085c12e81ab04fe043408084510722061c0c9816b02b6026c3698797080a11e42a4814f0152055a00fc53506e60de423b8581003e05cc1dd401f8006085c04f83f30b860cf417d805502421b4c00f828d04f2035438f85210a6a0184153401f8006006c2cf87a308ee022a006c003001a138a00ac003030e047c37340138006098c02c801f0885000e0618bed01ea009461580ad089a233401584110a8e00546a2899f010a000c016819d133a342c00988bd1b06333435780430d82242465c4013800600b40428d0b133a267c0ce80c317da03d40128c2b015a1134466802b0822151c4cc80151b2a3514023819f01da004c3fa81a70f6e32e466688bb026e1b040254013933e265400980bf000600b40428d0b004a266c0378047033e020c0618bed01ea30ac58e80ad089a233401584110a8e00546ca8d45114e052c0b28c01199a0e8c13f802f01e203cc3e783771972055401b404b9b06025a01bc723006d004e66680131972000c01680851a1626744cf819d01862fb407a8025185602b422688cd005610442a38999002a36540378d45008e067c07686af0d82025c6c188bb117e1edc425816f00c5004e0268003010a267c016819d0082011c03780fb176a26640128091185600540098b3501862fb40cf8b1d132a15840ba808d111a012c0d2404d800600b40428d0b133e06740618bed01ea009461580ad089a233401584110a8e266400a8d951a8a011c0cf899501c603cc66681cb006e04a446b810910f622ec3db80dd0646269201bcd0b039622d409480110142037a015c025185604d408d4025999a151c0618bed01ea09bc0128cb9027e17ec3008d0b026a0e8c471809d01e6300400a8d951a8a2c74032802d010a267c4cc82e500060084020804700de03ec0cf81410072032c4ca8623002a1de43c0802b0f6e1fcc3fa8189006e044c23985a302320b7201bc085005a067c00a8003008e266401587b70fe60b344cf81410ef22c741998bb5004a32e466680c301ea04fc09a83a311c622042a38bed04de17ec30089950c460b9c685899d1b2a35140098b3501da01a4061899f000600b44ce8085008e067c010814f009a00544cc802b0f6e1fcc04880251972333407a813f026a0e8c47188810a8e2fb413785fb0c0226546858d951a8a004c59a80ed163a0ce4123819702c201c403c803680d31d640e884d5099613940d280e50d82025c6c1817b00d60f6c1f088b280cb30a443386c1115204a43f4823b030a0044391807502a9012e27283fd12220bfa01bcd83014d00ae0168085133e26641728b1d06662ed40128cb9199a030c07a8003027e04d41d188e31102151c5f6826f0bf618040108041132a342c4ce80151b2a35140098b3501da23c40af88bb034a360c07286c1012d005600a8cb9004a30ac02580151972009461580c307462fb46008b1d06ee05544cd80f504de113409a88e3045e01946c184d10a8e0b9c0428d4501da104412c802b199a22d2015c037006a1fa43ee81830056060413f84d105ce021425d84c307721d6422e845f056a083c093881480571d3422c84570eb20cfc15a4025805a267c03780850006011c0cf89950196050401c8776802b030c5f68b1d199a00ac4cf8025185630a40328d831a8a030c5f680f504de11342fd8ccd0a8e180401680850006011c0cf81410072032c4ca806f0eee342c09a83a311c6027407987dd1102004c3f1827f01222cd407688a9006e1fa40a1801505120a8c008872300f20d2c266402581862fb407a844d1a8a09bc111804b004a333436085470c02233444080370b9a00d609880f2804b333409a80f5006a11344668881006e009436040359a160e8c6008bb51a8a1fa45d28034809704d40e18866806f151c09881291a1622a201ac02d133e01bc6a280850006011c0cf80ed132a00d4118801505120a8c1a28d8305ce151c032899b0106032c01c877701ae26743f182b7006e102c25f872b06960c6426c403792a2004c59a80c317da2c7410040359a8a254458e8523026a219c0618bed118605540e583b50021) (q (ReplayFast.packedGroup 5 0x5dc2a4800f09a20b9c4ce83e3042a086c10c871b084e0814123803b024e0fec012861280270b24008c0030f2e05e40c38269013211443f08564801f20344d140098006001c4ce83e3000a004c4278144800f000c006899d00aa021c1f18005006e26844cc880100de017c04080c700f61a244d181d7008e007c21e8015030e02e41628772800b267403689990abe00241d18b3500fe001465c8ccd0d822fb41eb813f18022e940dd80b70d36238c09b85470262001c0928195045e104401a803701b635140844007800626741f18039001e042c0248007019a004c4274007933200443698007134500464ce80031a8a01b44cc855f001204cc1d18b3500fe001465c8ccd0d822ed45f683d7027e30045d281bb016e1a6c47181370a8e04c43c18c290c462c7c0e781dd02521fa401b8d83032a08bc20880350fba2684113812e801f00142a3863900da0e8c5f683d7027e30045d281bb016e1a6c47189990abe002459a807f197204dc0ca822f08221b4c01b8ccd0d8204c401a800f00ee001c6a28108801f01bc31c818f00da266436980371342001c4d1899d008e054c016814f0029001e00183f305ce13443f1854505961e9c03380b101f20b6c0868033051a09e435883cd03590016007800504260144173893c800b2674001804900720f4401b89a1022a002400780db199a032405280010216005c5da819500da2fb41eb813f074630045d281bb016e1a6c471822f1332157c0998b3500fe10446c18d0b005e03cc1f98d450eee1f7458f85b1039604a43f48851000a212c0ab8007108e053c00887ad0052120c02d4017801e267401b89a1008e2424024803907a2266436980c701b60c5c0a980fb05ca18e42d3814f0082083400b400f801200e400785ab133203241f98ccd00920f4404a80510b4e00dc4d089a3008e24245da819500da2fb41eb813f074630045d281bb016e1a6c471822f0abe2cd403f84110da62674685802f01e6006c037820d02a603ec172814f0082005a00dc0031b0609dc3e88229003a02d40e581a8802f0b7400b400f933200dc4d089a300da157c00483a3166a01fc5f683d7027e30045d281bb016e1a6c47181a7199a2674685802f001e09dc6a281088013000c4cc86d30072012401b89a10c6211dc00d83d1007a0bbc484808100fa1f9405284c90012006c024803907a2267402b80da8013268c004899d0046014c468822a8047045c0ab816301a2023c02088eb0b11006e4ce800300da26643698477004e006c01182170116010c07f81070421010e3d1800307c6021c4cc86d304fe044422882ce804f000c1f189990da611dc17380430586) (ReplayFast.packedGroup 3 0x524117817d005e0662004c009006e26840028021000626740438007000a00dc4d089990da624242df81d7019e09944874009800626740438037134200141f1800713321b4c05581d70a360c24427814502b2042c10988df00a223ca003c003199a00dc4cc805502e22fb400386230c62351458f8b35018a04cc685855f0a9e04f4079812902122674002803713421f8c00480db0a8a059c0074009800626644ce80070da6021c1e28623017e0f8c002827b0316114414985710356080a003c003133a021c1f18005006e26844cc800d000e05dc2a480091346003c3f1827b0026000c00489a30fc600dc4d08005000e))) (q (ReplayFast.packedGroup 2 0xaac369875902fe15841b88305109a07ac28d811d08fa058c07480ba802700dc4d08005133a002406d81670a8a003c26882e70031002e00480371342266406380308013000c4d181330012267401b89a1000a268c0b38d0b080e36546668d83176a188c31886391a8a2c7c59a803f174a002c175802b043a) (q (ReplayFast.packedGroup 1 0x1f8c0058087018e036c0bb854502ce003c13d80130576086435880010006267404383e3000a266405f820308a209d2000c565002209b400082c7044a) (ReplayFast.packedGroup 0 0x4cf800304ba000c003899d000a00dc4d0899905ce0f8c006800909a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400001040000040200000000000000008000480a00000a4500080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400001040000040200000000000000008000480a00000a4500080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400001040000040200000000000000008000480a00000a4500080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 46, 50, 53, 55, 77, 79, 87, 90, 107, 173, 182, 206, 212, 234, 250] 0x4000400001040000040200000000000000008000480a00000a4500080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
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

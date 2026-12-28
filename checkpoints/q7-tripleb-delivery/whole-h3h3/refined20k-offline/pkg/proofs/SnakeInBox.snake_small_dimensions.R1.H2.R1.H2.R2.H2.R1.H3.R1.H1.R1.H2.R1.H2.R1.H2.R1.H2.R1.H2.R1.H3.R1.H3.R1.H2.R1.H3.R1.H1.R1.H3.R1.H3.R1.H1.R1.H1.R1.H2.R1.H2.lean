import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x121812)) (leaf 0x10f1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842f85d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3746d8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023f4768bd)) (.fork (leaf 0x114197) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb4561234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239454869)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x123896)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11718d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e440879)) (.fork (leaf 0x15629451883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10d1cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e434859) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x114195) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122894)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10e1bd)) (.fork (leaf 0xce19431823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1622bc568ab)) (leaf 0x1131a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021f43d85d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc8589310)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc70881)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb8569236)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c63857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742681d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2744680d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x14227448821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5702e)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea39471865)) (.fork (leaf 0xee19c2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbf57723a)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee15c1b817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438841) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xce595242)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842c821) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233464851)) (.fork (leaf 0xe21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x102a03) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc6d8623e)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca35462845)) (.fork (leaf 0xea1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb6565234)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15623445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c62cc51883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1a432863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb255d2b8)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c336)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda1341680d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xca58d240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1131c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce39471863)) (.fork (leaf 0xf21dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c27847)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd95ab248)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xde1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d2394718c5)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x118a2f)) (.fork (leaf 0x1c61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ba36c6a8d3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x108153) (leaf 0xcd593242)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45689d)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x12e25449883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6589b)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca29451825) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1b434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1101df)) (.fork (leaf 0xfa1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb5563234)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61ac2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629c51883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da344668cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x79072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1da39462865)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432863) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x112a23)) (.fork (leaf 0x13e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb155b2b4)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3184b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1422741081d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd159b244)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2ec578ab)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f42e83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120890)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae31c61847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e460881)) (.fork (leaf 0x13e2744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb956b236)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19426845)) (.fork (leaf 0x1822844f891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131ed)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc35863)) (.fork (leaf 0x1101a1) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e43a859) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d239c728e3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcf597242)) (leaf 0x17a2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c71867)) (.fork (leaf 0x10a17b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758730c)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11b806)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1be17c2781f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x110a1f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb355f2bc)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd2d9e33a)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da394668c5)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21e434867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcb58f240)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbc5712e0)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x114a27)) (.fork (leaf 0x13a2344580d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12581a)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x19a2744888d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b235c2c857)) (.fork (leaf 0x1422744c821) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbdd742e6)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xd619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c668cb)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x101153) (leaf 0x121892)) (leaf 0x1111b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842f859) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10d1df)) (.fork (leaf 0xf21d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4d62234)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd618c2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd45a1246)) (leaf 0x16a2944a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12681c))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f44087d)) (.fork (leaf 0x16629451883) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1181cb)) (.fork (leaf 0x1ce19c31847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e434839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0x103163) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x115195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb0d5a2b2)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235462895)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd0d9a244)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434831) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2ec568ab)) (leaf 0x1161a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120810)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8d6a236)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x20230440841)) (.fork (leaf 0x14227c4c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19a2744680d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21b43284d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde1ac33863)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x5d03a)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x20220430841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xced96242)) (leaf 0x1722d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e234466891)) (.fork (leaf 0xf21a433865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x17a2744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3a473867)) (.fork (leaf 0x104a07) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc758723e)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6d66234)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da394668ad)) (.fork (leaf 0x19623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1aa334628c3)) (.fork (leaf 0xea19431845) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x10ea1b)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd259d338)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcad8e240)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19231c62889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de39c5786f)) (.fork (leaf 0x19a2744688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd9dac248)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8bd)) (.fork (leaf 0xe619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2844f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xcdd94242)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c698cb)) (.fork (leaf 0x108a0f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1a432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x116a2b)) (.fork (leaf 0xfa1d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb5d64234)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1662ac51883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea39452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c632c61883)) (.fork (leaf 0xd219431845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea35462895)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd1d9c244)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc9d8c240)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c470881)) (.fork (leaf 0x17627c4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb9d6c236)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2781f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x11218d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c440871)) (.fork (leaf 0x14e29451883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x6d05a)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10f195) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e636c69893)) (.fork (leaf 0xde1b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x122814)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c578a7)) (leaf 0x3482d0560a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43d875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc78881)) (.fork (leaf 0x1722844c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb7d68236)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c63897)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3945686d)) (.fork (leaf 0x15626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10aa13) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca354628c3)) (.fork (leaf 0xca18c22825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f4768dd)) (.fork (leaf 0x110197) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11a804)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239464869)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x123816)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe61ac33863) (leaf 0x128820))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8c5)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f841) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcbd9031e)) (leaf 0x3642e85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e639471863)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbcd722e2)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3282d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabe1a682ae85db057c3da871f0e350bae54a87b505d328f451042e595121ce43c14215842a2a22171c98113060552170c43f0b06155216fc95312b22a8215ec90305790b6e49e893715410b5e09888df057b241c0ac42af8696054a156c73913061c6a155ca890f1a2cbc3c342a9887e2a4c219844f1522292415142a78b0a026412e42a390ca0a6e4e4899c852f1554147c3bf077a054a098ca8d11b604c446f4281915e24ba13fc397073a055a13ecf1d1e5906860d08d7484f706846b94279834235c213bc1a11add09d60d08d6c830b06146464273830a322a12fc185191109560c28c8684830614642418f831e31fa11fc18f18f908f60c78c7a8477063c63c4237831e31da0cbc19718c108d60cb8c5e843f065c62e421b832e316a10cc19718b1084e0058c50841f06d45fc420b836a2fda104c1b517e908060da8bf283fb039c5eb41a5834a2f1a0fdc1a51789069e0d38bb88387069c5db419b9752070c0cd8b9a83f3070c5cb41f594fe1cba0f4ca7f0c19079e53e831083232a040c8405b9502016a0f2c941151d078e1878869152107861a384f083bf1a4c40441db9512146c2918a9303b31cdc3c541d58a360cac1c441bd8dea1bdc55041a99522218c4e4899e834736241968d8a834335a40008d6a833b2f3c5e881998c8e2a320cbcc5502be315a0c7cc7318ea06360c6873b031e2a4a0c6c18d1511061e6318adb18c906166408165190503a66208c3f18262b52005c00b187630a2005c1d501d206d45fd819f17da06a45ee81a5179a065c0c38199033a06840c2800b1e563ca45ae400b80162daa0c2c18516f106860d08b82833b06745c8419983322e820c3c1871761065e0d18bbe81d306d40cf80e7034a069c6078c1117fe2fe45f48beb17c22f645e38bb9037a066c0cb8b9917362e545c480e9170d06f65d48ba5037907560da819f01ce30946138c13038e302c5fc8beb17ae2f3c5608bd0838f304c5fe8acf17fd070e0e18b8502b62e1a0e1c197171106f63648a86836b2fbc0b08bf0833f039c0d48bda81cf06d40de819f0336065c5d58bad174a2e645cd8b951712039c5c341bd834e2eea0dac1a5179106a60d481a703462ef20d4c1a51795069e5d98003176906965e0815d1785068e0c3819f175d061e0cc8187173d06660ce8199171d06760d0819d170106860d081a31e523c9c5ad41a380162da20d0c18516ed067e0c3819b1739061e0cc8187171906660ce819916fd06760ce819f1e4e3c945ac419f80162d9a0cec18516e9066e0c381971715061e0cc818716f906660cc819b1e4a3c8c5ab419b80162d920ccc18516e5065e0c38b7b032e06647908f1f16a506660058b60832f06145b74187830e065c7918f2116a9065e0058b62830f2dc40c2ca8116d9002e53e8b5e8013002458a800a82fb0024589800a82df0024588800a82db0024587800a82cf0024582800a800f0024579800a800b0014558800682cb0014557800682c30014556800680070014555800680030004554800282bf0004553800282bb0004552800282b70004551800282b32a0c53f8a9c82af2a0453e8a9a82ab29fc5418a9882a729f45408a9682a3002c53d8008829f002c53b8008829b002c53980088297002c53880088293002c5378008828f002c5368008828b2994005414394c2002a0a0ca5f001504fe52c800a827b295c005413b93fe002a09cc96b001504de4b4800a826b221c0034133910a001a098c883000d04be4408006825b21fc003412b90fa001a094c87b000d049e42b8002824b214c001412390a2000a090c84f0005047e425800a823b1d0c003411b8e82001a08cc73f000d045e39e8006822b1c6400141138e26000a088c7110005043e3388006821b19bc003410b8cda001a084c66b000d041e3348006820b199c00341018cca001a07fc663000d03f6313800281f7188400340f98c3e001a07bc61b000d03c62f8800281df17b400140ed8bd6000a075c5e9000503a62f3800281cf179400140e5800e178c00240e3800e178400240e1800e177c00240dd800e177400240db800e176c00240d9800e176400240d78006175c00040d38006175400040d18006174400040cf8006173c00040cd8006173400040c78b720022062c5b30011030e2958008818310a400440bb884a002205cc421001102de1a08004816b0cfc00240b1867a0012057c33b000902b619c800481570cdc00240a986660012053c33100090296197800481470c1400040a18606000204fc2fd0001026e17d8000812f0be4000409585ee0002048c2f10011023e0d48004811b069c0024081834a001203fc1a3000901f60d0800480f7067c0024079833a001203bc19b000901d60cc800480e7065c002407182c20002037c15b000101b6058800480d702b4002406981560012033c0a900090196053800480c7029400240618146001202ec0a10009015e04f800480ab0204000404f80fa0002026c079000101260398004808f01ac002404380ce001201fc065000900ae0308004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5b429a45d782be1c6a2eac929151d174e4cf8a908ba3268454845cf93462a422e6c17d14c5172e5128a948b93002453545c7943e2a522e2c9991521170e5138a948b83288c54a45bf94422a522abc557152916f63708a868b77057431845b98dca2a1a25cc6dd150d12ce36f8a86893300242dd421f896612e454f4209952227ac24c8448834f087c1048c49189603a45438c29185e30640d385b597fa2ffc2d9c697151d08261048c288b6334fc1648d3c8b5f1ffc59a880287cb20641f245ad869e0d440a945a995261624549818b032d169e40986450d69168630383308b372a3c4948b430861165e66187971989165621b815283b32a243c781d88b272a2415581170f26056228cc519174d08261048c3287b30f64778459187b23bba0cec19d17a5142e2858be28b1f00ec024836c88ff09b41358157061a11fc1b9458d8f0a2a222bfc24f15ba094a2bdc177011e09422bccddb073e37722bace2d121238ba2b6ca8f128a0f6c495888d02a915ae547892b0242113a2b2c36b01560db22b0c353125515663d2823102b200140ab454f9a9e0eac6a645459a4233f4682453b92222a8229cc94112760d1c1b5453390721ff2298c6930ff914be19584a48a5b0dcc55a836e8a5728d45178aa08a5328f454644ab951e0b6c218447b95220c34256847a893f14840d984f2875720fc54342138aaa2a52105c17b082507f60bd82c503d9071e30c838e836b2a442198476833f127c54941978a4a12aa0c7c15b0be5061e45d88b702a906166ed83ab1bb9039e547892d168a24a2005c1870a5206140c781a518e2065c10581fd0016039c0cf81b518a2314c0e3821317fe31045e8869e84272f5c5f5821317fe31045f086bd150d084e5fc8be717ee30346108c29186d07f60fe8c07042603a460e420b842603a41058c211872002c62945298382326a0c3ccad195614a40c38c9c8a530694636823f04e608d60e08c98834b08d42948209187206941058c228a53313c1048c33185108260d28c1f183a071c0d3c19b180506960cd81fd1811066e10485290a5606940d38519033514ae0ce8bd48a53142c5f245198a322a1c5d28619174514665448ba500b22e8a003cd5b000e357228acd97000a3662289cda506a6369a288ce5f082a39821ecc3d91dda131477543d987b22a52287cf0d02fa3c3a107cf1500123c5a105c1fd181a083c285819f17d107f6105850f033a07f2287c50b17cd070664781c119211436546893e8a172f7c04e8be08a1330fc62087090e060562283c5f90d610cee54788f9067514160b081568a070c941a783068a032a5445c848e89ff1cdc3c444c39d4a130c75344fd918218e431844fb831a027412e44b79d4a12dc75344f9951a13d45a388e089ef2a444cf8b3f134113d646c8a8c89c708cc54f41179512103408b878689a7162426984d7884e1356049815689a7060c21444d19c5a38bc48b8a8c899f08c40f544c9952a287c5a38a24898f015c030824c83c3146c0f044c58ad612f624c8a908977156c54a44b5950e1a4c41c86dc81530f9c05483ec89570cac24d44a9837607ba251c8bd151d126651d856d1529125e54386df0202124e374815888ff09a4135826f02ae0eb423f8a9e891f28dc4b98a26891b06dc274448b836612260b9821d03e51216135817304a511fe1d7837288f312b4257815688e302f405f815288df1134225815288db10541c9446b951a219c49d88b9146e113a233ca8d11be2cfc4704101950e1b7c08086dc88cb09fc1b6444f91b62a32224c99b152110c64978a8e885309ac132442784ba098c03b842584da055a211c7050e0e2a82210c9cb138e27144e481590dfe1c04550441d9d4a2734753441b922624640ac441984fe0e4220bc933151d104e1268abf04a1103e1a984ec881b1e0c544440989de2bfc27443fb82ca12bc0ba822903550fce2c2855e868318e4358421195120d04290831307120844053807502ad0be646782f887cb1d343dc87fe867f0cfc40c43e1911605521edca8f119a0f6a1efcef30b163bd21edc88b12550f4640c83d087b33bac7768a3f15190f5e549851b09d90f463a486771072200210bcadf042d0dc64ae8370879b332466e43c39a2209c468943bb8dd61bb419a43b98d7e1b2c35b43b58e92201a1d8c43f0a36139a1cac8e315190e164fd84ea870703f4089815486ff10cc17e437b89922a7a1bbc74d0e421c6a1b8c84114d5076e29081da86cb03fc08486e086c33b540b68ed686bf1cdc0ac435b9d4a3a9c4eb89d902b10d666ff8e1486af39ac0b38e6c867b3bdc19e4355887e15521a5c68510050d06290838c867f169433b874905f505be0b78f00867b05bc77f433b918a24ba19cc9c7138a2a8219bc6790d650bb63a3873905d90cd65268a4b15410cce4df8a92865f0cbc3704331903219dc359432f96361b8a194ca9313762d444df43238a360e3a18ec72902b10c6e3d7871a86332a3c342892e862b1d2441987910f150c4e544852104290c463c8879515410c3e75284b11d4d05be77d816f1df90c163dd87b902a90c0e40c86770d610c063c18b310f090bfe3588b250d5d0bf617e8a9485e3206417842d785ae2a3217ec5690ab90bee41c880085f323340aa42f787222be41c642f582de165a179c55915290bc64a286850d610bbe1a4834502a5) (ReplayFast.packedGroup 6 0x190437388190d691c0e54885cf0ba2218c39581588e0325d44bb81548be721742f946ff85962a7a37ec5850b16171a37dc9c913960562310c6550c411be621c842d087e2a4451c85be84cf0eac16c880284cb00ec0f8421784ca2b2413342159512085c10a46f789d22bac2784595886a1652379c2d505ce2a7a372c835101a2002371c3ab05b21ff2370c8351016200a168c2bb05a2200a36fc17903d62b940f646dd843a08840ab46db9142228c22446d985b20aec0d782b08853026404384288daf0b140b581ec8d171a2c2dd46d592f625f40aa46d392822a32093c123024e179a368ce3b1c42380c70646cd951a24ec22741e1885a0782365c34709d91b2654985890312126a363ce871d3109de73d8e5704ed1b167188e448d1f3824711465d9c123872327cde11bed19360038dca8c9736dc6e545139b6e374213ac2750a25192668b8d2c8c8f345c69946118c22340231ecced1a0118de6768d068483090466e41c1838232ea31acca11975153e0e08cb48477328465a41fb8346193c71941a38346193470f41a38346192c70541a3834619246fc41a38346191c6f141a3800e153c6e64007834607ec11d80071afd068e0d18db883f718c40fd863d1a8918c631786371a5d18be31686351a3118b630886311a051846308862f19dd1846120862d19bd090611b8241199508de0e08237196d070610c81c1194516ae20a89608ab31e7411485588a4f1d5441c868f0ff90c6e3a9897702be1ce4391831a86ef057c4be87b906ed146642286108a1f27f4398441f94aa1f0a1ecca5b12390c5e20f83168197107c065405f8a4e017a0c9c5ab0325066e0cd865c8387066c61781c30a32311a10cc19b0432143c618436186c20f62328c65107b119661b086588d7f194432c46bd9d463aca357cea11d651ab67518eb08d573a8475846a99d023a4a353ce811d211a86727827a8d3f38ac71f469d9c5238fa344ce2b1c791a1e7148e3c8ceb37fc70b46739c023852338cdd71bd919be6ec8dec8cdb37646f7466b84be370a28ac5151b89068669c81a08cd334ec0d046679a1e348a332cd0d1a45198e6878d248cc3339467c400b8016335a32fc00b19a919766178218833719740cd8c048cbb300460d420f9e0a083a139cf03041d08fe7828f08846b3c0c78441a5834a32fa0fcc1a51979002e0d2800b1981069e0fc8ca4834b197411a8273047e069c0d28c6e8cbb07e4654465b83f2329a107cf07041d05be77c816e87b33ba41ec46599dce0f622c8cee50b21194e771859086c33afc1b046519d7a0d82285cebb0a15144675c850a888b3adc222427b9cba09ea13cce5b04f10d5e72c83570a2239921abc3571ce1193e70d864d9c0e192e6fa86499bbe191e6e4854f834636d212fcd8504bd14566c3825e84ab360c12a423d9b0208f2289cd7d0475068e00385130a2a35ec0d18d8c8a2b14546cd45138a2636a20d0cd4b0341086e6a4821a8403351c10042759a8607ea003c63d04ea001c6a0854f1aa1001e0038d5e8c7b34ac31bcd150c6b33fc318cceb0c5f336c316ccc7048332cc11bc1c1193d086662281c2838314640e08241046e319c6218218838307046494519985a143e6008c16833b2e540ce427d97260672107c27d041e143c789420f841e3c6a13ec27d0a32143c7884519841e3c621b0c3611da63b04764436186c23b72285c50b1da23b04763450b86c23b6a222c4451d9e3b04762444586c23b6213dc27b0a2239a213dc3571ce909e613c85111ccd09e61ab8e7284ef09dc2888e6284ef0d5c737425f84be09dc0d18d9484ef14546d1425f8a2636c212ac25504be068c6c9425f8a2a368212ac5131b5d08f611e82550346364212ac5151b3d08f62898dac847708ec11e81a31b1d08f628a8d9c8477144c6d541a1834208ec2a78d588477001c6b3421b84f6086c2a78d568437001c6b2420184f208042a78d548403001c6b141fb84ee07ec2a78d5283f7001c6b041f983f2097c0d38c6b047907e60e08c968387070c12a823b043631a20e1c1c119290676100850b033a07ec0e181f90a3110e62228a93087225e4548462b9d96148c76646299caa394c0f28a8c8c47000c3d281bd0c2a188a14bca950b020a5a313ca950b0a0a5a312c2b502f2094229dce2d1c5e134429d462182ba18d431844ff95121e3c27f408382ba021c041461f907214c2297ca930b0214ba281c0010a0513f60ae84fc899f00ec267448f82ba0264041442982ba020a211c48f152910860c0842886e327144e3842308410d0633e8340801300241b8461d952a28e44bd8a20855b057c15642e185c22a5230dcc41187e1bba309c6b3163e1ae2306ca8f12562cac49941f183de2b640f8436586ca2a1a176c98305d90c5618a8a888167058405946058f0e2a222fbc78d151115762ae8a948aab155454a449b89362a4a2fac78b151117ce00088588be305b450245ef933a2a422f6c9bb152517ae4e18a928bd326f454945e793722a4a2dbc9c1152505f60be85b68bcb238454645e391ba2a320c8c18d03210c1e00083068bc3237c54645df92562a3a23bc92d151d10ae23b8a9082c7057c0b1416782ce10aa2eec1650e8900b60ad802c8bb724c45474343800a0d0a23ac475152111f623e8a908bb3127454944a5894a2a4a250c4a1152506ae0b281aa8a6b))) (q (ReplayFast.packedGroup 6 0x108a421ca8f1172210a497c15308e200b2496ca8f1172130e49f85de859b0b3415b82fa86f73a9475384c306f5240615d81ee91af2404218422b845608bc54f44b18962132c549815713ae235a495c405153d163e2b2858f02ad24a643b8e8c924b06dc46c4921902a279c2e6491f951e0f6c2ef888d060903ce07a80f3049524763208158922f148436549018bbe105448044bf897e2734549490b8d361a640aa490983321b32482c51b0d950fae1f68af707d524061a9831291bf237c54848ff865a0cac2f5ca930bd62cbc2f443139512012c290838d00920c4a47eca91146e25cc46f48f79026191435848ef8176000c0ab447f86da00e423f48e7871a0e44291832d0bcd238e236843091c31ecc51e8a2891bf17bc59685ce91bb246437d88db80060ff40ab48d9807a07b2232c34708c9235e001815891a302b4058852c919728e451448c391862a3a464c16b118f0b1412548c38d0a25142ef48b58ea213b2458c2cd049522b63a482fa91572a3c236859b11531a4c54342f18c0e0bc241bc973149e28a22d9c5b3150d1f2654488370f91229e6618cc5045208c40ab44938dce124a451c1ed00f607ba450c24b00fa093a448c0b702ad1cce41c873291130d1c27548878cf61ad2442c5a50b7d220e0bc81b9806a06e40f6488181d230a243fce4b0d5609e435f887702de3a344128e9d067a3ab4288865285f71a4c17d482d82ca05622f9c6d50be51f6e54687db0bc5208634285ae8eeb19dc403462b84fa2082314c62b0c5220b46f58dfd1bca1dd20d3c27d19622a2464e8223034e32e4666474d8c561d32328c62b0ca11a8631486a084ef20b43148276888b18ac22243578c520d5a32dc27d0cb509d63c18274800f09f43c1819d000e374211ec783047918be13e819d0c5e34ca12ac78304a919ae3c1866a83f309f40fc487d84fa069a0e0c19d04fa07020d2c27d034919360ce827d0f061932308c27d033a1842316c27d033a18b20d1c19d0f0609f40d1454f833a09f42a7463184fa0674318487b833a09f43178d2c848309f40ce8240846f09f40ce8236843309f40ce821881d309f40ce80e88cc3002c33046bf8c561afa1b0c62b06c1196631586588a1718ac28545118c561442354c82d0d511a9e41686a684f318a413c427b8c52394413d4879905a39f243bc82d1cfd19f633e868102a921d60c4816290e307b402381f290df073c0e8815290b707b401e804105fd17f62fc85fd10b521b62768aed09e121ae1e18d1e892f2a1c06e8615092d21a649085c290c310544ad832b07cd217615d885b837607b242cc8bf1182055236fc03d058a1b7a3efc93f0fbd0ffe688828d1a250fde1fb83ff153d156e54a85850ab51bbe62086ef187d215e54488390bed21564b986fb0ba1197e36a865f02a9214e7568eaf083a3a5c74d485190ca0562427cea501763a9a426c1bb09d22c2c275484b86da21261cc839b153d211e13f83210725078e0f18199089d022e045844e908b2234421c93b0bbd21060d984ec84a702241368252907f05e401e81f6907b15e46f4483b8af23792419c62b1d3e070c35e86590a2220c60b78653067a2092260c9cd09822a4a417c4150711197e5488a3710be1122005c27d0cbe002c1118cae801707e4005482d9cee10e473c427d98c605ec632419d84fa01040ce48259e16083a410c1a703491d0e3a18a8c903b06ec348c51b09e517fe34886170bfd205e2cb8c9c90172a4c19587f78a36126a3f9c0310fdb05e40f6402f808a00bc0164197832e2a4a05dc9e113be056205cc0bb01720fb23f5c41512b60fc20c7c6910c2e063a097c12f0b6d1a36346869102a91fa6018802c8fcf16f407b84b88fc71ba43018745163a1aca376c6eb0dda2a823efc645089d1f6e58f83948faf2544546430186022a22097c12f0bcd1f4e04681568eeb37ec7098e250ee90e961d281568f971e3c0ac47c98f2218120e1cead1d5e0c3c74a8e9a8337165c658823a81d3066c07481c28f8f37943e1cdbb1b9d088e661822319891f0671684031c5d1efe54487370b6e04742fa47ad9d123a6a3d5c089050a15fa3d4ccc30f4a33123cbc17904951e362b4855e883738b420d8e2e81ff041c07f85e08f1705e423e410b872a042c227478999861e7466247758d3e1b443508e4b0d4e09e43ba45d78bae05523c3ce251c711e1671c8e4a8f0735dc39e8d788ef7146c27847758d5639fc3a687739d1a1d6674e8eac8e9b1afc288816f0ca608d419e82728e8f33c4682411b8892046c2e747458c061ba435b4743857a056443085e48e8306ec2044657950e1b9c32b85bc8e7f2a344338a49089d1cc632288270d6115ce40c8730897b15cc25e470395221bec38143b590220ed239ec1e315191cee01e836a8e6b098456f82628e672044398c749101104f609e8aa084272a542c282128e5f1d5c0dd87fc898b28dc54a84c509751c9e3fe8b3310051c960bc8725037e07b2392c17906161c540f647238bf6063a38fc2c9056a200a38dc26b0302085a38cc7550ea6055238bc6f715121d5c2744715836e054a389c2d905611c463a7874d02a91c3e54482ab0f2a1e4419a45ff8bfe063a386c26d01260982385ca8d0c762924384410d8d26204c373863f128a1ad2082c105021a16f2384ca8d10ce1b32383c6410dce1ad2382c693127e) (q (ReplayFast.packedGroup 6 0x11f24efc5751c31130625e8a39049512fe25f84c102ad277636985df11722a324ccc6171331276e0dd84e893af0f0c68d48ef898223ba469c56702f917b646a88d30891179e54985e7169a17b2243ce95090e3a5a1d2cea51d4e27644cd41859bb637740c283a4906f28dc41b49d5951e247c3dc890a93a3203440d8aa093871b4c49d873a9207240c54649c1800a05624dfc7b30e6523be25f88ee937b1a6c25847f795261fdc28d8079094926ee353823a937309ac12849b784a2093416481990d612476135809d04c1240e48e82d691332a344818898936306ec20447f78fee2a4a4d7c26f04d22a7a4d2c01700220a3a3dac7b50f6e0552495c40712550b7e136808905bd268e10b826b09ad268644b8b170e0d21de69f82c91a79069643b81a5133e32e20d2c1a519a1267e6618cc519622bc4657499d9be637c42518a8c93373a9405a8ea693331a0439145c58b8a2d342244997863e0fc4058839090eb110c43a477b887e1dea4caca910bde2cf42e8437f86fe2a5202bc06512e2015c05941979526065c292832b160e17624c9ce111d5a389474e8e390a2a24a24c8cc9d0c6a33346678223195e08ea4c5ce95136e3a5a261ca8f030e130a4c4c173045207ca4c3ce351c6e15d470c865c930b09444ab808104fd1826304802c80b30164543496d951a239e45c8a8e91c30dc4309489990ca1f6a44bc6410dce1ada428ca91146e1bec42288fd0e5221422eaca8f118a256c2ea487f882a251a43cca950ad2155a331c66319fa3422354c5a508de1552084c6b302121ac209ec14502791a9e5438c290b6a03a2350c6a10d5109ee13d86a8847b09ec3534201840208f20fcc1f919a121de0d28cd28d5321dc354485590ee3a3a12fc3571c62392212ac2550f06097c6e247a384aa37023cfc2551b7d0d5e1ab887884f3393413c4697951a106c3d1879f0a7519ee33d8a868d2b1a5c54343138d2a2a1a17bc2f711cd084618982108be7034c2f9484590aa2a4232fc65f15211efe3df8a92907f10543338a868eeb22e4470474b90721dd22ffc74b0bfd125e06d849690470b1441f44b1908a2a3a24eca95146e25cc51042a385462a4205ac4cd0961029e54980a7016a1272319c7b10caa18cc34541e78e7a079a31ac65b0c69199e547893f0cf210c2315c33906e2208c35a4619949e170a2f8ca3d0b811106220844302a516c63d985be8a9b28dc54a4547887e2a4a28ace4b04f10ae6028802c85670ae41598a9e825f04bc0ac443d948e17321ffc0fb01ee17da16fc2b7049d0a0621d843d02a5086615a824e823f2a3c49f828080cf1a84353405d80ce2a3c20f85471c821544770853d0a9a017464e8ad902f218642ef8431130a261c5448caf131616940df8ce919b218ac6718cf5193a00d40f78a9106a606fc276851b1526148c2bc8eb507fe336467486610cce16c469381a1082a371c741897100ae01945ff87c110a6107c6f98a8d1c0626446d9860f1132227444b896d03320224233844f0d621adc60981371486290408f82190476333c6708cf11a16151469a821b04aa1454338835905be25742f886ec85bf30ac4c48d1b1a62080411e8dc11ba637a46fe8e110d121a84353887f12b217c416f499199b225c402b806512da380c20f8df31b8e15e41ff8ce90cc2199c2d881a10cd619c41ac84151d062a443e08853033202242338c13043208ec6678ce119e2342c2a28d35043609546df8dd31bd237f470886890d421a9c476887e8be30ce43d385f09317019c0b5828e9313214c6748637048225b40448c12930f2a3c20f86190bbe0d4c2a685211081261643e8bff0c6a03a4614462b993a18ac43e8cd119a6088c6578cb890ff0fa443f832b12ff1074549497b846e09041e68223195d1866547850c80bb169402e405980b21864544497992b610c24b5c93f0861015e02b8061049d1a8e71a806b90f2391c1ab405d80ba019c0108019151e151c29e8a8715b21094286824f0332022402b896f06061a8c4b5405d804200642a3874915120174212873500c6015c4b6405d8e922a242a3806b00ba1cd24b8c06900da093a032c06500d6093a4b7c6b5162e1ada3e5c7930f9521fe7168ef31c320fa4712832b1c723a5443f496d8042006421280930165214e3778a86904b2a447418e891d3e1af435f816f104a0cf432988530a211e16547841f0bbe24fc546476194861732362c78504f1131e362827680cf2a3c0338684883f22f454640678a7a151c547855100ce22f454640678ec22a3c28680890332019c12882c90d620ad426386b501f2107a3b0c53d04da0932307c89f1b65107e4b585df113e1d842ef80ed06a601040f4860f0a32107c449896d01a6223a4b6c5df06a6223c06b8021003e006426b87bd0756200a4b5c8010756098a4b4ca8f11860f8644683e092cf13b44208757151115767428e888aaf2a542ab8b010ab925963fe8b27100916ce2d98bff11012586058815692af092c033825092a3341468d477390ee1dca4a5c037129308840fb47df947a1f7a497c7df15191096135842480a72a2402988390b190d360e8800d069a00cc497469982aa0c1434c87fc92732a3c3498938928f0d1c0ea4943951e24ec45c884507b605524a0ca9312e61bec2db4939951e23144ad859a92670e3c57b838c865f0cbc5434931949e) (ReplayFast.packedGroup 6 0x2c1e15a81af03e52c164098a2296070c7c1cb839095fb330c66288a702c22ac2441c2b511052bae4948ee115d52bee01a81ec89ab0fc41f6831f09a92be6698820091230fc4031889095ef026424780a9010a055a57ac03b073a0dba579ce250d3e1b440338af18a2a1aac4948aeb9d3a2ba675688318a2220c2573c26d084a09fc18f839080b7016402d4307864a0c1a572c5770ac612ea570c7c7155918c631882748f7f0d7c2db412f8f7e04ba3acc6ab12521d363ac874c931f263c1ca4add899613340ab4adb90ce28dc08540bb9d4a02ec75346ff85821bfa56bc13507292b567078e211c06261a43bc87702a52b4e3498a8695a30a3c3c64acf8596101c469464f907214cc59b88008c9b19342bc864e95372a6c5484acd8c96193a096c12d02520e52538ca71152116c654a8a3d0b612b2e2b78848833b06740d18e190aea131a564c71b09ad2b1e52585c282c705c40b146018c021ba4309459383b22a240ac86150b252b1652c8a2495871484544495f995e257c54440f981f21ad23e3cdc71b6615e43e34ac1927e1ac2403c2c9056a201a4afc54f12bd2afe15e864108cd1cfe322873e957b1f040ab8abb9c5a0ff47174837916620da4afc3cd102e086a41dcdc71b7a373c41d45c992be172246dce2d1c5e1f0446d841a9573188437d4ab7952221944e449039132240a55ac58b0b0a108a559c61502b12ac63ce87a502b121d60b58874851334441448d12955f124c24b8615164616e207bc0f701f61812538c1790b6926764b786b712f7182c0f6438190be24ba016c035005a0e041b74877851e140a06fc0df0e75194e329833c8f07147c4244673915e256c33345b5897a28dc21543df85920ad43ff427d99b229c213bc99d07be19ca10dccd90b6a25ea0fdc99d19b216d410d419d933a16d466c887704ee1e0c0ce827d03f639120d0c99d07be0682412c3df104920ce1ef88328c5326741ef86288e9b0f7c3a6464f933a193a003ccd90b6a21dc003462f8b6a33643174675933a19d21acc99d06b107062da81c08c9b16d466c864c8c2316d466c86108c5b16d466c862c8347267466c85b510ee068a2a7c5b50a9d18c62da8cd90c6121ee2da8cd910f509062da8cd9048103a62da80e8879b33641e6466199b21982005ccd90016339467d416f87be05ba19ec3df06792ab64ce8dfa955733646714aa999b23382553c99d1bf92a9625e85690b7d29de5518a7706e52a8e4a6860b0d611cfe4a6873e890305e42b48480953b19144098a9d01f21ac254ec8130b4e2a743094a778fae29da51fca930e6e272c51f4a9d80821f5c1b54a9b82f215a42154a9982fe058a418c3df0cb220c254bc17303e6020412840bb897e058405d4a8b951a2a44433811502aa061c07e8708822b044c08a8448950b28dc5464a838c7a191e3238200950306342064a7f80b2103253cca95147216c2529c41512b60fa224cc4110931264e4338a528be32a5445c85f090d7342c2a248098e3220e4404428d8d6a2c6435c4289851a0a240ab47cf99fa3424435439f9bb60e7c6ee40e581ca2a3a0fac80103e91f160c682168f7b10942bf450f8a42210227ace35132507d641c8a8681cb29a409980e501fa13d2072c13314d229e454a80e50b0a07d214dc9291d3907d654a8433151a15a417984a30fb50396534813309ea07d453c80e5152507d60998a7914d22a4c089829b152a15a421987db083e161417940e581ca0a6c53a817b0f9e07d43de850f0f89272654889c90b9d1c560df871494f329e453481330fb529f6324827494f7055c01c846494f322e45464a7780821ac253aca911392237a14dc29b152129ce192838894e316d4429897a94df33a41e18cf112a129b62b4825084a705e41294a6b886615a43c54a69825a04d42f54253858a094a533c1ed14cb05ec2f74a638a420d1c1c44a6190b22a3211bc5b5150e30a43778236910322042dac5b5150d275e6798d0513ad04ce09481330bd5297e547893b030e183252ec79f1ba51e2e548878a94b702641f34a598f5e1ec40aa45e3886621e2142c27f050a21220a1c143100113d654684f5168a178a52bc5a5148d295621985a50e81294e546893b072917fe44685fe948f06ec2754a45863e10441c9471383921c4a51fc333168216da51dc17b02f2112251ac04300560dba517c6b70d6a25bc02082c903d920b61fe8913105928ae01b803f03d51c8e3418722944b204c2d74a238f6616ba510c2011a3634c2038c07104b9264e0358e888fbf05ec0f643578fbe2a3210dc87706ae09f43c1819d03f63922100c8770401068643b86631a16068468f866b1a6a19c410d83590f3e1a1c6e980671bd21aac6fe89930e9909d643b8274943f21dc10d466990ee19a250cc8770341193643b864c941f28ac37649358cf2251449a4a0d8e56124a416c82d02ad01ce03a807303e5126e549832b0a5e01e424d4a09806e08c44804a0582c6280e14782f2940322f454649ff882a1fac031896093fb1d4c30f49fb887e13b24fbc42d09d90156027805507cd018e1f8806307cd27d615a871293e7253430386b08ee7148427546739b7637544f8866d1bfa19cc70886871c4a019c71c86ab0a2a1dcc3a649f19baa20f2174ca9511720ba22e3ca95118a171a4f7c03d10b927b633b8813101127865488177095e)))) (q (q (ReplayFast.packedGroup 6 0x20f4005866304aa19b433a83c319d2146c549841d15123a5475a8e411b6615e46dd8dcf16722de41328a8f127e0c644ad8a8684cb3864712869f0da2145435086ab150e30a45b186ef0c7a29f44e78ad500d6215474e8ead0a220d840b7820f067a11147548e9b1d16380c132427d946e11ac4c9819907f22d02132c65d033a2d9c263425b951e146c549827d1276096c29b85df0962222c2908a8906361c2c0aa425b850a2a3c13e893b0a362a4c20e8e951dc233f42d28d271d6a39042cc84d909be031c1628b7f086210546e38521195e2a1c4ad8e190b0a380c1328e8304a605e4240856914da1fcc4388a0504b602da29bca8f0d262a1a132c3c3193a21f40d28ce919ea342468f800b0cca2d3412a82c5197215e401e867111460d64132868700ce1aac35f816f041e194c2888ead1d3a24a428a8e391c4a2aac6f48dd30f462be45378aa9047603a46144285951e09f428d8a93083a3a547708cfd0b4a349c75a8e410a46327443e81a50016304c34288c31102371c258888b0c6a14845448caf158a08ec6748aa9078633d43e78a6f0cca2d3457c82550f46374c336883d0cea0a1470c8e031556389434f8a8718522d8c377863d14fa36f46e78b81193a38343688e210a2a1a8435586bf02de083c32985111d5a3a7442a806b1c6a261c7168e2f157619344898afc850b2a3c49d868508622a4c47c88ed0e72119c31c896884fb09f41428a490b4a1374547852115122b4c54789c31586191454387b10ad61c643274285818e166426e852d01862a3c4e184df050a0f2e296803d03e2012416288a3151e0de413f8ad300ba0224218824f0a6e27fc543427d8a362a4c20e8e950b4a3ad454784d909ba327449f86851102177c2188b350a422bd45448caf047609f45248ac30c8a0c6c47b87b101da15ac0aa427d8af2371c6d98c9d10fa069400588810c6a2aa467b86630f9e19ac33885a51a4e2d343cf8dd31bd219d454786851dc233f47208ce914de2be46dd8dcf16722de41e583c31dc215d44ad8689185609f431e8a7d139e383c7138e390a2a1a8435586bf02de083c32985111d5a3a7442a806b1c6a380c34743cb9c3216145798e251c063a0c34f86d11c1a12042b485151c420bcc350805d0d561afc0b7820f0ca602dc1e585111c5a3ab471a8e9d00d6215205bc0b7084a2c7c0ab40b7816e0c7c1f442c38586228c59681ee97030e7c59c4ac3951e1a145128ac296ff2a3c3498a8695e72de45794b5999d233c431b8b5896630b1412288d88767389c71c422d998608b4662428580da2cc44d7406d935e0ecc0364283850a0a0c4244b3b9676330a5becea511de3a9a5bdccc31562331259fce0d167d20c642a88251d3a0c3c75686bd10611cae39585dc954f2a1c3394669928a2a3a1a6c011001e0d3212ac66904a9286650c82548cd719a4335423f943219aa0b7c16f047d08d60b782348ceb2a9c33a4b79954e384a555caa71c2107e60fc8aaa834b06945554a1f9a6e287a554cccf155128165028a9493ff256c4ff46a98d522a52572cae515292b6e56d8a8c93331d544cc49bf8d2626fa2f9c0d10be5223e1a9888e88a310e4228443d905210f2339c673151d1cfe39f8a8c8e4722343914a6b94d62a4256acad515192dde30a84b293eb0b143cb494f86e21bec320828c90f7253c3b041b1835e27d20d6c1b1035a054a13ac87b04e92cfe71c8e21167d2dd66e98de896e7207c407833895bb2b747524af180ce38e4578443d929e10f253bca7706dd2dc668d864696df33f44eb406d80da1092557c42515b1037654380dd155d086615e84671206066432084bd043218be0ac800508490806317820096db161456447978ad21e5a5b5c6871c4a019c71c85150eb33a545498a911d0610743ac474d8d561d324c7c3cd0c6d059e1fa8166931b185c20648fb931a263a47cc8fb11f2179a479c8f111e6179a2dec09d0b79069e0d38aa8932326445544aad9bce2ab25b4c6770c9d25864b083f096cf1e243d4841a962709fc1ba47c78f8e2c4a5b2c6150b71192611581568b232a9c2c845058c9209d2265cea51d4e0d6c26684cb0a092d8e6098c9d150e30a4377821a96c300d41b74b5f80d62154574ce9d10661af47448e85083a2ba25aec8551d391926590864884fb304c64e827c939f36cc6e3857915991ac64e786ec81d703ac35840f981f21ac22bbc57705e502d64ec80b496b7373c59c4b598786346a5abc53f04952d567168e2f16a70fe42008a9e969f00f40f64b4d9a6a287a132cb2d04ca2af225fcea5097e3a9a536c17914d92586031804912c12d2e6668aa8968f1c3425f4b41935e093a59fc5151c6a24a40358824967715646624a5b877e296a59ccde51559240654a8a3d0f6e16fa1d6c03d120106f60de86fa80db0eb44d7406180c201b41f5441980c6106259aca8f082a0df421886d306e52cc62028372965b38b47178abd08020fe411548e5821e239256ecadd1d4d2cae11c84ba95b3093456c824e964f0f346794b258e6a02a42124b2390722a1a590c3cd0c792c7e03c8260905b38b471787c11059164633a8628867b164419e4b1d9b7a373a416c91910592c66320891908cd2a065408260962f373c7108b159bca2c4e5568e0c962321c40ab483b90762ab2587c335145103fe54386e701fe16e2584c6150b19) (q (ReplayFast.packedGroup 6 0x38dc13c42bd818600b405c8aff0a3e145c28d8a891276219c2918a8712b61a4c41c82bd08ce0e540cc84bd15b2096a15eca9311e623d439b87e70579096e162803d04b601b41ba848d880a26ba142c93b0509120619c8aa113c6174a1efc7190bad0e0e31186fa84e71bec46e800309a902e601680b9118509961e186470c7a2d8a11ac1bf036e189a097cb73129d03d60db8874817300b439f802d0a36390475a88670a46030c05c8439086604bc2198439193a21f46578cb91826220411d8aa919d22d8c5ac8a870dde2a2441c8c290a361a1449d8523146e3b8407a84bd08722a2454388391526222c446868510ce066432086390e32055417286150df622742e9817b070608d207ac745078603d4543893b12b628fc32b874281eb38647018cfd01e904be09686cc8173219c05c812f0d9904b65448a8710722a4c445888d1276190431c871902aa1ce417286150df60ccc4ca871d025a056207ace83193a21f40d28cb9110208ec5548cf719e2342c2a2800b0cc6287c12a8dc70c7a191c3d18dd30cda20f41ac8aab1c4a1a7c03387590a2a38e436887c1157603d44538630846b201c125412f95122a1c41c8a93111622341a986410c721c64380815502be1ce417284e90c2a06ec0df812f0c4e285c298421987be092a0f4cb790cea2daa07acdc71b7a373c2bc8b3881bf2aac5b540b9897a28dc2ab402d951e00b4342893f0bbd00d611a8272805b2a3c05c84db006a29241a98645127e07a401e873b0a5a037c07a892f026207bc451885f16162a4c26d83530a4614840168a8704fe2a24237883902c20c6c0ae8ab102aa1c6413241e9927e1a1401a864506a623dc54e804101da07a428c889304310996077860484332924447885f089d02e601a80c301722a3c1a989db0f661c5c37b8a890c3e2a1a0fac7b31026208205cc0c306a613a40df848d0c4d00d62908db3193a21f40d2800b19d233d433185230a3607d421c80b90786030c2a5855319fa342468f866b1b8e15e43388caf19720d4c26d821909fa08ec5548a6f143e1e7c6e98de90cea2a242a18a3708663a0c549841d1d2a3ad45478e41107e2c8c01a82c9056a0b146938af90d0a0d2c6dd88010f76285c0728dcf0e322a1c5b181270c7a063439b877f14fa124c240891d0b7100d657a8a9709aa25c40ab827f063e0dbc52d803508dd086654386728343161452d40b99dc207d42198e830a362a4c20e8e95193a21f40d2800b19d233d433183531d6a36cc0618dc70a4215e46578cb90432386427e823b155233c468585450cd619c467e83c314de380c1ac80b91a4e39040d040b99b66327443e81a519ea14846578cb909fa08ec5548cf11a16151450f879f1ba616141e18e190af23b842198e83017218f43238dbb1b9e390431441a1993a21f40d28ce919ea33c46858545169a1e7c6e9800b0cc619ac33883590c5206846e787c1157636ec4538264817314846578c9d09b613f411d83cd045a02e401680bf16c502e628f8517089a11bc14780990ab62b942b38783153e02e41b944fd81d230a210cca8f0186148c28d81f50a42380c67e8caf151215e46e38ee1086610e475a8db30a6e1e7c6e98de91556179c2ba85791b66327443e81a5001633a467a86630786342468f866b0ce2380c1ac8689147e32e41a98af51d06390403387590a2a38e47138e0d1672373c6dd84fd04762aa453786470c7a0f343d4893f0431179e69385750af2371c6d98c9d10fa06940058ce919ea198c1e18cfd1a12347c33586710186380c1ac8521195e14dc3cf8dd31bd22aac3448ee108663a0c75a85e71c06327443e8cb91c4e383459c8dcf1b762be45378aa904761a9a2f3ce39047a1d6472085148a6f0f0c64e887d034a33a467a8cfd1a12347c65c8a1f14de2aa411d84fd81d230a20fac0c306a6123427481bf03ea0a3c28d84fd0dee276c54487170a462bd443b883f0b0a02645918a5b01520cb42128261031a259450b85e683eb2a3c061835313b6146c38b86f709fa2a245498a4f12e624fc3428319067625644a985eb16e607d227ec0c306a613a40df848d051e084a240ce1906a615e457a8b39157a2de43438e2500ce38e4355851512523a74756851106c208d4139833d088a3aa474d8e8900d6273c56a43f98f321e6c55040f7950e2a2407b8b6487db204c3a543cb81d208ea1bccdd304fb37a4555426595f20f345ac425b8ace101c0be40c389b2030c54d40c788060fe432440c384b6030c0638a8f0a3614845498a890a6e0c6c3858942818f099426e852d007a169412d80c3151e270c2a8854909be148457a837915122b4c5118431150e0b2445189fe81872a3c26e82651386096c51b85510a7e15242d28599018e0b14061886701162d5c0bd8179058a28dc54789c310ce022c242824f0a2e146c29089af15262a244b98995050a09f42058a8709aa183434988390006222c48f87fd0df6188438c40c384ca2a3c26e89c30b32137c063852d018601b41e54285951e20dc4ea888b10e617ca132c25b0b4a09943d98ac284cb16942908a890a362a4c12d8a8f127e0c6420a85170d0a154429f85490b32031c132891f07b620dc41082c904fa0fb4543809d0c3e13f438c42658b4a349c64e8c13110218d42908caf04762aa467e8a6f15f2371c43e81a519ee1f3c5a687a31ba6) (ReplayFast.packedGroup 6 0x2a542908a8f117220fc3a282e90b52174438d894f116918be249896e8bb30c142df45d1884a055c049871c8b0f161c586880485d30e5c17445878a421e6a24cc3590d0d115e4f4887a88431054226858508de0a3c04c8b2487370e6c29643dd8b322b3a141c397073a0a0a1d3c425074e26ba145c8af05150c7604c86f4850f2a4439489cb09ed082e317820a85070a1c14142e9863e0e4a159c1990605093654886fb0ba22adc18e4091868e024454340ab952a1ecc1744091812210e44038a950a422a3c45c85b105660b64055845b08be0c3412640ab8e362a3c54a88b90e7a2a4451b88df0b86162c3a283d309ae2934439805901550ace67e83c3100e2a545478091087222e42d88ce90cc219943498e411dbe148469383dd085a115c2308e951d4a3a1470182b30a42201c048843907ba0c3422f845b152a2a3c45c85b10a421d14212841285672064339892d127e0f441f288810c0238643a28cb11d6a196c41681a5197233d443b87cf14de2d3457c82550f4623cc6d9860f0682250a126c2d90e3614843a2824d09ae055c1cd83990b0e15f4159895687bb349c2bc8cfd07862a5454788b90b6233a433086650d26390476f873d15223a0c51b88df0b7e170c3dc87bb0b16250c6e387451b6608fc33883d311ce10744d58e191d2a3ad461480e90cb6069467a8d091a3e2d343cf8dd31bd219d457982bd1b762be45378877197232c41e843d395260cac0c58b470bb109362908745126610940ab8051049a02142ca42038b0e1262048ca87151e201c54a88b90a42199c3c18745084a024445a894f042e080c48b40918a42201c54a8a8f11721d143338783084a20fc2d4873d12660e2404a88b511f2253c1e9871b02ae135c48b84f10b0e0f740e28091010a108238ecab50e691bfe54a87b3095728f43624421818a15fa055c9c5138e2a3c34980a501561e0c47184ab127a20d4259810103790f8e212871b02ae135c04485870afa1bfc2bf40b3951e1a4c1d582e705aa200416480b30ae22b2a1e9ca95151e1a4c45c8a9111fa28dc4e389c50a022ad45268735012609fc38d82d90dca0b6c38e40b38a421bdc3a28057884a015c0ab40918e360c343a2893307122b9c26b815707360e642be83e3010a2a7c05980910afd02ce04c871b0e8a0e24573842102ae0f4c04280b2928f0af44a38e9515e5253e1d582d9118524c6349897891eb09ac47a491d80960e3247cca9510da1a9a47ac26d14f523ce6dd89f11baa2aac3368e250cea1a7c57848f1836627da473ca95116624c2461c8190cee2002449c06102ad179e6f48aab1b8e3a0c15e8dcf1c1a389c34f80670bcd223e0d984ec85172a3c4ad86930b35072e3a884ea838b072c0e2428785160a1c0ab487784462d2a24dca930b02126a43aceb50a2121ce05280ab071d015e0448056900f201c58683470a421e6a408ca930b02202a403c3470a422102402c3470a4221023ffc05912651f9e2c282f2837b27144e381bc8f3706cc27545db92760f842ed4783814a02ac236476999e2254457c419b8c6a2d2c0cd8aa88ecb161450146f784d61bda224c7690eca112238ec9c5138e2a3c349843112aa257419c89d10e39108621087828f331d1426b478389ae02b426a474b92aa12aa3a2c04b073a24ca3a1c68510321c1430086fa838b07140a9471d93d2173237bc1770825182602886088deb109439a46f1815e1092353c7b310221a9a366c8b9151d1b162e08b510b7d1a9e3ff8b291009195e34287fe8c93346c50f423984720bca2bbc5630aed0de63cf837884ef374c33683591b7609dc6e787c1030a18a2311c6030dd21aca310c95702ad17ce37d85ee8bcf2a4c548841d1d063a5431487591c3214542ba8e388baf37a433a45d3843a07ca2a2c2b50a8903ae5a280eb030d16462d288e71529157e21984088aaf0b1446c454582f207ca28cc755030e2a3a201cdd31b9e100a240c41b0d89100e4f8859086ff05e442e4125824a05521a4c34916c10d0e7418aab1c4a1a740338b3e857b371c2bc8b5a84f328dc5384273858a1fb2107cdbb162d05be0b7820e84b71614147855e846b00b454884331535080667e8200825b1c5427440dd865a23c41f8402d805a2a3a06dc0db01b9031e1fe80c681ab38d413c40c393c627142e740b995aa09e2016c5210059014e5448839131900b60168a890a36014c549893b0e162a1c18d869307c2177a029c2bd0172146c5498a89005a030c0298867146e242449d8adb13260d0c2a18a870d2620e448f872f0811014e061802d01720af428f8585058a146c549893b10ce148c1bf8053097a159c2b1890913261c24085848501aa10e426d8541025a10542018093013211bc01881fd04e62652096c4391276105c09640d5846a1022029c0c30b0a0dfc01680b915fe147c28b82c50a362a4c544893b10ce148c2ab855b0872113426d828f00622a1c0fe88a303e2096c1278199011224242f28a41148615144aa895d09021e8402980d51625014e5448a8710721a4c01787e902ae01641c38053000a0ff439b8a53013a16e437a85188a8b2a1c349859a86fb1e8c6e94343858a12144b98a370b0a23241258ad902f605e41368995139a237437d8003084a0c7c1a1837d09aa154c14781bf0811100e1f580a90806055c063803703e11466378815889fb))) (q (ReplayFast.packedGroup 6 0x944026826b127e19cc33381e3082a2bd457b438384221c2c544404b80962874306850c80972a3c349834704222a240d9838315121a4c025842516da1cd41d580930912055a1c1c397063e11b40738a8c8433078c1b742118de6187a09fc3a1135d012602482d4827b0b2438f85af0756084209bc045084901865478401111a1694445830516860d4c37e85510a7e15245868a8d08d622e451b88670332042c1ca874f0b3604dc09e8a8f151a22e42d28551012e1bf4200888d11161d3c2cd84150a7e11ac0cc8ad9146e219c5a1839502160c141a98549161a0b14464887b16ae2a1c49c895d00c2143c0ae871502a600c409f897315261b9419583fd0fd504fe0bd8867146e0d4c5148a3b132a04fc4f589e3112a226c4f384ed03de148428d8a8907062a4a09ec63912d21b5451488e9028a143c2d5896307b2044409e81790dc60864125413d8b3623a409f8145026e10541a989950bda04d44f1889b13ce246c09e83fd101e2384397421995120b24410411182f6044410c450f860a0d7c2878a888e9f2a3c3498a8688032a3c2008a8d127618345434401951e22e454640c78802031a397ca9300c61b92393c0ad014a1faa37ec5a5161a1bf2385c521068e210237eca8f03ea2a24290834710810d5e54688b906ad1b96549832b0dc91bce3ab84ec8afb06cc3978a88812f025c54644898e4e1c7c244435f8e32187a184ca89036614840254097800214fc2d28a8f0b32167c45c857d0e7a025404b830906162a4451b86f30dfa113c085819915b21d3c38587611436285c3dc890b11c6109429180030a362a4c072835e8ec32a3c31c87190c3e2a1a3a7ca890e161d3a1afc35f12811d4629088e28e9f2a3c45c83190a4211b2385c28315b11bf6547893e8de715f439e8a8f11720d5a15fc2bf04a11b9654987f70a3607540ab804311551b8e290888e8d871474420457d8aa215f2316c2c5084a015c0b984128c1301e444845e9867217464f4813a8123024454a45c7917220d454a45bf8b4a276a2bec44b0a050d0e5558e251c721a1c28a827b1c1a0d0c7108e3516bd15be32d8a89196232e443b4539831a097227ac645127e1ad2279c05903a902ce1e880b31511018e1958062897f220432d8cb916962dba25aca95117216fa0f4ce8303d10f8e04e84b487ab236c27a437186e21aca1e9c64111ca1ad213accfd04e90f36043887a868325341a0438b952210b423c878a85ab0e2c57f839085972a3445d870a85830ea429a4267859205e40f6423f8f662b62110ca95149e171a10ac2c50fe5012e110804b0429072e74b8831152504ee49e8760824f220432d8cb9169608ec1e68b5919d218b41e18646818b1c542794033868e00ca059c347006502462c182f2806717440198091087202ac54740918ba22a5401985a90dfe22e4547403380662a1a046ca95146e21ca019c5d1152a2a3c45c83d30a4202cc3a887490396049c21c80330ff216742d186fd107e0232019c1270ba20f4c2168a93078633a43308cfd0cca3a54059874919623ad429081cb0e9e1d445998a8f0d262a5445c8e411dbe0244693813b0f760c144038db31b8e1d142bc823f0ce203141e18ce90cc233f43328db3047e15e46e386710a421d146588a8f0a5a0e6c1cc8397084a0f8c61480e90cb6069465c8cf510ee1f3c5378b4d15f21e7c6dd89f1057a19d413385390066165404380990e6a15f416a86f284cf14b41cc839b0a421d141cb83e305ce10942168e9508722a5454788b91c823b7c3068431024210544ad8e1904ce12f451b84bf1d0a0b2c1608af284cf170c045858b0afe0b2c04640c58c0219cc41f888109963864174865b084a069465c8cf510ee1f3c5378b4d15f21e7c6dd89f1057a19d45798e8508c6117455a82510f320314173808c82772a3c34985d10166049c21c8a9511722ccc13386fd0a4220fc3cc412781661d4448b40b3951e1a4c2e88a9511720f4c29083d5087210b409380b307aa10e42e88a8f0d262a5445c85211276166c48f84150dc61bf43cc40b387a60244296839b0165049e496893f063220fc4a782e90e8a109409381c90e361e640ab858b0b8612f42758295054a093c0cc8085060618242ca41278e8a2a5445c883f05d210944ae8955129e206434986e50b0e230c3618799042e184c2c5818d0bf2170c1828a33145a048c0938aa1027617a21eac521108102ce1ce8399072e02cc16c83e2816702cc1f142d5859615fa046c52105d21d143cc842515be0b5439a870d0132055c2ca805114c60e3410a83d5109202342b782f48f331c6c174879886f70f8449a42c195ba0dec16087aa916b1bdc02b4573907215ca43dc179118d21ce36a85be906b128c45c87e6900f1ee44a1480582e2104a38ec93b07c21832388c06104c5195e4e7865c8ba30f4c21981b3122d161e40c8656897f1bdc296839d072e015a1e9ca871522206422b8587152a28dc76f85791d06148433b85d108722a3c7208673127e22e40558e19086216fc2e18cfd19d220fc2c58dc70e8a0ba44ae87bb123e0f0c33084251b66199439a8eb5013a024c61484bf02ae03a438d865b07560b644a781a51a4e0f443888cf5047e32c442f8d090ce232e446f8d1f10ee0f4c1b88b4d14de16e43cf8af900b2374c6dd8de90cea251a37aca9110ca29d22e8ca910b0e) (q (ReplayFast.packedGroup 6 0x3ad4219842d1dbe3a540bc824b08aa380c7528dc70daa09dc3a7c95f1505188622e8463049510de36086b2868705e443841758e5e2a543d98ce90cc233f41e186650f761ee476f87f90fea386438482a505420c4c1498a8f1c8216cc32d81a519ea342468f8a8718523ad421a842d086e16542388e950052056c60984eb05f21bbc291856d0382371c6d982190af21484362866b14de19c40ec861912be287c31e879f0c8e374c6dd883d057a19d4546841b1c060d0a03ac175053a1c2439782a10526295421a8437152a0ab4026826b02a6085c012807486af05dc4dc407580ea07da050c73d061a0d5c3104029814200a40a9474182f22d3a397c2a1054a1c24543872f0e8215cc36a8a888e831c24547843308720a8414986c502f2013412580ab15191cbe2198a95151e10b433d8a928e130d1c384463f8c7e0a32392c3730fae0dbc020852d0d651c762b98a888e130a8415284e88e0720fc3cc403b8076252237ec957072905a60b48a988dcb148c27845cd887e1732371c32108d91b5e37c8a928dab0d1c3b946c98e2e187a24ec8b909390f5e21c897307ad1b162ca817915f51a36547868d0d730f8423b417182e215a44ab452f9526146c21f852e8d2b20e454342818502054c147830786160c1a1aac58106a90f7e0aa817b02f20f7c4bb8a908d232a544b98a788cf712f42b48a8d11720eda30cca890c2a1e4c1554603833229842dd45ed8366155a2e6c3470d21023654a88bf01190e2e4ab838a8acb00f42b245b1908e055a25fc4390e81108626b807313450ff6180852309d90f0654a84330b4a21e2168c94d1486279c40f85cc8573110c273428580821ae209dca9510b216c209bca9306561b22088c8b9151902ce33b8641129a1b9c30388190d7500c654788b90bda26f421c8433152228dc21f8a93151e22e4142893b10ce030c2a1844d0896152c2a980b314520f04018869508e2166c543841512aa0444006815d06be2a2418484208223054c013899702221b8419a89e70275044648482c515b2092c212817b00060c244ca8ab906bd00c62198a91146e2a3c45c8553006212fc247403187822a3c45c8433152228dc21c893b016610fc549828510ce150c226844b0a96154c0a987150fd204dc0a980310e2a2a3c15c8a8715121a4c18d813d1212044209bc90b02aa166c20a8051005e2a24543883905a20b2c548890915b2092c450813702f628ec26a899507fa23ea2f6c0d701a6176c543413b902a04ea25fc1990e110f06547893b11720d4c3068a8683f307e466181a510fa32745778cc482272a3454788bd0781032633d80c88223044c088428591720a12120c241097d176e38e8a8e8bb3176c54745ab8eca2a52133c81904cd147628e88f087370d1c1cd428b85162a3a2b9c6770ae5161e3f38a948aef15dc54a45198ea6146224fc347093d030e0618a908af7289c54a413d8ea604f222bc82b08ad086610c856e8337066c4c8455d8c322a522a4c01d0032229a29fc023003e229a295c03d0dad143e35a82c9133913963198154872b11f41ca81f289bf14ac58740438726010c1c444dd952225cc51c8702875f27a451883ae894327e437644898e7a022a224ca31141d10065208a4315410826433820887cb176454a43d990de139a1dbc6c515290ebe41585cc871b006400d839d08ca00ac1c6421d9526129457184a0835709ac10e81aa87431ecc51c85ca872b21c43e9438390022cdc3fe42c190261acc35a86030c7e1bea156c7b309090a0e20a859a84a328dc25a41cb9dbe072c42a88e70aba20ca11fc2c916e6299a10ccb4b0b2e26420f1c9450fc5075e22482aa827b1ee415640dd9c6e01aa063c7b3119502d6547868507ca161c3dd856c8097012c54640b3943a2752025c0b30dfa012c5358b0d15222a6c057873d0a7e169405a80b300962c3454d873d0b4a066454788b90d0a24fc2b0844f142220843718a88816b2b6443d8425016a2a3c0d98a890eae0bec54340b5951e1a1449f88b901ba28441e98a8f0d0a158406380190006284450d8a1709da0c24291851b1526039405a87be81bb2a3c34280c7900620841d588d681671bf40258a6b161a2a4454d80af02f214fc16489570af6055c0598a8f0b4a1bf40258a9102f20b245ab8b0d15362a3445c81990e7a13940d984df151224fc2278a1104222a1a059c8711031025e2968a7680db22e451b893f03c50186135826d00da0ebc1db81568097025c00c80610076006c543804b09ba137c2d28a8f0aa215242cc859f01661b4c23240b3951a00ec00d80190006148c5478693117228dc3338673082a148428d8af501662a24549873d072a07c44b9810b018e00fc37d87eb07d6037419488ff01321cdc50b8159027a21c4392817b0545025e543804b151e15442a480970a42075c544833f151a22e433387270059075e29f86fd00962a3c2908a89067e2a3445c8a37005a078c55741d39172199a04bca8f0a19012e2d28a8f0a922c3402585a5151e018437e80970aa214fc2a485990b3e2c341a98383151a28dc54788b906a6286c276884112ce1c5454482fb059209445468a37151e22e4349817b02e605e40eb81d304322a34547828304da09a449f836f08621cf44ad8727013217bc085839502ae0fac47782c116a5086611f808504fe24fc10c42518496) (ReplayFast.packedGroup 6 0x14064401580e209742388193032210dc0ca801515760c5c0f3802c88a710e42c5854b0af51146001844782f617ca221c3470e89109e407881f1541105e049854b0aa61c42027ca8700ea2a4443385cf156e00a41898471151e013c4aa895d16e5046e1528347148d013e548894d10ce1c1c311811b02b1005e00b8011152a111c14b4027804e0a8415283470a36139a013c04f0d720cac014841509220154013404f868e146c02782a1054a139a1efc78f00660aaa063c973018d0c865498321095a08721cfc66d1b8e374a11dc88104750d063428a24866f2a340c3873e85a7061c01642a7814a02b41f8428599722d2a13bc7c50601098e39a8a8083d3124c19b418585a60b7454f412b8b8a2a42094c523148d04963ab89f6820f06fc4fb40cb9a12347a03bc0431121013e35c8a9300521054195858900aa009e22184410b5a009c0ea4029820e0a9c54a8341089a112c238843f15263ad403b82a7152a0d04225844d08e2041c1898a871072125c027815902ca2dec61480e90cb6069400586ef1826070410c8cf70cc61f3c67e802916c6275c50f8255193a1ae421f8a9300ea2a4475a8e41151e107474a84391dc2386474182a505420a4c6e385790f5619c465781250ada1f043d18185151a380c6e986750bce09dc6de80cb1b6504962bc8dc7193a3ad43778c1315263b843d58caf0ada1e8c6e98de903d22b8441d80cb873e0992027c2a7152a0d045438029019610fc5498129000a161408383131072125c03a8a910df610e415282a1053a0a4c02785ef02f621c4210404f952a161425e872f097500a61538a950b0a0d04543843f152601d45488439054a2a3401486f50e5e1312014c2a500ea1ae4153834108722a5421f8a9308961134238810706262a1c41c849715221bec70c80cb1852304c75a8cfd01d21bbc32d81c10432069467b87cf053a04946d9812b050a1d243b6858502b21cdc2ee827104c6013c01481db14ad0a1627b8a8c825703a432d81a500161bbc0e0821919ee198c3358a910e5a1ca45378159151a287c095879f1bba371c337803312be0a12092ca8f15220bc44f58a8d0c7213dc3908124873f04345464365998633143d087a715410496547894507c22664092841686830a944d842a786261d94546428d80ea2a14548426599d20f0c3184107854a1f4a065c0cb054a2a4c1a3884c820b2a3c54686d3117210c2065c313019602fc39180bd08de2a543b28a8c8197032c3df80cb0e4610fc3ef8439150e20e4189849700ea2a4475a829d00ee1bec2f58a8f020e36cc4a281050b160a9415082930a460ccc0c6873909720a9c10b861708de009413288190e5e2cac0f64265951a2a3c6d98945030e105c2ec860f0681041e189829d054a01d435c8e190e4610e43ef8a91019610fc5438839092e3ad403b86fb020e17ac5478dc70dde304c614828d0a4614841998caf12be1cdc25c877f02b21df46628365020a1a94132436581d2196c0d2800b18261bbc0e0821919ee198c3e7866b073e19c467e89d7143e1e7c6e98de90cea390474a8a91083a3a0c77086291b9e36ec2b68c9d151a1bd45248284851b1efc06542859dc215e47208e8316b2380c50f83590f3e374c6f48aab1c4a1a7c033875909022a32132ca1703bd064e67e8264820f17ac2c58a8710720cbc259809d00b214e419985230b160d1c499839d072e109a082ca15063101de54388390d7201d47418a91054a0a8414e8313052605843738365065e16f404e8585031a098c03b8105102618fc44382850fae1192082ca870dce0cbc0838e2f0caa20e4080861706ca2a3c21f8e951826107470c8105128a168414686210d6e1fbc06b860b07be07b2082cc2901d2196c0d2800b150e1bbc0e0821919ee198c3e78cfd14de287c12a8ce9020a344c7208db3068e130470185210e9e10da065c313152a1d9454640c980e62c4200ac1950326032c2298451002a004406447df854a1f4e3d58a88821b24fc5488813021a19143f18a490df62a8c4ca87de80e701f4039821689bb043426e47bf868e295a3d5c521068e1e6a3b9c347148d1d9654788b912d516f62c2825d0b791cbe5478a010e5d1d8667e856c8e5f199c54641d383a62a3a27dc411153d13060b0810104fe1ffa25cc10109721bec27d858b0bd50d561aa8a948653272c39b832883532a444b98863035227240bd84c08e470a944d841bd950e1bec0de8b768b97162c2c285ca8e131374373863e80fb01f404081f2886f371c3d18dd30cda20f41ac8aab1c4a1a7c03386ab1c7214544948e9d1d5a14441b08035067a11147548e9b1d1201ac71a84371c4118fe409863e8daf2a2439b8052804709fc292891d0b61007e011801f02e61b7458341859b8e06145ba44379b7610da36ac4771692177a35ccaa71519188654789450d71184629088888bf710e454a8221118a1b5a2b6c6110786191a22aca9114922adc50684f6886f0af4706417599fa275a03ac075154e2a3203ac70900ea10b4549407580ea1cbc3f787f91c321c2415282a106260a4c0ba815d017a01346098a8f150e30a437788810cb606940e0800b043233dc33186210f661ee467e87cf078629bc50f825508aa25142b683e105f211dc39185fb086d18862198a9482eb1c24219817488ab18847428ce90dde39046098db30f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8449f804f05a212f4524805b09ee05ec1258199009a0bc4237802503d901b602a8caf03f2005454a844b089a11c460988810cb630a454386ef0382086467b895f19e621ac18980751522009c0ba8a1f00522a3c6e3895512ba10e420a82a105260a942bc834709d6147c03982a1054a15e402a8caf002a2a54225844d08e2304c6148a870dde257c0148a8f12aa25747208eb515123b8421c80751522009c549841d1d2a3a0c35c8e1905260c4c369806d00e2023404f4073814601cc6f48dd30f3e36cc4f589e7113a2a3454a87851512266464e8a8f128a1bbc41c8c13195e2a4c548810d00b6130c09387530e720b944698ae5045a0ccc02c8849017d01ce0148015152a112c2268a8f150e371c2bc8055195e07e400584711826220432d8c290dde070410c8cf70cc6257c679886b004e2a4c0ba8a1f04aa19c40518675151a24fc0368073002a0a9403a86b91c32009c7708eb51c823a0c2a4853f157a1a1c03387590a2a38e47128e03155502fe19682d48147015465781f90016005454a844b089a11c460988810cb630a454386ef0382086467b866312be33cc4358175143e09543d1839f0af200a400a8a95089611345478a871b8e015465781f908e2304c440865b18521bbc0e0821919ee257c679886b06261ae403a8a91004e2a4c5448175143e1e8c6e98de9068e25544ae88391c823ad47708439083a3a5474184151c320a8414982a5080636ec33a8db313d6251445289e313ce22744cc87850146266454789451c823a0c3f887530d66297c3768e0509a2037a051ca8d00b6130c39c82e50bea0ccc2db805913120cb42c58418813f36cc2bc81f90016220432d86ef0382086467b866319e621ac6e38a911526107474a8e831c3205d450f82550ce21e7c6e98de90cea2bcc57080730a9214fc55e868700ce1d6428a8e391c4a380c555408d951e1b4c54a8a9106ce229459e89e7113a07b43c2817b011a12f42c284ba811b2a444ca823f06e101ce377876080e307e400588810cb61bbc0e0821919ee198c679886b1b8e165c4f581751b66287c335879f0ce2374c6f4867515e61d84570406d951220e464e876d0ef21d24155805f8d820cc202dc12f16e6188a02ac2a50f55005654782a105260a7400a807300aa2a3200ac015023610e403a8a910052105435c829d151a28dc12888b90b96154c20b8055005a016c0018439002a01d45488a8d04a222e451b811b004e2a4c1508293005a1cf449f88710216111a02dc2a702ad015600a803315122a1c2b9401586261ae414e829300ea0a840148415004e2a4c08d80710f661fbc54887f9068e0234039809f00da02fc5098a070b160054182815b0fea10e41528a8d127e0154548800315ea21c439e817b07a617ca02ac4d7063e032402a80a302260f143d58b0300be016a064c0050b16148c20a84d501620a9c54387250d82124c3d5811680db10e4548854b0aa6150c50e8a11151a24fc016873d00da0a9c1e9824b08a2108205fc0751522009c54985011519027e20a83ad007a14ac23883250146027c1b7836b12c227742c5854b151a249c211408d80e20054182815b00ea2a4408d85230ff20d1c3fa8439004e2a4c014829d0a422a2404680bd150e11bc4aa895d0c2e014c13b87c904da09ac13f852d0e7a0a3446f89a9067221a41d7408d8ff22a4c3fa81d9151201d454884390fde00a42fc8a8712ba185c0c7860512461e541d7833103d20eec22480e480e3005408d8a8f0a422a240468071060a17fc5434071823601d4046802715260a4c038807515222a3c21c80bf017a11bc1288a8c80e301c4543408d80ea2a445478439011a02fc05e846f0192094454640c986261eec3dc8943151902365438a8f128a046c03a8a91087214845448015004e2a4c150829300520c4c4aa895d019228e43d981e309ba204c046892113c6202437588cf09bd03262d9811b0a4232bc32d8cb9043233f46748a6f07860324323863d16c503266148a8f0b66196c0d2800b023601d454884390a4232bc65c821919ee198c3e782a1054a14dc12a87a3073e371c6e9883d0cea1bbc60986b9053a0a4c0398c9d1d6a005467e80271526386418980c9089a112c5468a371086227402740c99c822a44549841d1d2a3a0c76f8af3107609942a48abd0d0e019c3ac85151c7238945558e05146e22e425883e4811b2a443f1870905822cf45488a39102617bc359817b12f501c62918a9113d6181c2908a890cd220e43a485a106060764249819903510056547811b0a422a2400a87490a4610e40138a9300ea2a4401488cd151a28dc37a885f11be271c4e28a87107225544ae87430b2627442f480bf017a042c18a846f135221a200aca8d150e005445f80d301ae176a00ac075152228dc45f8453117e01d4548885f146e046c15086b9053a0a4c06880d30872009c5498029082a00543fc808d0aa6105c0168a8f054e24fc21080c90216114200ac11b0a422a245438db3002a20e43d989ec802b2a3c67e85b3132229bc08d8521195e0a84152853719d22a2475a80270d72386403a8293053a0c4c41c8e4119fa148465781f900160f0c3328cf51a12347c3358e03117e01cc000852308722a44549841d1d2a3a0c00a88bf1522217c51b8a891526027404980f7127e177c08581230df60ca42f7815902f6) (q (ReplayFast.packedGroup 6 0x10b410e806908f206543498043082a0a0c21886d304fe0db40158932812722e45464069952616240a38a890a360c84195801901262a3c543849d10721a4c17e8111068e0494400864f05921ef4034850d14a610c217eca87151e12743498093152616240a38a89085a146c09b8a9505fa0d4c1a8828f10c2039c54642fd952a049417e864f00ba0a4a17ec58905f912765498491885a146c1a3886c890b2c9c40b839487330e64205839288ff0ba40ab43558652107c1aa406180c211fa233ca8d030e119a1bfc37f16962aa44cf823a89030bcc51144558566089c37b827f06d629ea229ca7d114e2c82228c98f07862882227ca8718521bbc2a7444984462d2a223c85515d22092220c9a7135217d210eca930a36087203dc3ad00f62362029ca890eaa014a21ec67d1032141a1d3c3a7151d0ea600a82b0827f04fc1d48424874f25cc21c8a8d068e146c4d989ad087a2a1c2208a95082a075402c83a68883110445d8666887b10e44bb8a8d12ea242c1a3851b136626b407389670d8610f454344418a3625cc54a89b3135a10e438080ef074f27ec0d98a8910721bcc206413f827e0e9a21eca8910fe20e453f419787761f3a0a6c7550c9d052e67e83c3029334143244147832e2a4a063c14b0292051c0a68335018d10de45c8a950ad2171a210c433068e13a2074c0e916962aa44cf83ca88330cb465c8aa900e232741e5411d872a2c9c64e8597023901b6330806c86ef0e8c1dd86630f9e0dda0f7c1ef1529070619681c0882f37ac55544139bd62de2201cdeb0ce90e7e3d1839e87ef1e8c6ea43d98f3e0e7a1e9c79f1ba907e60fc8cf4878b07e467b400b83f2002a0d2c1a519e90eee0d28cf687470694005421b843618da1d0c21b0c790e5610d8cf286ff220431a42ef9102196a074c0e90c690906120856c819b0334301428185de0a02100c241040109461288a94868b0e8454a4307868a0c1a1b8c5e315290dbe24e8a9480ab2a542c283bf00a90cde1d5809d0b710cc602a8a94834f1b5454740ab950e066c6d980ab152a069c5478685002a169419886d915121ccc04687b10f5e0f842618a8c8663069c0dd82bb033636cc54780ab152a169454380150b9a2a4c36c8a89011a1d04548831b066d069e0d38685151d069e693819b1b66069c1b78c2b01d2196c0d2833086df349c19881a503f221f4658836f19390cc61988394834f2a1c40981a706de15bc0748c28834f069c5b485af0ea61d543d88a8f12d2061c546436f8e922da2055ca8f06e210e4055836f15122a3c1a387b30366013c0f78a8c81572a4421980ab15190dc61b7870b15110dbe1b783710e921a9c543437186e226444404371993a21f40d2836f1a4e0cc450c837116990dbe1bf8a87033636cc1b785a5151a164448082eb0bb501b6331806c86df0d1c5478a87033636cc4ed87b306de00c4546439594320dc45a6437f950e066c6d98a8f06fe17fc5478347087206ec2df84ed072a146c3db88cf152614a41db437f868e00f40dd83d706fe2a421cac43905c62a4c4824377969a2862036c06d14310dc667b87ce865b03a432d40cb99fa0f0c065419b865a21f40d28c2901d2066c1988cf70f9e19aa0cbc18b032d0dbe54a89bf007a0d1c0dd837f152207bc546436b861a14b2196cc9d065a196c0d2800b06d632740198a8c86d701c467b86630f9e19aa1b3c1a50663002c67b8662865b03a46144321952610b41904227897a15a42bd4225965a08941138b54865322e454743178ea614ca18acabd098d0c4e3ab840886071ce41bb42f3950e1a4c547408f811e104a172c2cf072902b618f80ad07d10b4654485f50d290b3e057842a8583012c37f42b38042006415b8425011215fa152c71907d90a863fd891e823b088c54441198232047427b4293952a15a42178090851b16941ec4277955a371c325417d880e0b3c0be425d83a20ec211fc3d100662a2210cc65d0d1e0372061ca91146e030a0f7c3d704a107a6162848483cf165420441e38a8e20420d4c68511ed067e54a80ab16a217c20caca93030612bc0cf4193952611044054191952227ac143418f80661c72078c0f101de0aaa0bace2d122238ba097c3470ef5049e6e385790ce1046e0bc824b033228ba089c23307ed04362b4858681af20e452880d681bf145c27540d793f21722051ca8d014608d2069c1730825032610b8425017f0e8c09f40a38e7a113a04fca8d09f2178439e8278811b22344cc4075860a0d7a039c71509d501c65448caf0b2e0a12036c7cf1699016e54888a303da2374532405589762c34179404f8f562c34385404d86a624b2014ca370e822a4200ac2a5002a26c2013c02b007e07ba012c95f0c79005600a8523054a0d1c523401580aa005454a844b089a11c460988810cb630a454386ef038208644af8029151e25544ae8439004e01d4149831302ea01b40128a8d15262a4449f804d102610f432284f50c561152026c93f151220e45498a91009a1d2430c87050e86093427b84bd02f61dc4159824a809b33a40c9402580aa32bc0fc800b002a2a54225844d08e2304c440865b18522a1c37781c1043233dc331895f19e621ac18986b900ea2a440138a9302ea287c12a8029151e371c4aa895d1c823ad47708439083a3a547418e1905420a4c3d1839f1ba620f433a8af3151a) (ReplayFast.packedGroup 6 0x2a543d986910df216a2035c0e700d50a861a382a085ef0bdc682428391520a0a180c98f03cd09de13b8e0c85ff32e422442fd8f662a520fbccfd03ed0bde1118b2685e32c9c0a542038b3e080a16acb39082508761be821c85a336ec03e41f7964e07da159cb27131d05266788148854314843cd407d87ee01f205bcb21016d0a562bc8378852710cc2744291952a25cc1a24281867a3ad42224259802a349a086c10d152908560a987150429034634088190bf21aea067c0cf01a210f2118c329145108ae67e83c30a0908762bc827c842f0f0c3b441f79a0a079e1e18a2083bf36f46e3883b1b9e38342098e270d3e08f471c8e3b03a315d470c8e20839b1a4c32740138026003c0db81e68227330c662822d0226229a0cac3530da6177a0c7c52109e105fe6dd83d282c70fa458083ee827336f42894133894622e42aa412386a611da08dc3a110a504260e68757151103ce5438c290c361212073ce1915a9018e2c08062819b0134201407186fe01c464e40a1995e106203ec417009b371c6e74047951e1a4c2ea401d80fa2bb414a804d06862a340198a8900fa2bb400a8047068e0134017839d0b4a164401586ff152a0a545478685127e24b43b2883f150e15cc41c84910142148c28b84d9024600740c6809902c6046c0a9401d808e15e47018a8d00fa371c6d98a8f00662a242d28a950b2200ac37f8ce9195e07e406585a30b3a0a7c1a3804d073a20fc614841919e2052c52e827d0cc2198c335867106b22a1c3398e191c4a1a7c342857309223a5475a8839125a24fc3a4801d003600640018edf1c820764091841b031a14e471c8217156a14544d78e8504f624a474e86bd0d7e05bc32985111d5a266c099840514f5028640c8685151a00cc5448749073a0d1c3658933071a016451a82ab08be116c079824b0332039a026c34700fa1694546859100561bfc54a8a8f107e013403e8a8d0b22028441f85a5152a00ac54786ff068e1a143b2892d127e0a54576859d0b461fbc3fa87f909220424546893f068e00ac0198a89027201645438b030d8203343de413987be0aac3c980e70332190409c41098a8a05e40f68041158204240cc857f0f7a02fc002831f16061d4402c8a8915620aaa026c3b70cf6169454a804d0c4a13641748424827327043de40e78f2a1e443dd8a8d127e1ad456081390bf20c14171812101ce13e408787ca819b06644b740a180562a3c03e85a5152a2a342c886ff008e0d1c342829f052a2bb405682b30e82028421281570f7a00cc25e867b0332021c54487f50ff2085c0c6817f031e079449b893d032a0164543834d0c2e03340a94195868e0ff4387843908a9063e2ef856b060a056c077859507f903360008304808f011c015807d0b4a2a5454685910dfe2a3c49d82a10cf60a54576817910f6063c1848871129600dc54388390e9207dc349860d03be08c42cd876f055604f436780cd07c1063e03e85a5151a164401586ff152a2a3c49d82a10cf618941db859d0b46109418f80bf009a136427088e30d262a1a026c1790329011e015807d0b4a2a5454685910dfe2a3c49d82a10cf60edc14a8aed0b3a168c342804d008e06640bc824a808f0bc40c7854504ce05e43128047084a0c7c05f88ab09b206560ca85b4831f27cc55187ec80fb01f4547818f03a2004c0e781e683a30dc43d9802b03a2067c546418f80fa0dc43d98883151a063c54341d1886606c62c28ad0816f2dc43e140ad872e0daa050c2b3056e1bdc02b827f06d5025e202822a80fb00540d88a8f06e22a3445c883f127e00540158a870ce6025c15085730cf618940dd82b502f22954050807d04da0964438836f04ae055c05b80ad08e9025e04b81d0836306c4544411b864a0c2c51a82d4814306ec15a82b0812f15e46d98a8d151e0dc454386731c321a143b289551072371c49f88b9009a380c67486611c8200ac16c8291053232bc614838503f210643318cf10f9e19ac3388359012e0a641488343002a01a42a480031b8e15e4674866105b232bc0fc86631b6630a420c87cf0cd619c41ac8cf105320e143398e1910721bbc1e18e410e9233f40a581d91a0a297420d827d0d0e3ad421084e90922389476f85951d2a38e428a827b088e01ac71a8e211c1a2b845b88b210a9e304c57a845b0799025e04b88190e9218640a5882d09962974343827d1d6a108427484911c4a3b7c74a8e390a2a09ec3a689291d0a11742308463075e108c1ab89570e1e09fc3608724812f2a3c3428765127e013401587410a8a05e40f68041012e19ec3f787f90cee2a2444b861305fe06642bf87bd04da00142ac84930e6e0b4204bc7410d0a24fc0bc81ed0082225c2a2883906ae046c4c289570496028436085590332025c3f8860483a3005415a81bb0561048e3dd830100a6016418282e305ee048c0908a0706661f6c08581350125065625e8a370c4a1bc43c541478082184a099c6771341039e546813101ce28cc19a40e794d204cc2f24093951220e43a4859280d30744017402b868e00ac54a8a93065610b410e806908f2146c09b8589032a051c54980e7150e2a3c34984150056024c5a18431083e0a4a0a3c27f071e011451a828108d20152073ca93065610b410e806908f2146c0214093951e1a4c0738a8c80572a1c547834701262a4c28d85890656))) (q (ReplayFast.packedGroup 6 0x36ec570804d1c1a14540668422816b2a1c03a8db319d201c4678801315122a445478e410cf22a340e988b9127e24b420a835304b6349c1e88839193a05e475a804b03860c3c195842d0a3613cc701847b12ce010c14482fb19fa0b2468287bd04ce28840cc84bd01fe04c45bd80b48387004c5448a87151a096c0258eb5195e0f4464e823b1a4e19cc70c8e4100ea36cc1778ce90436069403887cf0cd615e46e3867119e22a4c74a8e0319fa34146e38b4d14ba175c05c81e70385096e548801c843706941c741e1868e0c341cb8372811b01642fb407583c22a1c33b808d1c322a24548801300ea2a54586856905de33a40d280710f9e349c5a6806d1d0a33c4657833f193a2a3c720817914d62a6c11d8945015e371c0938a8d19fa0f0c08680551a0a26943c28e0300ba1c545108359043a229c207825b1d6a08ac41d8e0d0056121c10d8454811b2a1c1458a8c80eb2a4403a842d00ea0784544851b150e0c643dd87b9151e25a404682f8863319dc2998527062e1bcc547894505f21582133ca9102f20e2a0e1ce8507a6019c67e8a91038638b471787c108a6246441d83a50891070e67e8e85152233a43c3851505361abc0e1838d1d1205bc35183791c4214447068ead098620ea12dc94d0c821b9c287421b874a0d6c4ab82c90c45072e164881903e5070e35781c3088d0336710829b1d4a3a9c35784cd13b20e3446d848502dd01d65488a8903c205e454789450d0a0f6c5498a87011a20e403a8305069615f438f88cf0cf6099c18c8041049606641dc8202817315e413e40b59b8e33a417781a500e21f3c6788caf0476263c22282d1071e09541cf8dbb07ee03347428a91045602d405c81ca83c32a4400e41b18d0606c20efca9108662a6c53580af02f215a40dd82b50df9004e00983711521004e54881e1150e2a343398012836319fc17140b98af22b3205acdbb1b8e373c26540139522007405c8d27151a2a3c54487491d6a380c1778ce9034a01c43e78b4d00da33c467e8d05078628841cf835911722a440098e41016a36cc6e3833306fa105c2b484330abe06fc12d40b9951a2a4454380b9085a146c33b892d06a613c20a5ca890f4a2c2205cca8d150e19cc6148c9d150e1bbc5488eb5017210cc720841881732a440098eb5078630a46098ce9193a2a1c377821b19fa0da45b8807119e20bbc0d287cf02962a2400e8d27023636f41fb8a8f0cf22a341a388391c060e3c12a839f06b23a1418984e9100225940df87bb0f72077c41d804d03622a3445c8dc715261bbc7018ce9195e2a2460980b9139e1934046837b19863314171895512ba1e9c26b84268833380c6748c13078633f45468a91003a349c2bc841889af28b456344b19b8e29721b4cc13096106560ca8368899715e459c41cb9c1a072a227cc13089d130e26187a90455130e67484cb0a92130a229cce90f822aec1388452882f36cc5708dbb082d0fee13583fa88330bbc0d280710f9e2d340368cf11a0a28841cf802514fa36f41fb80cd1d2a2a4c70c8e85152232bc544807d07a6105c59c80070a9214fc3d4878911b6106220bce951526386474284171521131e55f815889632a1c61486ef004911161e186488833132c20c40b99c3238347108e9515263a1454880b90cba0a6c357838d02de0de42888ead03863a947538e89099a276446d825e857333a43c383af1c5a38bc3e08e2112322cec15c8e0c882f01347068e21082d0b6e16d8e0c857308ac16d41cf839e0ae20e5c68f07be145422285750d121a8c0e544459c320ccc32e806701ba3a2425841cb80ce072a20bc0670a2a0a6c3578417071a3a947538035099a27641bc88db0889046e1e18cfd19d2304c53e811a89872c841e18a7c89733a2c1fc44b187f210861fe84208603079c1808817043512b61f786af083a3a5a24ec30f12fd1216222837880e30bbc0384479952a233430e4475878a1f3a0fdce9b02de3abc0fd4447871a111a0b6cb5502da14ea234cead0a1511766d982d108b9118e10e878687d33a141f48a9088bb2b8422e4421871a1082223c1fb02dd0fa61f481c30a220d44223816e88c3088c142445f86a205ba22ece0d08ab0f4c710806707be115222dce210af22c520e0c22303811156355851515d511267068422888f0d8435783ef061e3a52222c6a30a223a240e1443d9d120fa2211c3d31c42019c1d786ab0a2a0e3414d842182de3ab40fd44198f0e105e03385150d560a6c1c68ead006a07ee28883788347068c71b81fa84bf38d412f44138d8e3aaa1fec8550d590fe642a8e9e87df24a435643e992523a7a1efce271c750f4e712869c875f389471d43a3874619921cac6610cc90e3e1d186628017002c331438d9dbe1afa1c2cedf0cb10de676f865286d73b8435f43579dc219621a8cee10ca5080e0cc85ba827f147c10140bf817e04fa034c35100d1086e10d834586fe0e520e0c1c116950d0e1ac8688835324fc0d4433d951a22e439f41118e3214ca073ca8f067a0d141ab8a9306862a4408880e686af0cf454a8345952610fc2d4434380560cf60278a950f66067c546404d9c32013219ac2a309250136368804d1c490cce70c869d1c4a380c168404d809a104a190c4d102ea0fe434b42db9b7a0af2118ca8f117208c421842719a2609c46884231947a08c452582da81cf) (q (ReplayFast.packedGroup 6 0xd442348ea90f5a037635180dd1c5a38bc3e0865d12322cec3264133839204cc5438a8f15122a4439688270cf2008c546893f1492180427a828b13421bec0dc84390552093424987cb13d227943af87370e5604743f284a083730d1c2df413398260bbc54386ef185201341dd87cf068a0f0c67e8c9d04ce192412a82b5037616140118a91083a3a0c5478e19151a380c49f8645149204cc21f8e951b8e049c3df851f014622e425184bb0ace091412381b903e611bc112848f0932096472082751442118a0e4c1c90c210ee614d838c82672a3427781330145002e2d787b10f5e05540a68a86800f304c1508caf07462a1c3778c290602002c5a68255073e33a4011841d1512380c2bc8e1919fa046c1e18319000e0e2416a8b1506b2388403383df0d56145414d838d06fe00d41408ea90f5a037432e8dc70c99074e0e98e848017002c1d1c3b907890ace17f83c483cf0acc0f3420f9b8e38646d983c319fa28841078364816f1e1c1d78e2d1c5e1f047108919167602dc58a43198a9214fc26a831907a62dea0eccdc71b6638646578c13193a15e41e18cfd19d22a1c61486ef023606744e785490a7e07621b2ce190d4603742298656827314543c383af08a604e21a2ccfd07860e8a16bca8d149228fc16b43158e6e1772028c68300a10c1e21d83bd060d097633c862e83ef07dc58a4241868a277c1ad41d98cba0c520e7c365122a2dea09bcb1504821f0a08ec4ff1636076203bc34709d9008e011802b1521008e6098a870dde30a402682ef039e349c1bb83bb0f9e2d3433b83db1c062a345498023087e160c74b825d0ce6390470c85790a360d1c385802b0a5e0cac24d8137151232bc7418839067e113c64e896709da0e0c0df811d02360a3c1cf838904fa0d6403380770572105428a84c1092e0a6c42786af07d30e341ab845e84bb2a4c0978022839f008c549843f07b616941a3851b04ba073c14b43db8046012c0978a92848333f412080e7195d09de09b828e827304e413b8e2085ef013417b431986322a3213ac51504f61aac1b5827502dd0f563d683a487433aa41d043d396322a3218cc86512261f6a13ac29b071a0d4208ecce9023908065be83190f59001e10082751b7a001a1dcc2ef08c201c217fc0a1065a0bfa1d2ceaf10e90e86757850a870b3ab41c243579d5a0d5a1b0cead06c10e36756887487173a2c74d43899b7a0fda1b5ceb506d50e0675a838c86ff3ad432843738bae0f4a1adc40307a50d661ac83d28697175c344434588061a22180c34510d5083659c8e0e811b0eac106808c823b047418041e183c223d2199c1e114f5062e2d2818a81ff03fc54a431d83060fea15ec4d715290476026811c83f7146c4fd41c18e2a13b207cca8d127e22bc34280f91205064e2638a8c831710fc0c540f3951a292445b838080fb330c662822d09c501ae11d822a8047008c5468673150d01462fc8730809b07040384023952a064c6938e030046386474b8c1305de2a1c61483d10cee3274582837f01e608dc674801300a20eec435806d169a046c1cf8dbd06b20fdc03e83d31d6a2a3c72081fb057a273c026806a83272a1c5468a95151e22e449f83470cf22a4c195851b0326238c1ce839709a60a7a0c9c1931525062e1a3881c814f0d1c0dd884d07ae2212028cce9150e1bbc6148c130601008e5468a870cee2a245498a95125a1d941a98415065614940118393071201442c4818b014d064e1a3884c80d701ac0c943198f821a8a079cc1306fe08dc079421b83ea086a15fcc13150e30a437783a08327145415f827b093a3a0c0c941fb8d0a251454a8a8d08d6210c0fd863912fa0f820fdca951172247c12841ab8a3604920c9ce8907f21084256841d071a3a5c0fd4181830206aa053c5210326029c18e430f8656010a15fc51504f62d74210428b8c8a2b02144ca95117228f42e04267868a34120fbc1f70f85096e0dd810912c9086e0738a8883bb2a4c0c581e283a7127474141ab82e606aa0e1c2b5002a1c4a0d7c3c316e1068e0ee8c9c819b00cc64e403b803200843868adf1591007e24989d30d62124a009c0131522007c01d8a95085e1c2a042c5890e1900ee5488013003e2a345478685125a0d4c28e40238032006c011401f8af20bbc67481a5151a007c0d18a9100262a545478a93150e19e449683530196086c6938b4d04aa049c6e383c319fa08fc64e837f19e23414510837d0bae19cc0e984150a420ba43a28425127e22e472081791d6a380c10e80cd113e247c33d89b6803f2a4400981a3152a2a3c5438a8d03a6105433c892d06a614841748179056a06bc01d8841003e004c5468032803f007c3628157010a1ef20d1c04f002502d613482be8123380c0d140758366245a009c0b500ea2a445478a950ad210bc048841f13c2004c546893f150e19e4306805d06a609fc195851b11c501d66578a89002602d454a825b150e0cfc64e823b00ea2a440bc86770af236cc1778ce90436069403887cf0cd6349c5a683d91b8e29742eb856919e22c340da8e41151a380c18686731d6a070c228858700ba229a12dc013016a169454a41c39b663a1419980671c32371c6d98a5d1d2a2a4c7428a911b762b8422e804d1c1a3a9475385151c42276426683d507d103fe459855c819b3a1470c83d300ce3a545498db31522) (ReplayFast.packedGroup 6 0x8c0038a95003e004c4b98a8d1c0624fc45c8a37004e349c25a8e41123e007c64e8c2918262a1c3778cfd04ce33a415f81af1b8e2a2411b83c305de01341dd83010c920df405c8e1905720d9c12a81270af20dcc28a827b0046004c20e8007041e07641fe84b90121009e00e8c131c32371c2bc8c29150e1bbc64e8caf19fa0f0c00f8ce904ce0afc0d78e0305de01341dd83010c920df405c803506ce095409383730026001c5468023083a3a0c11e80a71c32371c1e18a870dde30a460982ef009a0eec64e830119fa099c324801f19d20afc0d7837d06ce095409385791c0602e41b98e83195e00d411e8a8f000e2a5454688b9127e19e40118013083a0d1c15a81bb1c8214541f7838102de0de41c6829b1d2a213428d832b0b461674218886d105e238c280883f092a016401380c9136a262c04285b1075626242c640a79a4e046c06e8b1d07de2c541c08e2102de0de41c6843d1c82029a01ac787075e1f0455d8e21114e00d206ecc13193a08dc6e38cfd07862a1c3778c2905de01341dd830104ce192400f8a8919d20afc0d7837d1c0602e45468caf0af2386408d82b9163a2c5471080ea814f32bc5448c9d01b9007e5448a8f000e2a5410d81bb056a2a1c33c8023151a24fc45c8a3d0c8a04c4053817910b61f344148289149a007a053c007152a086c5468645147a22e47018a870cf2327454880f3067a36cc720810f1d2a029c3e687b5125a03b4560410f80462a4420e8e83150e1bbc6148c1305de01341dd830106ce0f0c67e82670c92095409385791b8e001c70c8a5d04fa0dcc03386ab070205bc1bc838d053614543c383af0f822aec71088a7026d033e20d82250dd2051c0f840c585a20d6403386ab070205bc1bc838d02720a6a00fc02303760ad40bc854510b628bc3ee87d90dce124c00f8ab10629014649f805080fb2d74357838100fa05ba061c6ab053602461c0816f071a0de2004ca4d001101f61bc838d074a074c3d6405d9d52074c209400b9c420f7c28a8090800f001c0058b0d0e15002e5468a89000e002c19f8a868017002c0bc8569195e327411d83a300e22a2454780070b4a1a147208d27009616642cf8b0d1c320bbc0118cfd0f9e0ddc08683c3086e01545a683bd1b8e049c70187150af21b2c28b851b046a3a5439e830d00fa33a400980b500ba1d1c20e8b55114e288424c822b043a2c743c38b150a2a3884048c27b0d460ff45ae83e880fb1a1451287d5125d002e1a38023152210747418e19000e16946938c1300e20bbc1bb8caf07461f3c5a681270096380c6e383c319fa2a240058ce90e8e288410e8359193a08ec15c823d1c8214541f785790b32167c586836b02de0d441c6829b087a3a54195851b13f603d41cc81bf051e15dc03e8a87185208ac377864d163a083410c400b800e2a3c2d2868501e6204c0054007800e0c1c1a384330ad20fcc1df812c80831a1449f8641019e25bc0878466806b2c543188b1c800f1eac543813315120f445468a870266349c1e18c9d151e38646e380411c32304c1778a870dde30a402683bb0f9e04cc6938b4d078633f464e82671442371c1be8579195e113c5448a8f03ea046c58e82d506ee0e7c1ad8329107e33a45488a37004625cc49f88390cf2161420e8e831c062c5415c8e21047a04bc74a86ab000e06dc08481bf04b6200414787bb0f720c64326865d09fa0a6c1c68361006a0a0475487ad0122097c6d984d102ea219c061837b12ba109a003ca8f152216145438133151204bc74a8329107e28dc0fa893f0786349c67e8c1318521bbc64e826714423a0c20485531c82001a020c0c51d2a010472081b881d7035427e87c115761974453864c808324fc54488390cf2161454880230352169c52480f3008203ac0db8109037e0fb4313828f0fa2296421c84bb0546185c122824309260aac3ce81ea81d72a440798a490c8a19e449f85a71512008c18d8813068e13ac2048523014610e445d80eb030e0a9436b87d1066903161a3851b05c210fc00b83bf018904ce0e181c918260bbc54386ef185201341dd87cf068a0f0c67e813319d21d1c324825506d22dc41cf8347151e19e42c28023152210747418e19151a380c49f89b1089a10fc74a81f3049a13141478e41048e0d6413a87871c5a38bc3e083c707922354489896f04ba1ba40b2882d04fe01141c8424d868e04a401189b10872072454686f500462a1c0e48a8d151e19e449f89a10125091e6e3821c83e726c421c8a8f150e07245468679127e26841a38023152228dc37a8a89004604a40f98593107107ce5488a3700461d743ad87630c0221120e4c13303760ad44d88347148e07247018a8d03163a5464e8c1305de2a1c3778c29009a0eec3e78345078633f467487470c9209541b48b71073e15e46578a8900462a4420e8e831c32371c10e83591c8209d43c383af1c5a38bc3e08e2112322cec58a82651639072621c8a8f151a24fc5448a870cf2161454880230aa6150c51b8329152e028c11a81990c821cf456c824b0fb609b40bd82a30bde272c37d88dd0926000c1f58425013a1c9c19741b980462a4420e8e8318260bbc54386ef185201341dd87cf068a33f467487470c9209541b48b71073e380c2bc8caf089e2a2408d838904fa0d6403386ab151a0ae458e8515162a0a6c7108357006a)))) (q (q (ReplayFast.packedGroup 6 0x33f4674832d034a032c07140eb951a11ac07e85da81cf36cc2bc819b0ce1038e074814881c3087c25240d7807a07aa053c90d121e2dea03dc2b7075a01ec46c803d02d6029a047c569079901fe03f808e802700d4009405d87160e9402e80da81572a3400388af127e00d400980e101c6064a03ac29b015500d65478075009e00d45448a8d0d0a24fc32281a9000e22bc21881a701da2b1409088ed0bc901d65478a950f66035c0738a89000e17ec03a40e786822a3a06bc023000e2a545278291003a2a42051c01501ce01045448a8701462a343d787b107c21a4c07540a3802a039c5438693151220e402083b5151a24ec06b8433070627f42be880301d614641f0840f0c761f8405140d78082005454880e715122a1c06b8a8c81d7053452f40d790721a4c165838313fa14642ed40cf886620e402583130a61031e0288e210a2a0a6c357836b02de0d441c68201074902ae1ab87ad074203aa020ca8f00822a5454687b3033e00ac00a80e700822a545448a8d0f66067c549896d152211e4067890b068e031c5434041808200540738a89007a2a1c54783bf077a1c5405581cd0e9209ca055c041077e0ef438a8e03151a3904547841f150e0054349803d068e15e40558db301ce32bc5448d2715223a0c08985510b32167c58681cd03821d2428d8517193a043c5498e95083a371c3388071047611d45a68a5d04fa0d0c03386ab06d605bc1a8838d0536145406b895b086224fa089c041151a2a4452483bf077a2a3c20f8a87068e0054073807302262a243a481cc822708d439e892e81e70b443e18787162a145471086a301e5043e1618b5481e709ec5ae83fd06d603ca07fcb5d01fd036e1bf80da81ff0e343d6837f1d52036e140816e8083010454740c790722a543d9864f062e05342be81ab02760f5c548404181b62a340638041152a10cc0864041868e039c54487b311720b041798041004e15f441c8a86818f2a3406d8a87002e2a542c2801501ce2a240e687570e922cc41984017802a1a4c0738a8910722a4452483470f6622e424082c1018e26fc4b980410dc21ff416488150eae2364275817b046a1cf42f789c5002e0ce2079c38d01d70d440b740db95262a3400a80e715120d1c28d8a8701d61ecc45c86f901b503ae54a843f12ce073206ecd2705661f3c5a6827d1b8e297206dc7b30421024670c808480a70d1c364401792aa08c200ac347002a036c00b87b3151e039c5448a8d147a22e402082c105e60aec01e81bb14aa1efc2df8129097e02441588a91150e00c43ba83ab137e08d4254807b10ba1cf40bd85ef1352014c0a586fb02c218cc321858f02aa1b4c2b5409181b6005c0738a8905da024409e40db83762a4c00b87b3151e2a34248818b068e07bc54840d79c321e1c1d787c11576388445381f681a314b439e810a819f25f417540a9807a02b41868194802f2a542d28017068e213200bca95002e148c3df40179526039c5448a95002e2a1c41c8a8f0d2600f40dd82bb03da05ec54680cf1492034421c84330f7e02a4457895b01ae08d439e812b0bde1f6c48381bd028210c2054c0e7151e033c00b803d03760aec03d84a9152a2a1c54980d1151a07b40bd82a90f7e2a2418d88390d2629242c280a901ce2a3c54a8a8d019e005c5498a890f7e0c6c5248755030e0b4c39e892e81530354321893f0146107c0c3815b00a6185c237818d0556040404c82611412105405440d595122ac430281db156503462d289b0802f0d1c54a85a502522a341a380171526033c0738a8906362a543968749151e03541548a87107204742c9864301e624fc24980d1030e139206aca950b4a26c200bca950b4a10fc170851b002e0efc14640cf952a2a442d2837081930efc21440c387ea044a054c0a9112502e61c683a5083a3a5c3d640a7855e163a048c17b13dd021670182d10f86380c22d83ae80fb2a440bc82e50f15017e30b82aa80a30ecc0e883de80832a5445c84aa806b2a345478035152a28f40118007149e22bc32282b50b82239c07f87cd0f6e2a4417181b1158205e42fe4035800e2a3454788af127e2a245438679068e16940038129009a01042d28a8d0c8a001c0dd85bf0526213421c8034809b0ad40dd83a880830eac06d403585ae2a42013c43309d1007e2ca871502d1001e0138013003e2a1c0038a9500462a3451e8a8f0c8a014449f88b90cf20edc2b587b4804f007c01380331519009e011801f15122a1c41c87490c32001c54a83030cee0f445468a8f008224fc28084570eca00744aa88510e1e1de402f401f803e00d454386ef1852304c177804d077632741808367046e007c11182f104aa049c67e82f70786380c54681b30a420d1c3a285791b8e001c70c80271a4e039c5108ce906fa08741158373163a2c5471083af0e16021474189f708b23a540c08abd01aa09ec03e8e410d4502160038a95003e2a34013870b1c32371c7018a870dde30a460982ef009a0eec64e8301046e088c17883c319fa0bdc6938a21043a15e40738ce904562c7458a8e21075e0df41b38255024e0dcc33b8023083a06cc29083470e8a08f454788b9156a20fc01d879905d21b740ab82e702ca05cc245818103960b1c24180cf1d2a035406140358026039a013c521068e001c54a802305b22a3c45c8ab50e05007e5438a8f0cf2) (q (ReplayFast.packedGroup 6 0xb140d982f3068e14840258557093e05cc2a18057014a1594296878302090026543801700121d54547875305f201bc179804b151a24fc218895b005e03ac0188052805f16140518a93002e0bcc0048755151e1d4c17c8a8d127e10c420a8d27010633a43a48c9d10fa069403780cb169a0e3c12a81271b8e33f41a38e030212033c7418e41083a3a540258db30af21c5c01e87ab14ba154c08d84eb195e09f41698c29054e02841e58afd0e8e079c0174009819e3a0c5478083078633a400b8e4101462a4c0378973083a0bcc6938e95009633f40048a4f150e24e4023895b014e14cc17d8db306a628443dd80e50af204140cd8dc705de19c40d280cb169a29745468e030aea0a8413e8caf00e20d2c3a3806714421aac3e18b1500a2145407f86a30d1e273c02f8565193a2bf40354009950e2a3c00b806f05e6029c064853301d6005c54780a315260bcc05380c90a661eec6e3806f12e6285c50880e505f633f40678e8301060f0c6748e41083a349c74a804b1b66039c2bc80d90a862a34701849f00be32bc64e81f910fa032c5a68a5d04fa00241cb8afd050a1d1c510802f137500261a38a8f1072029c29987bb0dca0bec546805f007a127c1668009127e14b40bd873d03d6042c06a84f081b30d1c00b8a8f05e603242998a110106036c54680a501b1036e00b8a8f01462a4c17985331422020c16682fb0192033c03788a11162093c0bd826d04fe002454640d9927e122429640a5873a0e5c052405f907200cc3bb876b0ede017c32f4009951e24fc1a38a8f05f600244b9843112aa14b439e85ef16e5033e5478083002e01bc179804b086615a418986f7151a25b41a38a37150e033c05382fb059a03ac05688b500320e74199852d0da61cf4239808b1161032650e853280fb004c162807c80df01bc548804b068e009a037ca870212161454884330026005c179804b0ad21e345478a8d12da0ef41df8083037e07140a98a8902be01bc40282cd0c3e092c50887bb128607840da86d30911013613f8932802f012c00b804c817b02f406440a3809604ba041c0a3006901862468060805f36cc7018a8d1b8e1f0c1208b1500ce0144355851505360e3406d8ea9041e1eb200bca8d150e19cc547804b05320d1c0138a8707622a4c14e8007002e036420a8585000e0d1c02585bf0ee600c42a98543010600bc1a6862d070e23441f840d9951e2a1c45c86668107001c23780990105034e1828a9481a3028c17e405d8d5e0172061ca930a5e078c03d858106561822053c7b9062d00be0df802e814b109416280d300ad01260f58a2b009101ee28d830e80ef0f2c64e823e80cb1a2c1af402d952205e4167878a805314842214021951a28dc44c4005951a00140038673150d00562b3856301f9001654380050b4a06ec1a383b1152600845468005151e088c5448597056a06ec3498347005200540ef87890f5200f43a0811301b2056457e831f072e24fc471802d0e7a042a014c0050b4a088c5448597056a06ec6628cc30f4e1e845468021002a077c0148347097a05f42958a37009a08b4119853f0a920b742ad805505be015c2c2828f00f609fc4688349080a24ac05789af05e900a65438a8f0d26166c4aa895d080100160148a8d000a00845478a95037628dc28085c3152610e428d80768053088c544859703760ad43a08a9080432a3c5468591117222bc20f8a950b0a2a54572804d0662159c6628cc3046608b407e853f0a920b7426a80c3030900161118a890b2e06ec54682b5007a0d1c3a081fd1522029c1118a890b2e06ec15a8741068e00f400a8a8d0a7e15240688005151e088c544859703760d1c15a858b151a08b46628cc3046600841cb855900ca12f40148a950b4a12ec20f80a506c608d43df40a58a5a234405780a50a3e295a052c407080a162c49589af05e901961cb8a8f080e10140f281bb056a1d04548834700ca2a542d2804d014a219c08584a315ca0612052c52d11a21cf4052810b115e128c57280fd07e1034657e811b152a044c06c84bd00ad029e549818b152a0f5c51b86cd01a2029c36d873b0aca1cf457e85ef026a1f6a053ca8d068e1b341118a890b2e06ec15a8741152228dc1eb803d03fa029c1118a890b2e06ec15a874115222a3451b8347198a330c010839700ca1562053c0a715f9034654683470d9a088c544859703760ad43a08a91146e0f5c01e81fd0f121ea40f280a702b22bf41cb8064814f2a444328ad70bdd01963668adb01a100161118a890b2e06ec1a382b50e822a4401e81fd0b162a346628cc300ca00842b285590206088c54485970376162c1a38065007a0e5c1ba8a8d056a1d04548856510ce331466180210ab20014116823307ba1694547893f0b7e00c409082231512165c0dd8a8f151a0ad43a08a9110ce162c25e8a430976107c54786850c82166c2f28145014d048608588af09460a9c57280fc82072a544b98a370d9a1b6c56d40a7814e073a032c2231512165c0dd82b50e8214ac01e8015151a229c57e808902362a542d2811301b212f425d806502062694238411b952225cc51b80d8822710e42df400993f2002207ec40b09f500ee2e1858b007502de7018a8d04e202da076ca910df60a1c10584f681c32a4c21f80e081b30a8c0fe407f952201fc0bb847c8157036405540e38786) (ReplayFast.packedGroup 6 0x33f47208a871072045c46d84990d46019c61480630e8e1924042805480d30c7c135826d04fe09a4137800707ba145c28f80fd135e058c060813080b70d1c195851b00f6238c20881e51095015628a811a80a316141f58347000e10944684043868e00c402a806d00a22a3c018805500da107c1418c29009e010a028ca8f010633a40108a931b8e001c5468585098a041403e8439054232bc0fc80cb19fa0f0c1ca8a87185220e403187470c9209540938051144200146938259079606ec05e80ab0fd2327402c874904121d9c1554051951e020c6748caf03f2032c1e18cfd151a30a403187470c922a1c00382c5089610e4549802110ce380c7418e191c8208740a28067021614543c380511c5a38bc3e082db1226246401e80690a46136c049805a80d32a3c04180070f7e01cc693808708a607a41e588db03223272021ca8f077e0ef438a80df19fa020c67483c3072a0cb40d28a8d00c61f3c3a3864904aa049c6e38e031d06001c70c8e41195e020467e8a8f010633a41e18395065a069454680630f9e1d1c3248255024e00845498a8710720ef41df8dc71c063a0c0038e191c821d244f5861900861264033810b0a2a1e1c10e8a211a4e096409684390a8211bc03480ed0165020664e83cb000a08740a28067021614543c383dd00e600f428f810e808738b4416841b0792010c3c781da80db10fc28d834709e101566148b0d0e162a1c6578a8f0b4a349c0418ce905de06940658b4d19fa0f0c1ca8255151a0154031813b073e380c0188e831c3239046e3821d028a019c085851500a21e1c16d84530796327419f4063814203340744055951e2a3449d858506562a1c03183bf013201540d088610266048c446889d00d9018e0188a8f151a03d42d2893b150e146c1958b0d0042219c2d6808f000200441de850301b612f403188bb0222020420a81330d1a227408a408186ba0e4a031ca8f01062a3428d802110ce001c2cd828312121e0c031807b0101023e07a85ad0a362c340e04089887a12b405c811280db2a3c0418a8d12762a1c28d832b0b4a008443385850062001c25e853d00da166c14188e312121fac031807b016202060f4815680db2a3445b88bb15160442018c007151e020c54380e501121d241668a6d011e03fc2cc859f00622a3c07d8d27010633a4614832d034a2a34072803301421f3c5a68caf150e1a4c3a48e03115a1dac0bc883901fe16642cf881b101a165c2198021093a15a470c8e41127604ec6e3806d005610dc05a821d05560d1c2188283028a13cc4ae8e9502da03e40a44031860e0d1c01880ad010209bc04b40e5886615a40a683bd01c905365478083000e023c095821480432a3c0418a9100260534047843300410536548814f15122a1c0a6414f951a00ca0a6c33f01fd01460288a8c82930b6c00540f9985208ac1e58819193901860a482c5010e0f3407c857f0ae2013428f8060829710540a54137882a04dc23f414b8656010a044c08913e9052617e82528283050438d81ad040a081c539414785aa0902090c089024105161ac89df068505060b985d2827b004c36f8a90823f3a0c28a823d02173a545498a911d06107408f4021858a2a44010810b077a0852079c7c3162a388435186a116ba03cc35781d307aa044a09dccfd042d04e63a38004826f0e7448e40bf884a02fc371413592b62a1a099ca8f082a22a423b400594422dc46938005164104c62028166809b0d1c0264097807a119404b8156825f0db4236810282570b140b58924824309b4124411f8d560ee4089411b87de10f41c6811281530e5c0544035806a020c0cf410d823604341c241138236044c1c0404180820d92004c00904e901fe03f8012814f029c54a411d823a2a22068c5690cf62a5201ac0d1006901b603681268237046c0b74041808200d208dc37900120d42012c025152901d60048074818f002406340f3801203ca005c0090015044e004836a821b00241ab410b8012043202ac00900a904160048330813f027c54a4103820a2a5207fc00906e103ee00483c081f30ab454a40eb801208e2072c0090b0d036e00485aa81b309e454a40d580120a5a067c5b5152903264ea8a948157002435440a592862a52051c699152901f6004821280df260454a406b94162a5202fc7bb1529017645c8a9480af25cc54a405393062a52025c7b91529012641c8a86808f2a543dd88c1076d00de01985ec80631c544114025803a2a3c548800912e60bcc45c836f0a020af43fc87ef0fea293401985d1006205440128a8680632a245268a9112e6002415e8a370e1e0c4422088df10be0f9430b8a86805f00dc0248871064a1c52013c26101f60cda012c14f0e9500865488569086605c40db807c802f04243a4874080132a3c04183c319d2005c72080a3152601bc4b9841d05e6349c74a804b0012304c00382ef068e15e452788c5034a2a3470180ab004228dc49f811f0ce615d441b82a100e233f40658dc712a62564615891f151232bc0368747169a19c46d98b7b14420b443e18343162a014428a827b0d5600945448a93000e293c4b98b73067617aa012c025151a2a3c49f833a804b17ac4e580f90a1206640128a7d139e1a3c35180ff16ba3a0c02e80270f2e068c0ce4009951a00245448a8f00960d1c184802f0062063a017c0830066))) (q (q (ReplayFast.packedGroup 6 0x41c43680330d262a1a019c0070046007c54680290066146c0108a89024a008c00f8053008626cc4d6803510722a1a01ac007151a00a4010804f081a17d4077831d0016177a019c033001610c420a851b00f616c2019c51b085a008c54680290026060c2578327094e162c026822713c1008e546803500550086003802115221b7c0198a8c8043001c5438693151a00a401083470a4200dc3858023087201b40b9803b026d008e0038029150e008c00c8031006e1c2c21c803d02e600ec2ed84648047008c09e8347036601d4546402380662a3200fc253000d004e00381e9010e007c0a940078026001c011805f151900960018a89004a0f42023c003008d020e001812e8103000c01240538006014a01dc003007501f600180a680f3000c0624075800607ba039c003013d01be001825080db000c081406b80060dba034c00307c9018e001822080bf000c473405d80060eda02dc00301b1016600180ce80af000c06440558006247c54a405180060292027c0030145013600185008097000c26440458006034a021c00300dd00e6001806a8063000c02f402980060172013c00300ad0086001854c8033000c025401585fa000e001804f1511000e5468a8f150e1a4c00188af12b624fc21840059b8e0012005c1e512760cca004c73d15e900166d9829480072a3c0018693150d000e0278a8f010633a465781f90196010c001800b068e36cc7018a8d078633f40188e83150e30a441c80630e8e04ec32480051a4e0f2c2d2818b193a2a4c30c8129023a106c0cd83d91c321264010818b1526107474a85791c8200243c384b104f9002e5478083151a0f0c67e8ce90e9232740278caf1852018c1e5813880072a3c02183470af236cc0418e03151a33f40188e831c3233a47208dc701ce1f0c0018749021232740278caf1852018c07183cb0e8e05fc16880b7028e145403381fb0215000e0218579151e020c6d98dc70f86039c5468585078633f40188e8319d239040058003002a00a465781f901962a1c61480630e8e19240bf81470122019c28a810b073a01241a3832b0a36052c0e383e304c500560018a8f0106161400580491c32010c2bc8e031b66371c3e18b151c42001c0738a8d078633f40188e83004233a47208a8718520b341968063032e1d1c324817f028e02440338515002a10741f78019150e01241a38e2d157a20b430a8263013a02641e780f70066050200cc6a3087a0e3408640158042390474b81dd0a5e078c14d8079031a12b455e840d0d46185405d807480072a3c04180491c32010c2bc8e031b66371c3e18b1501ce2a341e18cfd00623a0c6748e4100a2148c54780830b0a002c0248e19008615e47018db31b8e1f0c58a8e2101ce0d1c54683c319fa00c4741802119d2390420e8b2f13f200540018019003600a40268caf150e30a402c804503f2215c03180cb0e8e19240bf81470122019c28a810b07de10fc0a589ad02260f8c1c68261087a062435180d50642106c2d2814302310056010841d1c32010c2bc8a8f0106380c6d98dc70f862c5471080e7151a0f0c67e80311d0633a472080270f0232bc0fc80cb150e30a430a80630029009e5978021083a148c0058e19008615e47018db31b8e1f0c58a8e2101ce0d1c0188e8300720ba47418dc71c322a3c0418e030f862c547108021083a2cbc01c8a8d0b0a0f0c67e8ce91c8230a41968063034a1f3c3a3864902fe051c04880670a2a042c1f781d509a6044c046838d087a1a8c55e882d0306009a028ca931d2e077429781e3195e01e461481f900c6032c3a3864902fe0b440a3809100ce14540288a870656148c1a380311d0638640108e41073a052c0e38101018d014655e80f280732a3c04185850092380c54683c319fa38646748e41082a0f8c2598c290e6a0cb403183ff034a1f3c00ac747105a192424c86a300ce024402a400b80860d1c00383dd0b0a09b4137826904d609fc0058523009a016400a8a8f010609ac13680430016148c026805904fe09a413785791c0636cc6e387c3162a001c073834707ba2a342c283c319fa00c47418e19004233a47208039005200fc6578a87185207e441c82cd00c6032c3a3864902fe0b440a3809100ce1454085843f00f6052c02d80fd0202128c1aa85c70736031c07585a5100212f439e8e97074e075c0f54015884a0c7c1748a45073203f40708a8707362cbc057853503fe08cc42b400b84d6010c136826904de0d1c00383dd0016016402685170a3e24ac07e8b03084a00e4232400b808636cc6e387c3000e039c54783470af2020c1ee8a8d078633f40188e8319d2390400583e304ae1054614813f065a018c0d287cf0e8e19240bf81470122019c28a810b0a3601ec05f400b951e09ac021826d04fe0d1c54680311d06005420f8051151e107c135804304da09fc134826f0af2380c6d98dc70f862c5400380e7068e0f745468021007201a420e805b1d2a002c28b851f12561192005c029195e0ef41df83470af2380c5468e191c8201340228a87185211bc41c828d022e037446d8145001501a6549843f0656146c191804504ed0146212831f00d224fc471401584d2371c07383471b661614010810500a201b420e8a93018612dc00a406d951e020c6748029195e07e4065826b1c3215e47018dc70f862c547108a8d0786) (ReplayFast.packedGroup 4 0xe006815302ba021c1e680510afe034405480d7084a08bc01f800300c1003609580068017001c006800e8013001c0158a93151a00840198087001e001c019802b1526014c021890b0872008c00f8009001600f4008800700460024546834700260c2c4e18035150d0046232813500d9003e0078011042a0094543400b8332242c54680291276166c028807300ae23ac1014009800e2a34014802b1526014c021890b068e008c00f8009082a10c44e1800b0616004a004c02b1526009c21c8023003e00b4003801d004600cc0438a8d00562a4c0218347004e10e400f8179058a0084544801b005e002c3a48037000e00ac5498a8d005212f4068808b00ae002201bc42b0e7a00dc01c861f150d00b656e802d00fe00746938e19151a00ac54980530086242c0138e850046380c74a8dc71c8200846578ce903f212f4023805119fa032c6d980e700e22d3409d8a87185201e403b402d800e2a34014802b1526014c021890b068e009c21c800b02ae02b4016805501a100ce0038a8d005200ac54980530086242c011801f02f20b140108a8910f615fc25e80d104d6011c022800b00a21c642ef80a901de109454388390556133c00e876b115900ae019802a806f001c0bc82c5005221ec090800b011500d65468029126100ce1a3851b085a)) (q (ReplayFast.packedGroup 3 0x19c004851b0656020c1cb839d09a6000c693813b0f8e024471085150112010403b4009802a0f0c67481f9019633f417f87470c923864549811f012202dc51083cb1a4e020464e4003853e2132000c00700562a4c0118a8d0052008454480090006000421a800b1276015c02e8aa500c6012c02d887b0b16025404d8199003a0a0c1f3809d00ca2a1a005c007000610d41a780010012008c0158a93003e05e41628a8d0052008454480ad002e0c2c02c89c315ea01a40ab869b003a01242ef880101e208a43b580d680072a1c003802300562a4c5468021001600a40bc82c515121a4c1a3801d00fa000c54680210049) (ReplayFast.packedGroup 2 0xa8f00060004548802115122a34035806f152610e428d8347150e259c30f886c80072a345438673000e380c5438693003200c402885791b8e039c01e8db3068e00547208021195e33a40fc80cb078633f40008e8315222a2470c8c2905fe1d1c3248005028a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400000040000840000020000000000018000490a00000a4200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400000040000840000020000000000018000490a00000a4200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400000040000840000020000000000018000490a00000a4200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 50, 53, 55, 77, 79, 84, 87, 90, 107, 108, 157, 182, 187, 206, 234, 250] 0x4000400000040000840000020000000000018000490a00000a4200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j9.mp hpred)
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

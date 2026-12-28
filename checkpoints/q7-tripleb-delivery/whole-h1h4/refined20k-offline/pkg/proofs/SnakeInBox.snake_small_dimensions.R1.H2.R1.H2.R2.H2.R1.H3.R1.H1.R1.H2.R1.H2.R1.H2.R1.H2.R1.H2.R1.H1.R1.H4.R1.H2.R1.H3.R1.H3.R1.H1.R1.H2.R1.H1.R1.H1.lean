import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111c5)) (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x10d1a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da394718c5)) (.fork (leaf 0x10e195) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1121dd)) (.fork (leaf 0x11018f) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1ac32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x110197) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x16626c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc4581300)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431823) (leaf 0x122814))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6985b)) (.fork (leaf 0x15623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1722d44a835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11518d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc4b837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb7d68236)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1422741081d)) (.fork (leaf 0x17a2d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15229c52889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3446784f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11d88a)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45588d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb5d64234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3945a8a5)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc658523e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c63847)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x19623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c6785f)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x102a03) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc2d7e23c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x5602c)) (.fork (leaf 0x1da2f45688d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb9d6c236)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x18622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2cc51833) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0x121892))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x110a1f)) (.fork (leaf 0x1111a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1b235c6a8d3)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446784f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbdd742e6)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e470881)) (.fork (leaf 0x10f1ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x115197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb4d62234)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f636c5d89b)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11f80e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11e80c)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xee1a433847) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda19426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1161a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x12622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120810)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f63746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10e18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc53837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17a2ec568ab)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043f879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc758723e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232463889)) (.fork (leaf 0xd619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6985b)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0x104147) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc78881)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021f43a86d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc357f2fc)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10e1dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbbd702de)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcad8e240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842f821) (leaf 0x121812))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x15224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10d1b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10ea1b)) (.fork (leaf 0x1101a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x115195) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be36c678cb)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3182b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x11218f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f470881)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x114197) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc4d82302)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2e45a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45a899) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1822c456831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62744d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc157b2f4)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1a433863) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11718d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462855)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8569236)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c64859)) (.fork (leaf 0x20220430841) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x114a27)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xce595242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2844f88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc52835) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d234464889)) (.fork (leaf 0xea19431825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x20238460881)) (.fork (leaf 0x17a2b4558a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6565234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043f87d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc6d8623e)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19231c62889)) (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x19626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x101147) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7e881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d44c839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f23c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de344678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5702e)) (.fork (leaf 0x1da2b44682d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba56d236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0x14624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xca58d240)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4d897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722d459835) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1131a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11d80a)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d232462889)) (.fork (leaf 0x1c61cc35863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2dc59837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e460881)) (.fork (leaf 0x1161ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb5563234)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1da394568a5)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3785f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11f88e)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe618c29833) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de37c6788f)) (.fork (leaf 0xda1ac3284d) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11e88c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1181cb)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4c821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb956b236)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0x14622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x120890)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x103145) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc05792f0)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10f18d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x85)) (.fork (leaf 0x1da2b45588d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758730c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232463889)) (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1762b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10d197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16625c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1101b9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc3d802fe)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6584f)) (.fork (leaf 0xde1b435863) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e899) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10f1dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1942a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbc5712e0)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0x10416f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcb58f240)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2af21d7c8e3075d0f261ed83c307770df41bf822a876b0e3c46283af91ce08da1d5c60315690e96206842714960e92029cabd158a127c0298264874f2cb438c43a58ff6274c4cf439790f621fc119439587b62ad21c7cac1118206a4462437186ea0dc4115438d80f603ba1c3c37b06f208aa1c2c35706ba08d21c1cf531ec50bbe1778dba86ab0bbc6dc435185de36da1a3c2ef1b690cee1778db285270a4c667433585263332199c29319950cc61498cc8865f0a4c66342b5856a3302196c2b5197d0cae15a8cbc86530ad465d4327856a32e2166c2cd19450c961668ca086470b3464f4321859a327218fc2cd19350c760058c9286370b9461d431985ca30e2189c2e5186d0c3e1728c34861b0b4460c42db85b63022185c2db180d0b7e16f8bfa85d30b7c5fc42b797d60ba415b8bdc860b0ba45ec4303956614fa17fcaaf0a550bf6557852885f320544e042f787a60f0a179c6390c762b42178c24f0ae2221c2b242ef9b5e00046d842e7839a2aea170c07b00e1011619e804506890b6655c86c516a21b0a16acc11182602262bd808915810b3664b825519310ad665a8cb702d72aec0b5867d15790a9e6528b0f194d0a566688cd3033b067455d42939986096466240e59906320462a8b0918ad002e0058c7d18d5002e17780e505ca30f41718c2f05c2307c16d8c0f054e0a5415a82cd05aa0a4c0058f611ebe2e7a005c00b17590a4e1498bba85ab0b545e242cd859a2f4a15ac2b517c50a5614a8bf2854f0b6460040e585ca0b8c16882db05be31446298c41187630ac6168c23183630245fd82e7056e0a9c5ed8bdd17ae2f2c0728bc885cf2fac5f382e685df0b9417182d118ce31a462a8c5705da313461d8c2d183230445798c1285db315c62a8c3f16023102174c2e9178e090c5e442e9854e2f2a173c611156d0b96618825718650b8e16882e118390b4617182e505a20adc1538bed17de2f9c5ed8bdd17ae2f2c0718bc885cb0b7c5fe42e385b6302a170c2e105be0b645ff42e185b6303216fcbf500062fda16dcc03049e301216cc29505a22fc214ac2b5052a2f8215ac2cd056a2f42166c2d5059a2f0a16ac2d505b23d7c7ae8b9c85b3002c5d542d585262ee2168c295056e2f7a14ac2b5052a2f3a15ac2cd056a2f02166c2cd05a23d747ad8b9a85a3002c5d442cd85262eda15bc295054e2f3214ac2b5052a2efa15ac2b5056e3d6c7ac8b98856f002c5d342b585262ed2153c295177a0a9c15a8f571eaa2e5215ac00b17450a9e1498bb0852b0a541538f591eae2e5a153c00b17490a565d9829395622eba005caad174100260048b4f00150a260048b4d001509c60048b4b0015099e0048b490015096e0048b3f0015001e0048b31001500160028ae1000d09660028adf000d095e0028add000d000e0028adb000d00060008ad9000509560008ad70005093e0008ad50005090e0008ad3000508de5598aaf159908d65588aad159508ce5578ab3159108ae5568ab1158d089e54b800a84472a5400542219526002a10fca7100150876537800a843729b4005420394d6002a100c9f9001507c64fa800a838f25ac00541c392d2002a0dfc82d000d06de4158006836b20a400341a9904a001a0d3c823000d06464108006831b207c003417f903a001a0bec81b000d05ee3f8800282f31fbc00141778fda000a0bac7eb000505ce3f3800282e31f84005416f8fbe002a0b6c7dd0015059e3ed800a82bf1f6400541598d32001a0a8c697000d053634a800682971a4400341498d1a001a09cc68b000d04de3448006826b196400141338caa000a098c653000504be3288002825b193c001412b8b72001a094c5b7000d049e2da8006824b16cc00341238b62001a090c5af000d047e2d68006823b16ac003411b8b52001a08cc55f0005045e2ad8002822b156400141138aae001a088c555000d043e2a98006821b1544003410b8a9e001a084c54d000d041e2a58006820b152400341038a8e001a080c545000d03fe28e800281fb146400140fb8a2e000a073c51300050396287800281c7143400140e1800e142c00240df800e142400240dd800e141c00240db800e141400240d9800e140c00240d7800e140400240d1800613f400040cb800613ec00040c9800613e400040c7800613dc00040c5800613d400040c3801213cc00540c1801213c400540b3801213bc00540b1801213b400540af801213ac00540ad89ca0022055c4e30011029e26e8008814b135c00440a389aa0022050c4d30011027e2028008813b100c004409b8802002204cc3ff0011025e1938004812b0c94002409386460012048c2f10001023e177800081170ba4004408185ca002203ac2e3001101be0bd800480db05dc002406b82ea0012034c16f0009019e0b6800480cb029c0024063814a0012030c0a30009017e050800480bb027c002405b813a001202cc0990009015e04a800480ab01b4000405380d60002028c0690001013e03380008097018c002404980c20012022c05d0009010602d80048053015c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbd2301c8c51581180612d896c8bff09540a7439b87362b021cec39d15810e861d08ac0880f096c203439f873e2b022fcc2590d3517d6127807081db03b455a40ef81de2ad2078c0f1156903d607a8ab48057090c015418184b206020e7c1cf157517c60d88ab88bd706cc55c444d889a2b0a223c447158511262248ac28bd3095432d426984d22af2135c26b15790bae00382ea84db09b455e444f889e2b0a2f3c6bd157117963628ab88ba31afc55c45bd85122a32004c009153116e63cd8abe8943128456242a5854a2afa2dbc621156d16d612785648b67189455b45b18c362ada2d7c623156d16b630e8ab68b571e7455f45a98c3e2ada274c797157d0c8e3c98abe8627002427442df86460c4c6458c8d01ca0b7c1898c8b1902320c3188ab685bf2ad46358c7118b60b7c2d3cc3f017e3102189c31318d5169673784f31ce106be0d78ab88b472ad43d4857907e9168636b83ae8b3f2aec0cb816305cd167655d816103b2075a208c4110455156e2ad8be886270c4c63a45538aa63c9a2cdc5531e490a5614a8c148a9f153c61245999c3a0d7c70f45839aae1d346ac45819cde23a47384093867a024c19f457f800a08d22becd950432364a2bdcd651ace355c6ac8d4b165e350a2b1c737157915861e08aff0795157e2ee87928abb1e9c3ca453d868a2b941a0451f8a7a2ada241c471088907560ea8aba87df23944708ad0863b0fbc56240f7956a03dc57280f2861b2af4139826c85db0fb41e542e5957e063c15682a485a711dc0c48450843308643e68ab684332afc1698abd0fa22ada10bc219042e08aa171c5970c350b562418ac485a3063c14f42cd82ba092a15ac3ad11d22b02153c2430a3d05760ae866f15710a4e55e86790e8e1cea069c887110608ca005c2a70aba0a4c15a82db19660b3418682d500160b4417182e519263254176831d188230fc6418c811822304c06985e915690c7660c8c2d063a31046418c230c0e2ada18ecc3b185230e46278c6318d631e216ac2d518920c740728c5e861b0c74072830d18c631ec0058c948abb064c66e42a799e233bc2ae8cdf054e33822aec2db195e0cb419a83258326336a16dc3250aba0c4c63d82db061a31922aecc91062631d4635431385b6318462f82ed05bf0adc62242db856e0b5462542b7862615742af82db05be156c15b455f852a305a2aec54f184d156e55b8be50a7a2f9a2accda1000e368a2abcddb000a37722aacab71d3e2574750446788ce3bdc4f58ef888cf2ae477b84671df1154e79184b91e410c6e7a182891e890c667a580091e990c3616a8c4f0636153c1718c2a85ab0c6416a829506190b562a78c28852b304416a8ab5010e304a0c9ccd10326334414a8abf0d42334a0c9cab919a6064c56145519b9a205c6e7426584ca2af22a7cc21097e308a2a6cc8119061924321823683a3385c7158e2d1c3a387c7088b391c11073629185fa80d32aec0e6806903a1152e11b82570469152629286c68a8f12e4253454390d2150a2a2c5730e3113c655a83dd07a613c41fa454390de08da0d3c1b7034e267a29fc60907e914c60b584bf0e6a0992296c5bd0b7e08ca295c9a116f6268a294c8bf158114761b78365046900e601c836f067d09be1378abc8947128c562451b9572063c22f81b08a331b0455c419d833a1a8455f44b989722b1228bcab70c3e142428ac62b046d0d8e139827504f208d41b08363159d07ee0fc81fb0455144e229845b159d144640a88dc8a1f180455a436388a60d8c1a240b983f601c205ac0b5017208aa286c425084608aa285cac1118a2dec4634509956e187c08d861a8a0f230456044c791ba131c469450584ee08d2281c08501dd1406322864715a113fe4ea89d1139e274c11b863f0c822b4227ecedd13ae3b7a0e1c17103862b42125c24715de092a141cd570506356227dc56f0bf513e636a86d115a113de36986d915a113d63d6879489e723e4479823688f32aec1fe847903a72c4c0e944f18aea2b02277cd0d1a4513b66ab827b1ab113ae5a9862489cf23745ad88d689cb232456044e3822e04bc11944e19586106423884d489bb23745ae88da853f0a7c55f44db8c5a1b2c3f144d9938a2dfc4e4441d8262107226bc6630cb513562228ac289a73c2c1338f0c899f198c11944c7823e06fa213cabf059e109a262cedd1dbe277c4f0823688371eb420d44c1929e100225fc599156d12ee7208e56893b3aac12d8eac891f3cb4247449b8832127a24ccb3d094912563a08abc892710342504175902205d44e3443388663cda247c4331e6912364e889cf15a1121e2e185fc8907129c593849e85432afc1508b250539120655a87ad0b8217f223fcab90d82052c35f447d8b7a1592239c669046d11a625b81fd0945116625b84a288972aec23b83fa88732054469443591ea2b42219cf3104e23cca218cab70c362d7c30e442f956a1eb42e085fa8853252c46d4427957e084414e441d825a1afa0ebc1d71575106e55f87bf040a0a7a209c129046d06fe0df823684fb355c13e8d58876b0ed4560429d853a2afa205cabb02d211c4173418d91a6063446c4405957a058413744039026234a200c8db170223621ffc21515790ff64f883fb83a22aea1fcc7530da61f8a1fbc85f16fe218a1fac5ff15690fce20c83ef8996127a1e7c4cd14ce) (ReplayFast.packedGroup 6 0x12dc250473d8e7a2b0a3a2c5930b691d0655a85790f7617ea39fcac30336135239ec19b0e7711dc26a473990ea21c45684737956a18a42b983f489e3117c55c866d13d6268a24ac49515790e561ca83db0c5213c2395c0b7017608aa391c9f108910c263fe830915811c86495893309191c7e4f8847710b514063fc85008e3b268c3628109021e179a38ac45f00760cf2135c269162609aa319c6790c651c2e0ec836e8e1327c4224420384062b420a3c147028a2b3a383cac5097207f4251470586462db43094703956a137c362852505451c06568848d13ce268237fc7c30f96123237ec5090b52044436246fb859e0aa237cc4e115751bde34f869d0465140e01785028307054c0c185fe8de7047409385b68ddb1a7426b46eb956a15d431483f48dcf177455a892f0aea18a43d683f48dc319ac11b46d992e225cc11946d58336062455c87a7033a16aa364c457082112562c58749092a2dac31146b992e21ae2363c20d029d1b164e989d5046d1b0e0cd81891572067427a46c181122ad235fc219059e184a0e9cabb03a60fea35ec4b715891aee05d86928d731fdc2804411888e2c7c227440f881e1042281cab5057a140a35ac2cb05ba2b3a354c2fb05e9061e01780bb030e00aa353cac5096e082c25146a1958212dc03e839888d311a4562469b8c221e7c10886998f8e2af2109c215042608aa34bc1630bfd1086210841f04551a560ec81dd0469118e183846306791a4e018819f00551a462ea85b48d1f24c41f38ac08d1b392c72f46839c4638e2323cdf91c1915666fc8e128aaf15642ab46439aba35ca320cd5d1af118fe1978d468c7734c46a345fd9a623532193c3271a45064e0c98cfe8afb339467f455d832633e22a8cce519f10cee19486431c490ca6185857d1c1d0c2e2a8830b06520cec6e245518aa237ea185c55b061619046c5455b8aa618fc6ba45538a9e18ec6af454f865e17f46a4432f865e156c699432f864e153c6924327863e0cbc687431f83260c9c67d42e1849e004c1c382e083270c7c0c98ce68a97066c55f81890342157455c44db8f72001c26d43f98f6a001c1fc436f86de21b443b83650a9514ce3eb85328a832a143af44d3950a1a0a1c1ca850a810ade15b864685d30adc63882e909a6322218fc2b7063e0e0c639446788ce154a2aac5550aa51a2e76d8ee68d133b6477346879d823b3a342cec11d991a0674783508cff39b4740467d9cd63a0233ace6d1cfd19ce7358e7e8ce3390472c466f9c86395a32dce191c5d196670d8e2e8caf386c718465586663812177cd7f05dd194e6c082ee8ca335546b4464f9aa635a2326cd551ad5192e6958d3c8017002c68d464980163462323cc71063d0ade32382b7188d191e6218c5c86333cec18c43359e720c62196cf3b1e7d0c9679c8f3e85b70b6c681430585b63402005c2db0016341216fc30519d10b6e3238325066a0cb416f82db1961191e1828cec8c8b0c1467543199e7a0c62219cf2f0865154e78e85528b373c642cd44679dea119a2aacef308cd0d56777835486a33a741a843479d360d1a24ece99093a1554752449d893a3ac2321ce0b0afb15446fb43339b960cca198cdc906610cae6e3832a8aaf370c1944551867615f42ab8dc10aa237422abc5571bbd15f66f48dea85df364417743219b1e0c82187cd8d061d15666c4830a8677190419d85591b0e15f46cb45598ab23692320cd710c7f356c31dcd450bfb34bc2adcd210a9f342c197ccf7064f064c671431f990e0ba20c9c4d303260cbc1938ca9190a0c7a0c9c19319a9134e63783839886316214acbd705290c6e5ea829486330e0c18c831b1e910c6618c8f5087070e0c269831b1e8d134e18c8f4e88cf134c78484671dfd134e2698f1286ab0d5478384671df90d562698f1086a30d442aa8ea886a3127475a4347868e15547534347893a3aca199c333068e15446ec43478aae379a199cde91be50cc619883330aa2375a199c5571bc90cc66f48df086570cac19885511ba90cc62ab8de2865737a46f7432986520cac2a88dd28657155c6f043299bd237b2177c2ef065215f46cf43298ab236b2190c355064215f46ce43218ab236aa187c351061e15f46cd430f8ab236a2185c347061615f46cc430b8ab2369a182c30506660b7c656832a860b064c66c42e985d20cc4194832119550ba60c98cd6852b0c3c2a7829506160ba4182855a8a4f149c01e8ab48ad73c044f88f028acb3a541ee8e9286c709dc1b142b3855e0ab415981cd157113362668510829f09540cb8163029d1406000883110221fca27fc24f0ad61592038c24f00f201c227dc3db09e1135e12a84d68173093c05c44df939e274428084fe893f2ad42e384fa88fb093c23e43ff958a298c53083ff093d0fce1f98ac4888b111456142f18bc61b9417842a3956a17f45ab83aa85132afc14f8b1d054506ce1ec828908b6137a0d8cab903622c340d944a5894a2b1220ec41d157102a612b80a88c7312945624635893e2b12253c4a7158918ce39f8abc8c4b1cec55e46238e7a2af2310c7391579187e3638ab887330e64560461d80021fca133c26713f909c61388a728c37001441746198512137a079c0f3156917ee2fd8ab48c2f17f455a46138f322afa308c795157d16ee12b85ba8c1f230c560460782d62acc33f42f58002))) (q (ReplayFast.packedGroup 6 0x9ac55e406180be0194124405b80b601841244977956a0fd45a8850e8b43341c68487e70b4125be37886ef046525b60a8823684ef12fc2cb8276876739bc1d98e70827f008400f813f156a21f455b496b8f8e2ada4b4ca470b79259e2748b750c210db670e836d1c3d259670f83691c39258e70e8b391c3d24e655d819b1271258655b89530b61174e4978926817f02fc2e98c4101ca31aa05fcab5017e31043c945c98b9215b436f894881e703cc55a495f812e08d24aecabd1a82160c40fcd4b1ac11e5e45d87968507207c560427d850609f4567450584ea141213bc0a904ee2af24aac373096e12a2281cab507ae2ad405d8502894b2b1426581fd0949254655e88270fa6104a4a6c889111a08ca4a4c88d0b2a16d24a3c37905f60c5205ac1a5001a00c405a457b9ace15ec6a08d4a928b1b144e440b5845602d401549438a460a9a3f6c7ed0ea208da4a0c68f06851d5e6ab87571ab124fe1a08b33067d24f673d8ee31d163b541a3893b91763b2249cc47705cd24c6599839c924b15d411b49238f861c8248bc94b11a5243e56083a115e20e6a27acabf0dee13d22b1c7c70ac51b063d485790bf5021e04386c0835f2ae422f81ae9213267c5b389a4835f00ec0d74901812a025c29e48ff9026187247ec153057a091247dc3e50e2923ce18487f707310dae1b583e5006e0cfa288c94b0a212336309821903ad23261ce83a100fa0bec11545d79c1238a46fa864683eb175c3a241f39a0e34240f981f5046914563148514918f0c1c22b833c8be306bc03585f0918b2adc2d48b590b5d01b6122806d0491230e180834491832ae433689eb0ba122fe4f5844889272b142598492903b2ad42e283f48d4f2b1440e84250d4e143240ecac5096e18e42538209070d1a9e1c386a68f2703946354681896e0e6203ac08b00ea0fea322c259046d15ae560881d0c1d15962b587928aaf1594340449d8aca127218dc31b0c890c2e3d08556852b0c6c3d082950616384a195c7a10655154e18d82950aa635e2198c7a1066119563d08654860b0c6c18242df86360b7a0c9c2950636064a16dc31b05b50ca618d87a1052a0ca231fc31b052a18fa2a7c31b052a153a19dc29506361e8419d8e388abb0a5418d855c8ab70c6c14a855a90730a5418d85531ae50c9e18d8295064d0c7e18d8295063d039618d829501c90cbe18d8295065e3532325c00b0c9515562b5855488cf15ac23343558ad60d52343c8390d0d1a1641c8684868f15941a343518aca3a441a848bd90723af245dc8391d7d06662e385cb046506560ca8199045522be0b4826c8347068c0d2822a8eb713b46b247578eb61d5c11b4899846e1b1440589c6912f27c426a40f381ea2b8c079416588e205941734895812a08d228ccab90c3e2d9c28c4893839e2c7c0eb48919c3a0dbc70f488b958611dc0cf84d4903f24bc40f48879aae0a446ac435d86ba00dc1a148858b1e235a43ecc830c6232022d3cc3f1882169c2e28ab4849b0574336824c90e704f409d851290df2afc0cd82cf054921ae08d88d890d32ae429187bb0ba120ae76e882b1dbd219e14a831b19ea0c9a42fc35906b62b3a426c8331296249a425c085010e141a078cab501e22bbc07a45358a6a1484153484980fe09dc12648438c422dbc2b1482d89b2205424689ef13810a2605e82af051119263fb899c80170c6c324884319e62104416800a90870c1400548418fc6337a41cceb712ea3ae218dcca502ba329a14ac839052a149c18d483995720c6c01f8294905f0f9c55a482d85be0b6a415c9e513c608da0dac3d7079905fe0da817f11a91dae3b58abc82fb06a40be88dc9053299c25348278b6e040c2d84089811215e41cf4825956a18ac086850e90472d5430b48218c5a18bc56847fd95821ff440fc5790a0d20765ab84e490372adc11b85390a2d010e55b86290b1616da016c02d008600aa23ec59108f9206629c853b046e08cc33281a6900f1edc1d54315862a0bd21f3c3e712722b02401cab70a721ffa400c03300551ffe55b859708611fe62cb87428f3b02343d24799957e0b3c3ce411f91a61e6446e811f046d1fce2cb88d28fe3095411947ef9a0e07bc68447ed9aae1d3c6ac47eb99ea1542174ce4f056f398c73b40e5856e039417447e99bfa38423f3cd070d9e34223f2cedd13ca3b7a3f1cd0703c234223efc3af09ce100440687de8fc30ebc27347df8b1a08da3eec8d30b2608ca3edcab90cce1b3c2f247d991ce163446c47d79a5a34d23a8cd570ea23562091c12b0246180a3eac14104691f4e31181490ac51f4627281250a0d1f3618b88d2841b0834107822a8f73237408f88d28cbb19742f447b58a722ada319cabd0e8e18ca09fcc83190204fc0a182348f6708dc1d7880911bd1ec60ce8ab88f57399c73d47a580e617d23d0cdbd061236fa3cec19b053911be237844e8f3701340c34317862e0bd23ccc80911ba06d4432410b8ba2042c2f247979d921e5676a8ee2856b0ad411a47938aaa0d54219859b064a123c19a47918cda179a3c6c107022216b23c5c749046d1e1e16b8ace8f0334d46a5441188222b0a3bccac308e21cfa3b7c11f0b1e133455e4413956e165c46c818d082616da3b6c57711951dae3a4858f0c451d9e2b685b48ec316cc5ad85a88ebf2adc314858d0b6d1d4e56282050e97) (q (ReplayFast.packedGroup 6 0x165c5308a08891f166c247466f95322a6c33742ef95322a6c17745a78eb6169c433456595361592341ca990d050a563ad85a7142a0a522a9c5a70eb6154a338ca990ce112ee54c84ba8327169c0c9463f8b4e1d6c31f454f8b4e1d6c2a7455d8b4e15722adc5a70eb6156a41cc5a70eb620e2193c5a70eb60c9a18fc5a7063d03962d380e489df1d6c277432f8eb6169c197464b8eb6192a005c75b001634ac69f4433953610ca247ca9b091d2ace54c8e3c95631d6c6944aaf8eb6349a556ca991c7d1e2e3c58344955715e43d48aa5021217ea552c7a90b462a941514aa992ae2a9e29d885a894f2b142538b2b09412a265318a088f170f9c54447478e8e1e2a552c03f15470f9c19e4aa1956e17044ab875f103505660a48159138d0cee1ed871486531d6c54c85a706521a0c54e833a826b13b46a0412f825e04d44ce4a9f9ac634b431d46418c820c3a54ec9631c112a6e7948a631e552a667198a991c66220471a4a9995820ddc71a4a979aa215ea3a6c219052e184a148c5c1156d0a063a6828115790a36148828d0469180e5608879125e180a3adcd1d03fe347a37acac308be1042103cabd1a86353c3ad41ff840e2afc37a81ff1579124e5628373092514a6560856107962ad41ee8528952b246c48584e4952724ec76a4a91906220cc1194a8f81be036c3624a8d93a62692545c643061500fe293803f15712a2601f85fa950f0c1c1a24a85881e068c2234a8393a6242213fcd5704fe3562540cd2d09da34d440f4a7d82b60af44244a7b91ae2e2446a4a7788c2112253acac3081a1b22533c5cf14cd29ce119894d0c3905560aa814e94e3169c55b8c6b10fa0c7a537c50504dd1e4e3c985a78b4e2ada513cd371a96289a536c7bf1c2914a62bc852894d712cc20684931656129a534c6e30dca08ca0c7c18f1585299e3d684e894bb165c46f418f831e296e22f844894b3066c37d4a5780662ae4293851894ab271c5c089c8949f065c0cf83ba949b1b14520c6690a550b4655f82ad157e081416849f387a227ca51fce1d0a3a387a51ec30f1ac235da500ce1d0c8a387a1a7c34d06810c8628f834f10b5017e1cc805f07410c3e50a830e85df28543268d5105de359432a8d7b0cb60c8425d87bf0ce638542ab8e2b0d1238fc5008564861728541854a3b942a0c82329ca150ca528e650a82ee86532854194433b942a0cea51bc457158528d655f82cf053928ce25584af03bd28c625786188f2f0ab437d466f9bfa385c0e886571c7e19bc72986731cce155c73d8689136e1e5c2b247d79aca15ec2c187d6945f0f3c26589c2945b29842ca8a089457118422b852a94432b0c22f818f088d287e5108b8f143d1b5e68386d71a1128a670e88771c3d289e2768d60944b118422b899a92db042c4b685e4944712c430c4a21916a22c44cd4a1f916a22c44ce4a1d93822e3c4e14a1b8f461ebc5684925924a2b0250cc005046d285e1d789f90b1e10021dacac1076a15d44fc4925924a0ed24fdcac111c627ea13cc27904e62b3a3d0c16b04d913fe2c484fe8dd72ad43d08b510dd528566c282c11b050b6e16d8cf519f9284e4cd8a11971e2672507c9d515821b142ba83b48c6f18dc31e8236941b203c29d82328dd3165c413438d956a08ac395838c89371b6c3748abd158a132c1b9849a8bb32b141c3874a88df106423745d58baa176411941df83be076c5674a0b8ade16d2504c8d3170a2352503c95912960f2a502c921078502a64ab8ab680c3016c03080570151280e0cd82a89403394c7718e671daa39ec4db893a93ff0f7430146fb83ee1bea4fec7c70b8216da4fbc219059e188a476cab90a4a27da21ac8ed086927ee3fd856a93f30ebc11b880d11b927de082851893eb0c241a249f387b22b3a45dc3d307951e8655a85750c52143a328cac1073e2bd41d0464d8ca219346ab8d591a9e350c5978d408e17143431a41218c2e04842fd4221840a0aa2101c221040508764ce821d13411bfe08881070b5d17ae3368ab902ba19ac38585ea8d0f2adc37f86fc8d0b12345688a45133d0d461a8868686570d44342430f861e0caa182c3051a290b6e16d8d168d0f22ec343433391763b2a198c3310f420ccc70349998662380a3dfc3311c010d1e74683468bc303344cc45c58b8a2ada268ca6709a22af2162c5e1156d0b061608ab9058a1efc55a45df8bbe2ada4c5c0d91315108600a8420928f0abc05e819b0df5230622f88c082cb065c0b248938b821f0c31685a88a0325c428046f9833a1be2278c45709e11a4637285710d211b263648ac285c30034170441f883e251a0fac88d03e91916436851d10ee191236fc8931575161e36f85690b0e16d2382c705157d198637186610d3a17a22c2c6e50b0a15a434846b991061ae24f2c4b9094515f618d857c92931b7c4a4484390862af24f1cac50a1a12824f0c0cf0785277e3318ab893b7143417a49d988ae111a4dbce8b068d26d643f8593080126be026802a934f0ac41558ace8843108418a4999819e08aa4c9c5270679263e1f883ca931b02f407c498b8d8a19ac4cf49898cca17a220bc9d3101a271220ac415082e08aa4a4c571129125f606685f48aaf155c342497b92ca0db456743b387661604560405780ae016412448bd906220cc4b7449d9cee22f4743849c92f3341c27b8d0884d7) (ReplayFast.packedGroup 6 0x253c5d34bd9990618dc64045bb8aee163c2dd4b478e962d1c22c4bd781ca15425eace1517a738ac5584bd187760c7222cc37308b12f3e4ea84c696ef2ddc7274bcd94962b725e5c03b07b603ba5e4c4b7010a09220a3cc83028e32025e3cf17165a19d42ab86890aca3b8c76a893b136e39ec72d8e6694532d745598a290c8e1d5c5454bc5830a2e6a5e1ca61102a28725a8cd2d1a6a17f45a84b4d9cd239ea303cd2d0a9e2a2c09a8606894b12dc252436791ce236a1b0c27906ce0d8257fc0dd01ae2492556c5c715fd194e47483a2862b0df418a458b8b162ada05ac011001e02d2198c653066128e651c83308cab194c32a443394721952196c43306590c9621983248ce32ab43384b2d955a3952558caad1ca50c161828ab085b70b6c5584a3b9afa28ea557cd13155d2c9e5a68abc89d713ac55b4ac7958e2ad2542ca8515851c2e3858ac48d3707fc34d455f8abe2afa578c87f15e12c465888ab48c3b25c430e49fd964e2b12237c46f1585262e4fe8ab6928f03744c54421802210820fbc1f7128d288e5118abe88cb25cc59643d988ca0f623a6c5df0e9905960b28aba9127224c55b4b818dde25cc33d86ec92bb2e044ae4a27944e25725e0c3bb0c69190e321830a977f2aa45944b4d9a86081c5138d7b1aee28ec5a64bbd8cf6158a5ddc37307ae0f0a2b1cabd0b2e158a3fcca610cf61fe25dcc9d50cee29525dbc4b509412ed61e78a08961b1f1c4134b0980fa0e8a4cbcab70f8e2a824b4c93712d1233e52a89cb14c614c23cbc1850f2d20e65258ab50f5215e41ee83d30d82142c2838aab075e265c4c3815913961c644678a6901c6216a303c83906150d3e1a78ab4825b04b43358606942b18343e5860907de10021f1c3cf16110f86132805904d90e461f184b707220f8413c8b0c8f1728545c9434f8f160d021a6cab5069a1e2c1a74bb39ac219025c0cb81144d2ec61ee833d00660eec57948cb875e1b142ba88ca86c30d842824baf9cb6398a5c9c3af0d8a2e4c11b4bad899a1c1a5d5c23717530014282455386e60bda187c553061d1b063608ab48dbb1b144e54625957a19ec36e8624882b12d420a84a0969739ec5a54ba7956e165c53080430b6e209c3628a55139619e45d2c80d0a292e8e7618e511cd239ec1958795068e39dc72d8e6297432af442185b10cf62e7e07d8232973b163c46f4b9b957e0ab410282a495b716342dd4517956e145456d8516973319cc73385571cf626dc3caced11d8613f43ca4b97862e28225cac4ef0bf92c9606e8b248c8718fc276864295eb34b42768af491770dcc45d4b93901a1fec30d42b7856e0d1a559ce291565288e2e087c714452dde6fe8b7697032e046b04b9198da03920f9c1f31015282e50582329703160c6a1480b97020c2a0c8c80b0322272a5c6c9d31016272a370c6e10a5509f6185827d0c85226607080db01be22622afc7c70abd2e2e1998ed497130cf45c3c03f0bf50c0e28f8302970316cc3214b2d8dba2cb25bfce1d1c3e28a450a4b798a722312084c1090bf51ede55a85790c5a1edc5634b5799c22ae455d8cf50fc62d5a2ebcab312c6175a5bbce1116b925ae4b585df017a0c8a5a8c95d09da3582174ce27068e2acc17441b789de2d420c8c1b703210c3655e82cb06192dd66bd8a3a94471b6c3d4861289d72b8c28a84ea87b30f645114b7380762c8a5b7c04b12bd2d866888aae96bf0d5c4614b5d9c4e2aca0a2c1450b6d2d6e17986c496b314e442e436186c209e25abc55109dd2d56104820b04552d4669b82ee969f35dc5a6c7bf061e19ba23ec6f108f92d2e4db8794961b091c5868248969313bc69b45b389de18ea2c5c58b0b652d066ff8e10967f18ec5454b3d9c4e2acc7274b3b8d8a271a3f6c28d000a1fb24aecd3712b92a7e002854c92bb35044ae8d4b153d2ce66bb830e966f13bc69b8d4a966b315455a8ab718d621f431f4b3393e6217c1a14b31895a128a511c2bf14452cbe1dc833c95d30d1457483428ab7156c18547958d1224ec3ca8564965b19ec4c447d585d604ec3ea4b2b870614ba1f5c58d08010b0e16183eb14452ca611986918b261a42593c4c3095a18e2341c6470d052c9606b83af0b1a1302591c3db06792c7639c886494d72b141b98a6a8503355c1408d589633147c0154b1582d609ba589ce1d0e72387a588c5250c560a8a587c2cf15792c2e4d382a8961312fc5044b07901621b442e4b05901a139a581c2c905560a92580c51505452216473888495ff1bc45784afd94a22b4257dcab913aa19a452a8af982720b6257bc1ff04221842572cb6b15c9042608483f495eb18ec3214af387ce24bc1e14af18b2a282a577c3af0aea142a576c59314112bae0b5815d0bfd2b9e3ad8abc95a72afc0fb886e92b70824569400992b60022572c0db01be2b62571c04310352b8606d881a84e709cc1374adf81b2037456c447d8ade11f2546c7fb151918763fb88110c392b764fd89248323064454d45b381be037428a85b316a6010a146cd57051a356256dcb5b0b652b6636289cb09b2202c56bc679046d2b5636284d895a7054c2ff4acd8fee29a2565c67909b11d2e56283730e952b2612b8236958f0a8c01f8aa395460fd2529ca5315a12a6e4308b5310c92a663fb8282942b21b411b486793e62b3c1a2809b07991d6e40a89570b37)))) (q (q (ReplayFast.packedGroup 6 0x234c27388e904ed014e0b4805287130e4c1c484a0973322ac1d78b898cd2266a457cabd099622ba5bec7a714d218425b5ce171bfa2a4459c869115011a660ff81fd0d321c1240fc81f1671014e26583f300a6023c57242d388be0b4a161c45b05852d662be87eb155d2d5e331899c85c71f1c1714b4593d6113a32ec6770cb92cae0ce84d495cb11dc4458aab09a91b9e55a85cf0f5a1b9c58886c495bf0374070866912da266a555c19704552a6e02686ba946322d43a249c78e560f224c8ca4b0cca26242bc87a902d60e9c13649558c222d8c2dc48d78f52232e2e78610914f358451d483993962dac4e34837957a29845de48358f7e2f5240ccb2b06051e36453889f07a62e223b6c0d90cd60c92318c63101f11d765e1867b072d197e362899e8ca738ac33845418a822ada30ec63b16ba19043f4432d96ca16e218cc32d063117c646c8b7d11ad17a60ff86348a83255c5d345339e2e129c25a87948a5f07f44aa42b78656393c15b879489a739dc1a343d9957e17842134391933238521b1c3bb094d0b1e1638a30869f239c3b6434d849e143219ac3cf08b10a0e7318e7b05050c860038ad085fb2cb43388b9880ab2b0c55c833b00a907ce10a83f2825b1fdc47f4055825a01545618ab903e60c844ba8b45081a2aec17e861d14962ad422f89f1102a2adc2e0869112ae2efc54d8aa50e3e2ee43148818864b1b6c3a3871886432ae437a8aba85fb11dc55d41f399c20b7c16d8d2d1a7207cc55c8ac318aa1e4c2be8ab5025a3bac6fa82fd08462d142128321064a382455d8cf516ae1f8c5848b611ada34d45a88d510af628ec59c87bf19c20b7c16d800b1a5a34e43268ab9084610945848d6d0866385432b8dfd03a219c470887e309fa10347618ed10b023a0c55b8c6b10fa181c3238ab3178d0c9623b8aba864320544f88abd1786298455d867908ee1e3217ecab90dea2aea134c65f0bd107ce55a812d00aa2b0c55c845f13e2173c49781f312ea2d14206844304d215e43d486c115560d3c01f833d069a187455a85cf125e1b0401f8a4b129620541e9883910ca2aec50785eb0a550a0e1958e77072109a656181f30886015455c845f13e2252c40a826900660d045978321005509a60f98ac30a1a015421283bb12962d1440a858119c20b7c16d800b1a5a34e4326840d084625d43c9857d1dd637d44f88ab91cb609a4704885b10ca041c1418abd1a8613b46a78d650caa2aec67a8b570fc62c245f1863b16c235b43df8a8b15022ce470a86471bfa195c0e88e110ce22acc3398b2d17ce39141e986a7096e01f432984cc8507298456f8a1684d311dc55d41f395721bd455d41af89721282096cab915862afc16880cd019e143451040eb864a0cd202acac3157203ac19d879303e62f7455a8f1716b210347618b45084a108c4ba845f13e2205455d8b5708ee11d409683e717622ba419e80450bbe00cc5528ab70a1a18ac314805500a21e2c3628a5513960f640b58679079e09a41b18abc825b37d467082df05b6002c3c9857d15721f8c5b08d3b0c9a34dc6a8857b0caa160455a857909fa3b445258eeb025a20545308adf0f1904b60968abd1d06177c2a98e5b1c8a2c9c5848d6c825b1b04555803f01ce0bf419e853307a620dc28387f7106903ae5618ab901d60cec55a40eb97ba2b0c5ac8b45088625d40f98a4b1572117c4f885790f52173c497812d00761c5447d853d01d60a0c0d785f10fee057426984771575134e4198b8314d21c640918990825b24bc5ee85cf03e62b0c5ac8b4512ea2ae422f89f1154a1b04555803f01ce0bf429784d30a8204b40f98ac31572117c49785cf15561ea42bc8b59168a25d452589f10db62b945ef412d906229a449787a90af2292c40a88cb14aa272c0968a51074e1c640a4812702de1d724c8c81502b21e2c1b7885d0206040430248cb9496275436288cb1322049c2a24bdf8e8e1c643358665046e161c5484ae595ca22625eecac316b22ae42128423157e17841684b5995721bd455d4b098bc21e5a1c8c3470f2907ce5618be1081a1094211897517be338416f82db001634b469c864d1dd62ae422f8df513e216045ac8abd1a8607f42768d4f1aca19545ee8e0917ca35b45ba87bf1c2a195c55d87e308d611d467a8cfd16c22a0459c8dfd03a2384433881f31d06244c3c98b570c762a2c3238ab3165a19d45f38e45096e0e4422c8373067a133401988e9161214320f9cd43157a2ae43f18ce105be33d467e8b6115022ce46fa82db1a5a34e46a784ed1aca2dd43df800b0c9a195470a865703fa20542c08f1709fa117c5f48e4507220cf43c980330aa21a9c0f983cf13aa272a5f4cce105be0b6c69c8d431a9e2af42768d6516ea1efc005864d0caa3b0c7688e5b0cdd2f9e78b8ec31c9e39a473d832b0f2a0d1c73b8e5b1cc507ce2768f171d8634b45578a81167237f40e88e110ce2396c33985570f2a26dc73d8e67165a2d745598e1d1c3e2dfc323836504ae07ca5f2cab9157617843cb4bdd958611dc55d4b5997be20545618be112ea2f744f88a6115be2aec23b878d956e255c2cb87c711be0ebc3c68b5897c72af42768ce105be0b6c6968d391a86353c6b28cfd14762a04557855101ca31aa5f0cab90dea2aea5efcac308e22aea5eecac315722afc1688a21084610942f04bdb956e) (q (ReplayFast.packedGroup 6 0xb2c1394b6b8a2a03c25a7c1e3159d2ca6567827905720922578c90913a20ba2508ca1114490cb60cd832d0da92aae39583db079929961e5894992b210022f1c5e31291291e08585e513f205440a686cd07de09c45684a418bba1b6c3e386d4938f0e5c594499d8db61f1c2d5499b833e2aaa147c16b05cd0a2e147828b0469262e2d38655125335b459348b596b220fe4208b60906f3bac1aa47ff83ce1b7a029c053156d1ff65c08aad04651c0e29282a3021e146205cc70309be15d44bb408f8986144a038c20b00e1014e23b8053156a02e43ee808f081a0dfc57247dd896a10342e087ad0de7129c2508abd0f8e1bca29fca4b0ff913460cf819707750ed623f85230db102e605c8381011e014c55a85c10f5a2c44184847706fe293c45f8ae512ea14344ab8389866e0ebc1218401136a16343628b930a56198c119883f11fd0cde33489d5134105de2cb83af101a298446f40b980a62ad40bb892f0b821eb4588830908ee21e44a78337157a07f4373838912ea24245218a470e0e0f3c3ef8669134227ac45f89e7033e066c0ce850d076a1f0c3e58a1505d20fbc15189770c021304293808706be12fc19f83b901710ed64a78879156a24bc2e087ad09d229fc4108977116a13321c4c309168a0b541c481af079e2e241da4337929e21e455a892f0b821eb458883090b2e11f43738401170229841d784030cd208cc291842f116a287c4848975168905de3ad8d4300a631543c9831b05b6002c55e84ed0c9e05dc19b841909fa31ac76889751d063b0c55a85c10f5a2c4443e8f17061211dc72d858109a222fc6fa819b03123bac2cc8d6d19be10cc5ac85a71a76081c5938a2716ea391459c87bf11760cd46fe865912b207443388bc716ba20542ac8a091516163431d86c5177a34b2268cab50b821eb4588830912ae13443e187cb0a7e2ad437588e70b1a24dc49a8401091a2274484453f8d8a24244d087070cd20f3c11b8b930fbe05fc452889d0a7d134655a85c10f5a2c443af86c51212268438386630cd20f3c3ef8397114a2274291842e82ef0cdc4ba8053156a17043d68b11061207fc10581fd0a1a2af412187c71702188c55e87c70b82165c5308af1072e1f4c37b83af11fe05dc27343379d06014c55a85c10f5a2c4478b830908ee2d1416a84d11da21f7416a8477168a014c55a85c10f5a2c4418487c714ca1bcc0d783370796256402186c50b2e266c4c58a090cd22e923eecabd09da07f41c481af1cb639142c083cf066e0f2c4ac87dd171e27544e9899d0fbe145433187ff072d1f766a1879306360b6c005864f157a11dc5a28309133624243368d2d0e7a135469c8d6d0312353c66f8d6516b22dd419887dc8fff148c1514337866e113a379c623033a1352268c2d508ee014c26584d1157a1bcc4ac83cb066e113a379c5970f8e2ad450488550ffd188e0ff82050b55014e494840d00a60dfc1be8ae480a724a425a840d00a60b542b084a709420f3c4ac8abd03fe1f1c2cb87d30c46282441b880d1026175441386f292531d6c49446f38de608da496c597104e29843ec84130d8a19a44cd84b9035e129c0ff895086c7165c4138a610fb20d8a030c07f00c124a60298a9b115624a41bf837d15c924a60298c6b01ca0c6c16d8a9b11560b4c66f8b591a76081c6a18abd09da002c32781f71ada2dd41988cf50aa207f41c48e4508ee2d142cc8ec30b02396c7418f1706120b542b083f3035e0f3c4ac8ed10fba2674484866d1a5a2a0459c89990cb212ec339855712522af42768d430b02396c36b84ef0c762a2c6ff81d11562399c73d89b71dd61e52494c6c50b1a205450448ab812210944e347dd89fa3b0c1848b8f1dd6113c512866d1bea2a045a743638d8a2904209405380a6103421280910e5625d418483db153614341dd820b00f217d41e684bf12b205545308815141105561ed83cd041601e42fa84bf10f2130447088e311ca2c944ac824f0bba2af40aa87c30f960ba43318669046e0d8c380892711fe1dec3ee4155904e1b144848707079e05523eec53504651c063318a9086c724b44558bbe85d31c044f48701148e26720aac8151411014e2ee894f00a6165c23b84d5149e0b541e782e310aa2822029cabd03fa2a6c02984b502aa0d8a029cabd03fa0e244a788790bba0c2423b80531242243426a844f149e067423082d5035e0f3c592850709ca287c331866913f214d435c88150fb9014e5cc8cf50f961f0c10c8879164a350c55e84ed05a6337c16f82db0016193c161859903fa0e2472281f71ada27f44a785811cb6177478b830908ee3bac26a844f00a6293c230845305aa06bc6fa83cf099231ac219814701ca2d642a88d3b040e2dd43df8659097619cc1748927125224b4497848d18ae28942d3866d0cd2289c69689f916721b5c6fe8295065207445ae8ab117452a562c988d285d321e45928ec31c8a253c2c08e5b12162a542838a1f0cda198c3348d2d15022dac4fc8b391c561b5c6fe8ab109de399c31d8e7b15160cac2ac82e90f292e6623b8309157a07dc2ee8705025f177440a86b910f22c940fe894f09aa113c527819d08c20b540d7812f079e1334469859304662a4442685350d8a2e625dfc48d12112ef6525890897631b344104b5b8d8a242252dc9cf13a22d6a13bc18914b5014e0298abc82d3) (ReplayFast.packedGroup 6 0x2af445080c315360d3437b40c380e61084490840d15361434127847704ee2adc21284230e5625d448a8b650a6a01c40aa84bf0fee209c11987630185035613b81c308c22d9c45f89e7033635b40ce8053025a160472d8c550f260c6c16d800b19be2d6469d864d1bea10cc55a87ad0e06166405c8ec3156e31ac375887d0b4e34dc6a8857b16ea1efc32c80f50ffa148c06a40f5957a350c5138b391bfa0744338867301ea0f4c7228ab11cce39ec1958795068e39dc7318e4f16ba15640a28af50615070e2068975156e2ad43d68b110dd61d6c4508abc828b2ad43db8a4b0af20fbc4ff40f5956a1eb44c98345090214641af862d10422e4c1f78a4314a2053413840d5956e1f1c2cb85b70982239447081c31436187a061c663021501ce2108a7914fe2d9448a890d123a11dc23e807316562ad43d684d514ea10bc0618ae5149e093c23b8b2b16ca2ad43d6842f09aa062423e8ab70de61bac1ff88a1076a1f7a061c477165613540c48ab50f5a293c0298001062e188455e84a709720b5425b83cf13f6249446e8aff0fa9029e16a83e300e101ce55b842108ee1354527844f08fa2cac48e89150de601cc1de8a4f00a6065c395831708a60f6c25380a705aa12b41e784c909ce0c4447480c306b2101c06a8b3280e711dc2108921123a2cac23e84d50312293c48a86f300a6113c55b83db16ca0f341f683f103e201cc23b844f08a6129c0538ab709aa014c16087ad0ec60b540fe84ad04f20f3c56786b505ea2b940388079097e051407b407380e6114c25380a7062101ce572824f042a0ffc36c86350a6a130c3ef825908fe149c2918343070a21cc03980f483e3108423b84d5149e2484486891d165611f40c489150de6129c029844f085a2adc59283db079a0fc41f68453014e12e45b28a7f14f21d6c23985350ed211dc22784a7014e014c26a81f3156e1e8c3b1882705aa07f42568279097e0f3c35a807104de2b940b5831703e11da6085866305aa07f42568279079e2b3c15c824d00f2212c57287f7062e1da23eac8e10cd217943658a468623129c16a81fd095a09e41e78acf0d6a0ae417ac31705ea0c4450484bf0b2e1f54137476995da08ca379cab703122d9453f8a79157a1f1c2cb85b7104e0b541e788d912a2104c47287690cd2179436681c28843108455b46218f5a29843fe88850a4611fc5c98845142d11f6230844e885f2ad423b870303121352210c42112ea103420c86f318aa1e4c18d82db00162ad43d685c1162221f42c08e5b09fa3b0c768842508463c5c7418477085e0e041b98a4f0776391445f8243009a1f8455e8d4309da193c775827719be2d6469d820714ca0a8c293802b1bea31ac2f0898a885f10844ba840d08321bcc62a879306360b6c0058ab50f5a1704588887d0b02396c27e8ec31da23c5c741805308ee31ac0c988b51a761934217889d0eb6350c1038eeb04ee337c2d38a2714760cc445288a108c222fc6fa819b1ada2c9c72283d311760d2c1a2442f956a1eb42e08b11157a1f1c5308b810b2e10bc3ec847d0d8a09dc41586690cf21f4c4e286210f06204c0a682330a46187a532c62908e62dec4ab83888fc329843fe87f710260cdc3f048a591ce16341ca8a6491431b14239852b0e0e19a41e7882a913b31543c9831b05b6002c55a887d032622d469d864d0b821eb42c084fd1d863b440298477085e2e046a182071dd609dc66f85a7144e28ec198889b08c222fc6fa878d03363914494489b885e198c55a87ad0b822c445ab852b113a1bac362482b875e2c1411b442f956a1eb42e08b11072e148c15186290d8a20ac48488a1113610ba415c8a5113a10ba379c421084a108c395866f95360f22210ca75084219bc23b8eeb0e7a13546b68a4f08ee2d1476182d319be0b7c16d800b0f262d6469d864d156a1eb42e08b110b02396c5958f171d06014c16a86f3079e12e425b89fb1c8a1f742918df508661f6411b882b0fce2b7c33487f70bca33d409c855109de20a40f98ed10ffa2c9a414cabd12de158a3ecc3950fb225641e547dd956a17043d6847f16011086210837d06fe2b922b0c16b14a91086029814085d7165c55e414185aa0f3c1ed83c3016e15841f883ed05862a6c23b844f09aa2b94229819705ea0c445cb84bf0b2e2af40fe89fd04f2144c35a826f080a0ae40dd82eb028221cc11a41f3884207cc4cd466f8cde0e0402984770fba12d455a84a70942158455e820b12b220a42cb8a09062e2b92239c6c513462a34239466f90fe160472d8477168a3b0c1c08b6306360b6c0058b2b1e2e3a0c16a82d319be2d6469d864d0eb62af46a18207094e132c25c84b71da2391427e866f07021d6c55e84a709620b5426481fd13fa0f3c029847707b62a6c2b083c307da02dc22784d515ca114c289819705ea09e435a82b9172e0c4425f87d504e519be55a87ad0b821c0c5ab86d91dd61cf422785231ada23045ba8a8106622ce44cc8df50cdd2e8e434823296af2a345ab866913aa268a5abcab50b822c0411b85230dd60e5c44d8b568fab10140dd87d490bf217c2898344972f15841e48959172e1caa5b1c0e518d52c0655a87ad1601296e2d4850914b501862828061046916b62d78b630b592e660cd845083cf079c11a405380a62b125c4c7e70dae27e20f8c4e7138a27040f883ee84e7))) (q (q (ReplayFast.packedGroup 6 0x2df23b4ca910dea277a3b1cac516aa1d2a04ac4b703fa2b040428399073a01b404a80608e870b04569473f81be19ba380c131173d1bce4ab8ab68d6f0c241cc418184ea07640c042b59ce20ecc15a46b5897e2352337cab70a2a08dc2c685ae8ca3062455c462d95721eb44c985d083d72b0418088c3012e1942079c2fb0731018e56083d700f607ac079839d00c622520f5cac107ae01ec1cc41db83b607ac16c41ef846a1a540f782d8877b117c49f430d958212dc1b9839883ab2af40fe830c808f074c0ea8047077900a60ea802905cd0c8e2748b710645073e1478b17039d18860b582e68c37017c5b783a08c1b29bc55e408f8992023a2dacac3032e1094222457b9586115c20684108a9f276c11544ef92ea11121aac457150d0c66734867f0aae1a242aa8319091e0d5426ecee31daa24ec4db8baf1cf913465618461088d0e2625c84a685470a8c1d58617010e0e241cc44cf840a12dc036449f91de23dc568447f826a2ce223ec94b09b901ae4a3823680cf019c03586de8807253c201446787320cf40438b86873708ac0ca89ae80cb2b04498839a80bb2b04032893100b9115618d8abb19ea33f445a43f59a6a081c6a887d6878f2ad42bc892f07e90176032805d07350cbe4ac894f078d04d63c9831b19fa2d8469b832f12ba04d21f1c35507c50bf676182fc885f1b942da44219586062423584550891104e2358448880f255c2c688de87ff2b5c3a143e388ce123c07543df8b1216d21c4c3df105d0d8e006838700fa17d20f3cd071a122aec3f781e6841b2afc2f0820d14690d8640a8a8886bb20544ab885a861f34b455e8d4309da2cfa09ac793063633f45b0855109de2d44696854f061e04d4320435b92b21d7a1a4c19b0891014e0298ac4862f2b14029ca7500a50c560fe8abc86171eb446542cd8b9e1b0a147c219051d0ae60b087fe849b042c23941f3929e0ffa029c053158906ce3fd8a8282ab12f40d941478a2a25da0a0cab5057a2f2a061c1fd1a8102e625d8672814f2af40fe826a80e727a44b44053956e029c55a80c3028e2af4276879306360b6c0058d430c9e07f472d87ad00e6014c23b8b1112ae205405c897508321094768815508c227a44f388bf16ce066c0ce84d109d208643e187cb07de050443c8e8318d607ca0a0ca15099a100446e82a3158e1c1c25f858d0a620cd435b85f313f6283c1358141046d055644d824c8173029c4ab8ab50f5a030c588807308ee0b4c05c8b4516562ad43d681550e7e13a20a0c27b0bf1030e2e08ab68173029c55a8147157a07f43d6805308ee2cac5a282d302821d2c097888b077606bc16a80b9079e148c06186d8849b0c441d78abd0802163411b88a10ff60e241dd41f398aa1e4c18d82db156a21f40c988b51a76081c27e85810f5a3b0c02984771136118445f8f170f1a37d477582770336391432a8cdf0b4e24a20a0c311075e1f7c20083cf0b1a05020aacab50f5a0e0444d8b8510fe2e3c36c82d50a460f3c15187dd0c1218343fd880d02fe186a0a3c75b156d050631c84b908e5029e0538ab6825f004c00b83e2825b350c51387eb09dd03d63e38362814f11dc54d80a712ea108c212850d0776101c395824f10f217744a7812d033a1bdc45f87f701ea0552096c0a708461094203887915360eec286872b00e212fc26088e115560fc41f68b25129e17741ed807916aa25d4029835d06760b0c3ad8abd0f3a04bc2308453061609e441387c30f9604b4336824d059a0ae4256885e825f2af41f882c30a7a0d6c1a48361070a09640b083af104e086436f826d03c6130c433412d88c228ac08587af0919029e54d8053014e093c2c9812d129e04bc00b8ae48013297c004412f877608ac16a8317176904b605380530b26093c54d841315c9029e03981410bba0ed443c894f08ee2cac5a280530676337c16f82db1bea0b0c2c08e5b0b323b0c3a58e451dd6113c26a873d014e114c5278d6d035e0b542508c6b095a03945ac8d3b03e62af46a1820709922dd40a387bf025a0b7c16d800b01ca2d6469d864d0866196425d867309da1eb43d38c571a5a2a042d38b390c7637f454581d10ab22ac45ae8e671c9e39ec731832b1cee0d1c299412d92aa04b436c812f109a22a4266412d88ee2d1443c8b250bba2cac239810b0e0204b20f9c94f0bba21e43e3859701ea0b8c49684c10db203f44548926828311dc02984d5149e0502053c053062a11dc26a8ae5149e07cc05b80a7157a21541714413802e0df45cb83cf05a9101e395866e87ff209c20943e3884a2b921dec16104690ed6102869886c71bc4382435f8e560f0a1acc7e70dae08da096c12d0dee042c29a84ce869b1e9c33685e4862319a44ea852a861707f44ba88a108e61b142448b7b149614ac19b8bab05990ba61748a4315e10bd653083af173a2e4a0f8ca4d1725070e2bb8718828b0b243c340f5956e1f1c1b140d592e204b2061c24f0b261f3457240b988fe17441d789830ad501ce5628477084229e453f8b651242243448e807312ea103421280c3149e0efc1dd88bf04860134015812d0a4e2a6c55a87ad0172127c267852a818701cc206841912ea10847758f17123a243448a892116ca29fc53c847701aa01cc212842300a6030c230853d06962aaa061c421124224740398975081a04b455b8b250eb6) (ReplayFast.packedGroup 6 0x2b1424c863483a30c8c55f41ab8b5a2ada0d1c967157d01ce3de807282f721fc556415590fe1a42099c2b51cdd007600e801903cd04b6011801f03cd046655e81fb0c19009e0138ab90dea2aea07ac56707bd03ce56184d51636113a02ec1ff09721282028c3cf0a8d009e07a8027017a2adc02882c5019a033c562805d002e00041df8ac30a1a03cc25c84a081e72b0c0798ab5121625dc315862912362b041c785150cd22b0c362850d12262aec2088a2b12e620cc385823303ea04641b040f5804e081456240f38a1a176205fc5930db1016642e826504da0164322409f88ae011204ac2b102a902461a38e771cf21604723868c80bb025401385e1019a2b0c0d180bd00a20b1406783bf013e2b14286821709aa1c2c4f883cf012203cc25c84d109aa27c455a8ab7121625dc31586290d8a02fc0bd8447035603d425c815d158a0954489890b12361d2c1c78515027219e416c8abd01fe017411940f5902a2872079c5ff02d6205450e40bf93462bac4e4409f885a2a1204ac027019e2b0c06683bf012a07fc4f14095804e178412a8ab700a207d454840918ef22aea029c0f31581009e56280f5157a2afc5618051077e242c1dc82c500a606745b68abb012225dc04a81090bf6149c35886af14ea02fc4ba82450e3a1b1425c89a10a560c24560846707320e841a1843f009e027c286802703a6186c0f1808f08d102fe0288abf00a603d434e8abd12260efc548805d156d024655f80530d3a03d455e8ac300a2244c1df80bb016e2adc2868a9100bb07f40fa81190e960b541b08ac080a72afc561805112160b140998247017602dc286821b1a5a192c07a8d43157a13b432781fd02661b5c00180db01ae03646b68abf1dd62b0c49083bf07720b14096821b1a5a192c07a8d43157a13b432781fd02661b5c00180db01ae03646b68abf1dd62b0c1df83b903a20b043d68ab518ae02fc05d80b706362adc63582db17b234e40c98d4f16c235945408b7516720cc44cc809115761bd40298cdf1c12169c5bf8e15061e37d432d8e2b1bfe15643388b5d00b9074607a8abd03fa04cc561805112260efc48582c5021202ec55d84110dea1184085815d0cc6053c0fe8a910232176416a8361158104b6308830b157633d41608ab518ae1bd418280bb016e02443c98cdf1a722adc635805308aa04b45ec8e09040e28ec59c864316fe0cc44cc8dff0cb6074414a867116ba0172123cab50f5a042202ecb2d00b9086e0998abf15861e9c55d84110dea1184336810a8267242c0288ac3026603d455e891312360b14122821b164a2ada122c423084a1cac55b8ab50c5225da10dcac1058a14bc1e78245158212dc1df83b9010a2adc1ce858d043509164bb812910d5086e47c84c0826703d455e8abf058a2484561805112260efc485891b026625d4211840d084a1cac55b8ab512ee1eb427487cb0c1207f4260881511a6086c19a8ac1114201cc123413381ea2af441981fd15860efc1f980511226246c3a5863515820f3c1b089f90d8a19a40998abb082228ac1228ab6848f279c410424583ea1b62099c83302322a4436c813309b103d655f8921058a09144908831157e0b1437b80f5156d09164b387ad156a22f44b5412596fa2afa08bca610fe5045612c85a4812b1aac35685fa812302545604051957601443d18abf12420b145628699156d01460288ac30ed22b043a5405d958a3c5c3a5831d082a2b047228e5b1d8616047278e670cea0a0a028c05d00a21e8c55f81170dc62a4202ecac300ba1e8c55f80510f4e0b1449086110d3a15b4548405d956a02ec05b850d1589014602882c512421e8c55f8ab7076a2b12028c83310621ebc02e8ac302ba25d43d18abf12420b1404884b9085608c43e68ac50faa12dc242842312de2b04135872b00a22adc28686e7004a2424295830908c22cba048c0910f462afc37b811512260efc48d8ac509460f3c21c40918f5e2b1449087a3158625d455f8913077e242c48d842308321cac55a8ab70616045c54884a302660f3c20b84d9102a275426385150a4a120202ec7af12ea1e8c55f89211216246c1dc82c5106220cc561805d09721f3437b87d509c62b145a18423096e1cac5608ab5156e1eb437384e9121228ac18488b11326185c30484c080bb2b0c3d787a3010e24841228247058204941608ac3106225d43d18abf12420efc1dc82c513e2110c238843f04a2093c02e856f158a1edc55a405d822e093c4ba8abf010e2b040f5839d07320174048872b04562ad455b8025004e159c07a893f157a09d42828b6f00062334362816b14a9094654886f70c222b142518133079e0be2092c277024a2b1416281170c22067455f874d049e0efc211850d0e56009c55a8ab705ce15bc07a8ac1157a0944234412585822b0c419883112ea1e8c55f808712420efc48d83b9058a2a4437b861109d22b1425184e30266108c20c83cf0e5613642888417156e273c373812512da1f2c3e1839d13d2127a3eac4f5158a2ad4211872a8f9b1af45628ac108461cac2b78ab48f6f02ec28647af8026003c561850d15891e8e06780cd0f462b0c2868ac48f472aec3d18ac1077e1d4a3d1c769158501be037826c8ed31e343d18913077e1da408a836105a91e8e2088461077e246c56282d5079e287c288478d946e10423c3cabf0dee)) (q (ReplayFast.packedGroup 6 0x25c4324461d9296203c46945ff900a1fd453945219a9e359221dc43b158513ae36b852087f710fc1fd443b8a1a1cf221bcd2d09da156a1f5c0d707d5103e2bc860487d7036457042fd958611dc12a429b92ea27c421b89ca853325d40b5843b13890a5e3628838826f296c55b40ff93a6275457140bf957617fc3bc8ac50bfe2adc55d873d12ae02f455a81370536177c40a8897017e0dcc1c08ac10dea1a5c27583ea817f17fc14d8abb0d5e225c223840f052e0a6431c80bd026e177c31a873d102a2af472d8f171d0631ac072831b05b6002c55b8ab510fa315422a8d3b0c9a081c4ab8e091dd62b0c6a186f51572337c34b87ad0b4e16943568a2701be28ec5bf83310cb602fc41e8b930e962b0205fc85d1bea02fc3df80ff01ce38544608e2b1a5a0bf4276861c87d70ebc1f582368d5f17fc14c8abb0e7a033c56181370536111440a8ac5156e255c4f8871f1552219429c80bf03c618d456083bb070203541d789b50fe102fe55b895714c61ab45c680bf02fd1ab655b8957046e16341b0874b158118e62ff8abb0e7a2adc09b829b05320efc01384d513e20d7429c86390c691a5e55b85390d2e21743be8765021a044c28c4697956e036c29c850910b918e655b8815129e298c273811e8c2f2adc2c685b702522352275c80d158227ec1d784b90a8e2372273c87909ce2b0207ac0f5046d139e4478752852f185c5308ab70f8e139c56080bd156a05ec09b85df052e13ac4b9867b082d185e2ff87791575041e083886483e72adc3e3859703e513ae09b80bd132e2ad20c6c597129e0632273c2990bfe1d2a14bcab70b2e2b042ec84eb12ae14ec50688e3072e236a145cabd0f8e165c3e94137958604dc55e82970bbe2adc2ec851f0a76139c377896f000217840b286790515139e55e85970f8e29843e9428b957a27541458a610db2185c1194143828603b209bc137017a2ad216cc9f108ee08c64b98696826f17fc14d8299046212e435889d5102a11144f88ac50c72151c2508a2f139604dc09c897f12e217fc2ef8a2106e60e0455b8ab905b22b04273878514621bda34bc94b102a0c2c36c8a91155108c6358829b0bfe2adc34b86af0db214ec3568957019e2b1440a89d505322aec118873d0776216c31a84d101fe28bc510813715f11ac62ff829b15762b0c23884448d5f1ab42ff80cf158a20544ea8299139608c45318bc08d5b0a6c2ff88968d2f08c456288150bfe0a6406783bb156e18d4054859314c628243a58ac08617223454a42318bfe2aec14c829b081e0a5c05e8ab70d5a255c34b815d02c6275456180e10eb60c2c3578361097e08c413746af846209b2185c63906c2164c26889a306161b62356c74b15811aae56284cb03c51a8e5e88ac48307058c0c142698cee09a22ffcac3158a108c21285e083c307843678ab88bf739bc1d48e708aeb147c0b5893888f715d42ff4313899211ec189435786ae17ea34ccac1010a12dc0294691934a2da44d0468d88ee22fa320c63f09da1902334c761156d18861808ae8880b18844c4427584ea1012333c49f1ce1103e0668667019e103c561457f84fe15fc3ab4007800e11fa09fc13f0fce2a7c0f341e983d22b3a020c0410685185e40989c488c70f9401d84628a7b115c23b845086830d141f3834085c70d241714341868200fc29e86168ccf0a6c2d446098ada07d22ffc62911ce2b6a2d4c9d915850b4e55d847705a62cac55c456f902a297c4f789ca8517164c55e87c714c21bc43e942879522252c42d414b8296053438c428585160a1c145828508fd0a1e23f8287046903ce07987b109a90b360cd82cd157d142628485a9022208da0ecc1d91515101e7088b5d080e387a0ecc2810add06c655c845f03b206c22fdc3010685176655b895704ed16ee18489928b5b27ac508456f8b061d5c55e800304fe08d22b3c80d11d623722b2c747075e16ec11b4547958a298c530863904222af229bc58f11ce237a125c1fd0495100e2cb8a61080514ce56284c9158a084431c4527956e165c4a787c70bba16da290c7e71592079a144c205051113a61e284e392b2166a26ec233101e29ca267cac3084a1042252c809141112662d280030265120604284ce88ff11ac23a8ace88b310941dd43b59dd60ed43ca444d88be00ec049444386e60e22077c60f0ad6021c07744398a4214dc153442d862e0b4c55c430b81922ad437a84111572118437b8523061510ae7278e690cfe155c34484dd0ac90bae55b8219059e0bac2d84415956a15cc403440796ba28a44368e1c87d3199c367861e87bf2aec0b58679161e0b9a1e7cab7080e163409485ae87732ae437b85d084430ab411043b5958611c420c844c871f2b0c12a831715710d8e52784e0869300fc1d54347976e2b12193c4ed0ea22af2095c12b0d890c161828d0705b60b7c6708cdf164234220c5cabb1572062c35142ff956a00f417f43238dc62642126c24d157105b60b68a1480c7018c55a431d8a662b12187caa51569011e0238aba86171f7455c42f98e062ae2171caa3156904d61938134858f0c9c23f42c581c21db215cc7ad0e850ad61058362852b0d24561412f825e2b0a139c27315790a0e15c8aba84ef0b8c55b426591ae2afa12ac277158509461f482c6848b1164562421b968e2b1210bc0df15fd07ee2528ac483c7) (ReplayFast.packedGroup 6 0x205453087290d6121563dc86dc8f9312dc25342ef91220bba3e0c47f098612ac251472f880a21a44a64375925624cc3e087c90e421cba095c3750255214e29c8ab68fab040c47e40518d5e0e240288abd0f720a5a357c9a313aa1abc2634105820a04042f34605928e0eba1c7c477071d0c3e5b9830e880f391c4668dfd0be6101c2154281850204d22fbce471bfa38442f9842b0bae1f543f386428be71f5c3f045498ada18121f1c68907c50a061408a3c86470c8c55e442b9c8e10aa074c0e9069113de0828ab90dee15221fdc9e713450b8e4ba8ab90f5217441a689a30d2217cc2fb8a4506120b8c27b83fa90732b0c1c484f108211cbe429883889df2b0c42c885508ee13bc41c47298e5e1ca450e48538a3e27c442989ed051e294c4e2448395861064241432383fa0c8a207c1030202103a48bcc550ab920d670f8e09106923fe4ba86f491fb04041d548f595820c1c25983a091e325cc37648eb8312112a2b8c16b11bd0e660c28219017e0882178cac1060e12cc1cc41c39ade02fc6b640a781c203642b882f1064a0e9c25f80a682472b0409181c2839b172c3d685230c09032606380c90399237e20c8b3a90172af46a184ed101523664db85a51cf50f8e49e83e291af352c466c4ed1479232e69686f0917b0324068833d06121b6447f4681810a1a0245ac3bf1d051e4e6fe8792881f1ea4207453d881a14f2458c5df0785053e0078213029d22a64ab8116914b2a2c1408642914337fc2ac489d9a96079c5a4489b84321f1c14e489583362afa442c3db06bd21b655b894f0bba21ae3e386e88343068455d445188be114242fc65310be19c23f0cbd30fc2217e54e8e10909b2ad42e086ea909711dc5cc48458cda29244f48a12905f25d4510457d8afa2abc67a85509057165c3fe48238972128a095ca63103e04ac46a437586ea207e53184cb1395204e4ea86c5075e15dc3074275897e2af416782748de32e5451e86f10fe313b43f8480f956e31ac43e855c90132d8442080e4900f16cc420863a86cf16341b348059402190c341460f9582292c30740c5818a2a4455341fb95862b144ba81fb157a132c55d836305a907ee0fd8597156d07360cc87ad039912a61c384a8869b0d3455c47ff8c82081a3f5c27111ea23c411b44a9899607f425441fb956e26ec4dc89750fd607ec5608ab7137626e44ab8a088fd72afc56282050e96255c3f547fd92ae28220fdcab7137a26e44ba821b03f607fc2b147f3911a1ac23f8cd410b651fbe55e8d4309da352c45347ed9bea2f4c3f088911c2204b413f8dfd1692207a072c0e5155e33d45eb476d8c3a2d243b68cde88ab192c22a47eb94122b022bfc5fd0c821934103857e880b25cc20241938fb2064a3f0ce2d15611f767168b2c8ce338b433846579332195a3ebc9991c2d1efe3df86568f271efc70b47499ac628ea378cd6316710c161828d3a80170c1400542db85b634e2320c2db1a7517f616d800a8b4f169c2fe463b8b4e18ea30ec5a71a6d15f63c9857c86371e4c18d40e581ca15f22ffc5ff046504d609a8640865b06841964195832a2afa1eac95907a9137654884dc85f30be455a450f9112187213ac275157913fe43f84fe84d3143c55a41f992e609a20c1c1f903050c2e4a7830a81ab21ec06a4651929e253449344558c9a11522bfcb75147111563788a3883ef07dc67a830483ef15fc3a486510caa11542bf8ac303ee2aea22acd410fae11523ecc0e506351d2655e87491585115663580e508a919462bf865115861d260fb8aba8aff35b421987d908aa03946354521957a350c276852085030a0400e86d70afd11ee3a4847a8fb3002c69d864c8faf34ec6a787d68ca3350455e800b0c9e19342c18d2d1a7109e6264827886cb0c5c32842859c3a387c4b2836505091f565ae8647112204b432142b580260ad20e7cabb043205ac0e7411f820e047a3e6c1050202146437a8aba8f7b225c4cd8aba8f6f021425b820911f91ec64c486651362268a1bac11d0d89083e10c82cf0e0901de03b808d06ea083c4be45d5956e175458647af86120cea3d1cac308e209523c8c03d007617423beca4b0c711aae3558ac48b7316e45b285aa820f041c42d477992ea111224acabd0db61f1c24a419d833a11223b6c7e31575175e2eb8b5c8ed3004c006837105ed12a625b84190951191e5ae8ab3153a191a38ec71d15811d96545801d0dae1fb23b0cac10e3a2d5239dcac30a961cea0a0cab500f2050230ccb9116b112f65308a5c87ab165c46a42bf897a0afc1ea86188ea31ce449f474f833614f2287c8230a1d078e53181e28e9b118422f8ab90f761e4213dc74f04f62af218eceeb15862b140fe8f1707e61e54206831c8d571064355400993de1f2c53f80088e072b0438180548e87055c125471d87ca1a62144c289157d1c0e1848506812700ec22f83db01251bc61fa8b74832b065451a46ef86122c8a373ca7715851b3e4098a72822b045409946678cce39ba358c815122d1a86560837b0d4119661eb835e8caf195c32c8a9d1c29030e6b280c31a9d15463c985508c4f165c4ab8626858b1ea42bc8a4b05891abe53182d48ba721e42e946ad99fa2d8234bc3db06bd19265ba82051ad90f765628373094503ce4f880f281df13941ee80ee82a304e40a884d8890f2ad428a84868c73))))) (q (q (q (ReplayFast.packedGroup 6 0xc7207acac1149627ec2bc8ab90cda2b0c3d4844f168a04841a688690efa25cc36c814b033203d2080cac300a2062455c87a9034223b40cf8197163e086420c844f168a23041a68101156e1f1c2548abc820319b456083750af2292c2f683a7029627ec2b28315115d01ce560892f06e901465628ac31dd637d472d8cf5001631ac3ec8cfd10120c1432682190a3e29d42418ec300e63a0c02887e304aa1bd422f88ff13e2108c212807702020e044428c55036e154c55b85df017e21f430587c71ada15741f08abd1a861ffc2198b751692391c6a587bf119a12ec6fe85f31cce19fc2ab83fd02d6075c0ee81151cf626dc1da8f16836f2b0c02886f500e633d463587d919fa20247758a7509061f8c12a88ff05fa382403b810113e23a0c27e8ed11d86396c18282190a3e2b0472285811e2e0bbc67a8c6b0fb233f44048ac31dd629d4241807300a21f8c12a86f511fe0bf470487a900ee04045608f170b02292c2bc8e45084a108c1c0888518aa20544f88e8309fa3b447618df51cb60c1400582190a3e19b40d98719064a0e643ab8159157a35b42a6859d0aba22440db42ef99c22f5c5a48203018e2ee41cc8d6d09ea37d467a800b0b3a13b417744f58eba2af2101c3970a762ada080c81513e204041e98373156e281c3e38855157a298c234410193e22b0413285791496015418486050c1d01de29c8ab680a3337c55c80731d06120c27e8ed114ea3b0c5618eeb1bea396c67a800b18d61f6467e8809060a193428f881500ee01441c0810112ea108c2128203110a31540958553156e177c05f887d0c161f1c6b6861d157a350c3ff843316ea352c3df82811bfa1f5c42f83e11c8e17cc733867f0aae0ff414784771c1217dc78b405180ee120c40a8ab9158601444ba820304ca0f4c1b98ab7140e1f1c42a8abd14c611a21feca551e2e275446c879487c3227c2d1412b92ea2ae43368cdf1d86002c3ec8cfd10120c1432687a9158239142bc8a4b0b020c5c1d287191e2e38241928159157a350c3ff82370a9a195412b861d0fde1efc53684bb0ce6155c3ca89b71cf6399c5e987e1147e37f4096813482030e0453a8ac3088a134423a846b07c21ea455c866d020a0e0440a82190a3e15e4525887f10f6040416a87190dee23c44b98b8102d62af40eb84c30256076c4f98a0687c32b0455b87c7157a12dc2534297888613c43628545025614ba132c975102a19b410c87a9158215e452583a5064a1c641d38abd02be05640fe823702060ebc08e8935126e17c4531822304da12342b042038a722ada028c483157219b453a8ac30f521044268810500a225cc4b8819909ee1d9c2c98ab680a32054336812107a60dcc5038050824319b45608579149628ac18884730e32273c50783af02be047449a89370be2080c2004077957219b466f80731d06120c27e8ed114ea3b0c5618eeb1bea33d40058c6b0fb233f440483050c9a1ea428f89f1108e216444b87230b6a0a3c3738e1f1c1225d421188f1020a04841c0888518aa04045608e470aa62adc05f887d0f8e35b430e8abd1a861ffc03b412190b238244238e1f10ae20547418ec315863bac6fa800b060a193463587d9024228ac188814c82432b0472383730aa62adc32c80bf10fa1f1c62a8d6d157a350c3ff861d00ed04063be887f09ed01de2198b751a963c5c32d8281097617da039c483158608643d485cf00e6095417e86f511fe27c44a588150202247448d890710f22224446810710ca2b0414b894d17720f8422f83d30072147c2ce836f077a230c01f803b006608d4090850d11be01dc380826487c30f8455e4101890601cc40a894b04aa27c447f88fd157a04041b981cd10aa298c23443e18cf62f0a14bc0fb073209920e6c539156d04a62b883e0820327c42e78ac10af224bc52587030cda24b2039cab90cda173c2418ac30432147c4a5881500e62474447890710f222244468ac102021bdc1fe89f109ea25d421f812907a62ae433687a915ee131c4118a63103e2874362898502d6095c1a6862d03ae0a0c18081ee82532af4530872908ca0a5c46a894d0ae604a40e644f591122ae444685cf09ce13d21fec8891572223437b866d0dce1cba039c4830b9e2ae44a5881500e6147c3d4821914ea1dec48688ed04ce23f455e83fd12ea19b4496837310aa298c23444f795721bdc5d144c78cda0cd423489cb0256151436243fd8f5213441a6837506e612dc25343759582040c2bc8a4b0295099e40a8ab90cda2b0c4f8889707fa1c8c03486e712ea1f6c460803f02060f4c1b9814d0a5613c434884b90612186c1a1414d9352131a081cbcd158101ce241881512962ae433685cf15861ea428f807312ea040c40a894b0b9e147c4f8884f051e1b9c4938105125e0dd45608abd06e605345318468829b2f3c26c410391fa2af4081890b106224b41b9810110aa298c23441039296173c493892f158224a423b828f156e29543e5892280e720544a58ab90cda1ea444b84d111fa041455e8103121620f40398373096e129a039c66d158215e452580730e32142c56e8a0f02be053447288e10292099c56882231439040e2e78927125e2b041b987c882031ea408181010a9213da496c7a9158215e4525840f15ba056438c492986e623f455e88151296041c42a8a6308d1199e366866691fb) (q (ReplayFast.packedGroup 6 0x2d4015857309be0d220bcca631362208c4d14165943a298c35341518d8a13c207ec7f50d2102265a487ee80a3147c10c805103fe1b6c55e8ac301120594205819f158a1064351408981122b0c028877303fe03f40a8845f158a0dcc1e98a07156e182c30a830f06c20e4c251415182a201dc0b340fd80a21b8c37287750ee6022404f8e8315862b142c08e5b0db631ac67a87d919fa20243bb8d6d0afe1ffc5ba8df50f7e3c5c6a18abd1572337c18b8bd71c1229b47758a751d8603f4336881506e60f4c5038ab70f961f0c30a812112e221ec3fb88db11c20ba207ece45097619cc2ab8795136e39ec73387ed01fa06da03bc8ff149621ec3fb856b128e01dc1d741678dc6048455b415194ea2b1207ec7e7166d027e4a58a910ba5022656180510db62af43bb877518d6086428f808901fa06242ce809f0a762ada04fcac508be062439188ff0fc62b041e98373140e1b6c7048d6d1e2e1b9437181ff19ea29a40008129156e21f474184fd15820f4c1b98e5b0fb233f4404857f0ffe2dd46fa87bf1c8e12ec7688eeb099e027c442891681fb2b0c0288ac515820f4c1b98a07011238246fa877118d61ea428f88ed02a220545608ac503fe03f45348ab702f2185419a88d282a3054429d8ab682a31dd455c8eeb158a2b043368cdf07a60dcc36d8abd14d63b0c27e8cf50fb233f440487771ada15fc3ff8b750f7e391c25d8ed11e2e350c3b987710dca1b8c0ff8a690002075c36c8ab9140e20543d4894d0d9e1404493893312560544113822310a905460e789930c5a14641008987132a059c1a08ad102a2087c28841d79d062adc43e812b18aa2214212874a82532054548894d020e2194280885515d2298c0f1851d04ae04a2095cbd702560c1c2fb41cf957227ac1a681670e4220e4220892b12662ae433685cf04321ea4460834d0bda059c39082e2813f027c7618df514da391c6a18b49039e352c1d981b70ce6399c04f8ec3039e155c1d983e2839f391c6fa8d43157a28fc5e983191c9e2d747088dfd119a07ac44e408995822b0c02886db157a1dc46358cf50fb233f440482190f52147c42c84770b3e0f4c191808911d6073c47f869514aa095c3da86c481131b6c55e8ac5158229ac76184fd07a60dcc42889631cb631ac3ec87771ada15fc3ff8b751bea1efc72384bb1da23c5c6a187730ee21dd437286e303fe1ea455c8cdf11da19b45eb8eeb062a2adc3e587c310fa182c30a853b14d21b640eb88150ca2253428789330e4210a4531882309e202220ebce83110a31540958d4b119a37f42f98e67085619fc5ae85570ab21e540eb86428683088c57e409f958212cc04f432396be0d5c01f88c0862b2ae40008423168a13da183cd4b1199080e7338e1104050bbe1f48ab8843f087c3f542cd8d2212e435b42b7908e216441a42818cce1692132c5cf1582292c43c892f058a27ec207892484072d7473d82b683d337f42f941b7957a37d453687e1119a37f209fc3c315e60f6c4bb412b969204fc30e41218a76271a07ace6f1ce204541d883a903d1027e560830711ea0d5404f805f12bd03a65a488d6811319b4090849f086a1b144cf8309067a0224074839e80a32b146fa8cf5001631ac3ec8cfd10120c143268ac300a2066c6b684330312337c5eb87a9034223b40cf80f502560ddc0db80f51586014448e82cc836f3a0c17b8a7507a62adc503860b0f8e185455e82650972292c1c489750832108c2868213009e13f440a89e500ca06dc53189d5040509966fa800b0fb233f440483050c9a2b0c0cd8d6d08661ffc5ba87bf06ee0bdc2ef8f171a862af455b887d07a60f2c53a8ec31d06062466f8ab9032e3bac3d4826512ea106421184411da2196427e8c5507c218747238d4b09760a046fe85f70be6382454e842b16be0d2c5ae83410ab20c243218a8309d5099655e84b7094d080e27988d4836f20547688ec31c8e3c5c7758e5b18d61f6410989e514c6207c4e2884710b21cb470f8e090ffe196c5ba84bb14da2f4c733867f0aae1e544db8e7b036e39ba0eecb491729075e4db801d022a39ea0dbc4ed1c8e3c5c7758d430ffe2dd43df84bb14da2f4c733842b0cfe2d742ab8e11063a37f44db8a3d1cf6352c73883b31692057e1d681e6825703d4561805103122ae4336819b1ada1ea40d088ed032e2c7c7758df51cb631ac67a87d919fa202410c851f158215e4525836510f222045c287191c123a0c53a8ec302be25d420c8423074a2214192881518aa080c09581f90646215c11b811d06c1057e5618e83157219b45608a4b0e3216047228df519ea002c182864d0866396c10c8b4505aa0d34531814b02be2b0452587470e361fec25289590a51057e55e87ff05062dd444887bf14da12ec5e986731cce155c73d89b7063903d65618051033e065c40a80f5070e0f4c5038ab70f8e185455e88d314c611a2090c9cf07f5040655c866d10d21abc36c84b70b92129c55e40f5820237d467a800b18d61f6467e8809060a19345618051033635b42198189157219b43d481a111da067c0cb8b1f1cb62b047228579149616041b2871913f638240af8325157a1ffc5ba87bf14da12ec33983bb14ea3b0c07a8ac1149615e40c48ab903421ea416680730c0629fc53c834d13ce0fba07ace830aae03d413288471c3e2f4c7338e7b136e) (ReplayFast.packedGroup 6 0x2d42e484f6800f2adc2b9804306b618a448183cd15562072000cac50b9e01443d48abd005603ec5618001158215e4497840f0d72292c534800715821ae45348a4b125e15e456181a10f521a7433686f701a6048c38c86c500820524053881514c6287426c897501e501065608a4b158608dc1d287fb088e1f4427281bf1449001e55c86f504aa10942118703123a2c243094001800209544f8802b01f6173c0288041129a001c372856d0e8a2ada003c02b01f6014455e8ac3158a29d400086f5084609544f881cd00820f4c1b98007102a252c56288ff08be0f4c55e869d0cda1acc37b894d152222f4019822302e1001e40a894b04aa27c4561845f158a0bf407d85cf031625341198a9102e21a9428088bd10ca0e0c574803306060da4109800714f224cc328404191fe04c45dc88991541000655c802b0d3a03ec2e7894d00021b942b68745156d0006562802b15721a7440a894b10a603ec1b98abd020600ac04f878f1ada243453c851f00a2173c5628abd1586068455c894b0d3a205453a885301f608cc36c86b9020238244a68501152217fc26e83d31dd633d46fa80f308f2010408a804b00020f4c56283730252133424288ef074104a6122848b042623cc35d808712ee18bc55b410382e2298c234409f8a3e01442e78ac5157a00ac56181a11572252c34e881510a603ec11986d90d7204044a6850115220f4c1b989271266027c2e7894b005603ec55c869d129a2a444938ac514ea2b0c429837303422af4028851f0252173c4a5802b01f62ae434e894d1522249c49589330a3e01445628abd158606843d4881514ea214c11986d90d72040470485010bfe0f4c7758cf51bea27c423c81030f0a35b40208115009504a609481ff13d624cc36c84dd046620544a5866d158605c410f8a5f02f210fc46f817503a6137c1fc872082531a744a682330a021ae436c8815129619b40d08ac50b9e1ea414b843f0205027e3848449068a21941b4809f03fe001c0b8409f8d3a1b6440a894b158a0dcc2e787a90c2608440b881cf098d001e5628a6314be29442518739095612bc003404b9c8e211c70f8d4300161d5c32784330cb612ec4f78cdf05be33f455c8ec31e2e396c0b2867316c2027c32082071a962dd451e82b71bfa080a020c04b0081040e1e98ac506e6184c10880bf04b60f3403a86bd158a0e842518099011d040653a866d07a60dcc56184770d1a11240e9875f016b1b1427889a109720c243fa805f046e09640f083850e9a00fc1a1409f8aa22d22015c02b0a762ada039c38f158500ae562802b0f52173c02880730b5629a435c8ac107a60dcc48e85010dca1b8c40a8ac3122a243453c892114fe027c05a845f05fa095438a8ae90e462194233887506d2041c0b88871095612bc23f8a51064102d604f8ac500561ea42e7805100e616ac53486b915820f4c1b9891d0a021b8c37286d9124217fc0ff88151586245453c8a7f157a147c55c88ed016a2b0c3d489f108f21b9c3ed8aa0816b05c45318a5113ca2adc55089d502b22bec27884db0d1a2c741a2409f958a00ac3d485cf00a201cc2d58a690d722b041e9891d0a02000456186a1133501ce0158ac30336245405f8abd059e1e2440a8ac514ea173c48e890d0f52147c039802b1586066c5628abd102a29d448a891d0f520dcc04f8975105e134422187cd0201027e56283730056245405f8ac30b9e247448683d3079a2af410882cf1406066c3c4881514ea2484028851f05de027c05a840513e2041c0db40b587a62af41088ac30a3e08cc09483d31586022c22f81ad117901ce5608579081e292c0398103042e141c33587970e321794133814909a2260446f408b86e62b0c3d4851f011623b4133409f8c122ada015c7a900a2173c3cf86e5158a1b8c04f81d115861b645608373017e2534548894b124e0f9c1e6819b14d2204455e82cf15ee147c1778129158a173c55e87a915ee01443cf86e30dca29a40e882cf013e2b044a68a911296249c1f38ac303360dcc05f8501140629ac015845f035a0cf2015c66d0dca1b643718a910bfe24ac499894b14d2204455e8ac50b9e01443d4851f11da02d40f5817114be29440158223034e27ac09c41299572117c2ce872302510bbe42c857506b61cf41f588de82fb03ec53086d9171a105c42781310bfd047e07d8a61102a252c34e84ef1522253408f817d13e21de426e42e98b9e29840f942e381ca31aa12dc2cf017e0aa2113c9f104a9088e212842304260e1c0bc81a6843f12dc2534201902a298446987b90e6a2b520b2c7e702ca25e20b8c94d0db22152015cab900561a4c01f8a570ba2080456881710d96105411b41eb8f5227c423c86e70fb62a820ebc4b9134504e637186e515222ae43d48a69129a17fc28083d31326146409c8aa0834f2874531846882cb08dc0a68a51148a1d643f540b5896e1282045c7a90b9e1e7c53c8a7f11da02fc40a851f011613444ba80b502d61b7c0db891902ca19dc17780e3129905964a5881510ca25d43368211034d022e53c8a7f0cda084405f82a9102a1ea41a685d1007e00ac0b2816b0dbe022c36981d712ea1d4a0ebc211102a252c0bc8855139624644e8848d10ca096c25b8751011e128a0d3cab7154206440d381cf94c6208a0dbc815129621545318468816b25d40b288df14aa))) (q (ReplayFast.packedGroup 6 0x213c39582e1097e049453189bf1352208c33089a3133e25342ff89e90612236c022839f11de045402541258d62143c48e812482e32ad4560807b1586109421189750d5620541f2872b05c212fc19a817282471b9c560813115722b0c09f8ab5023e1034212842312ea14ec2ee88151296147c091866d0f4e0f9435d872b04560b84127807b097e05c4371869d09ae05ac4df82e70d62247435f4123881a25d42ee86ab0cda048c0b241739582272c53d89d509e612dc1ce4171929a08cc26e86b111e626a40eb416782622b0455c866d158604fc3558ab5023e1034212842312ea14ec2ee881512960f9428f885902ca05c42208b5f1336093c0d08ab90f4e1cac555879d06960cfc1a2803d006e0c2430f823509ba0a0c371816682e311dc33688bf0245059e10c832c82cb1aac50e8a6308d1048e0bc86dd02f2048a08fcac315821aac40a894b03c605941bd837906ee266c08f844482cb2b0425b84a6827f04c455c8abd17022adc55e86db0bba14ec3e380d28273205429d85dd0db61f1c53080d30ff20c2c232817d0e8d04c65608ab502622b0c0c4845f0076147c2088449077a108c2128ab508be094401d83e506e6061c1c68aab0576026c3e04131956e2b0c0c4845f092a1b14095cabd102a2984053c0a70821034e4a6859714c2100c0c680d30e8e0ffa071c0e310320bfa094c471083203f2091c28f0c2d047e4f882d910a9047653085950fe5034e4a680d282070b3c2dc41018bbe2eea07ec18908a103ce07985c1156d03ce0288001158603cc24181ff0db6293c1f98abc81e72b0c074c6d50905034e2c382328187191c72740778b4a396c32080c30caa192432d8a6d09762f4c3398e670aae01da068cabd14c218ca04fc51f02d61b7a03bced10b4a13145a540258422096a000cac5004a2b04000875b156d00060128ac10002055455b40018002170455b4001957a00945608a75149600043718ab70a7614e409086d9072e01dc3fb8ab910262422000c001004a2b0453a80510f5216ac07d86d9156e14e40688ab904aa01dc4f889c70e022ee444c8aa080032b0c0128a7500020b3c0cd80bf156e14ec29c80e91572034c068809e81a72b0455c80d101a503a605f8796813f2b043d48ab911da059c3fb887b102625c404f40d3902a292c2bc87a9157219b438c80d301d225d44b8897309a213da074c1b302b20ebc11b8127023a13ec09f83c507022522069cab90cda147c4f8884f0dce101406a84f681a31b64560869d0dee027c1cb87f71025032e6a180e9157902d620084cd0a61022e30e88411691022620685a8808731ac0728ab710fa29c4020c7d90ffe02243f18cdf0c3a1fba012cac500021ea402086e50b8e01441b982f707a600941e58959017e16ac55b8a750196164406885d502f6205453080430d8a2b0c36a88d5011625d40798bc30cf212dc27984a1044a0e72045ca61174e13644f886790dce2a840d48690804b2b1402085c700a21b9456186d5157a093c1e9800106e629d417b80bf156e0f2c6b681550b262564413875f19ea1b140128975096e129a012ce47158631ac3ec8cfd101215fc6fa8641040e2dd43df84bb1e2e2adc43e84fd07963b0c17b8eeb1a862af47418ed110721094211850d0d2e009462a881501162b0c1a5847706861b9c05a408b9c12022c12a829b14c611a2045c08b157102d6184869080832b1456180410db60f4c00080510f520dcc53a82f70796177c4ac86d5017e16ac07f80fb0db2010c5308ba709b227c433c87010dce03f440d404180822b12053c29b089101060008ac306e60bdc1e983cb12b202fc6b68c6b0fb22adc67a8cfd101215fc6fa8641040e2dd43df8a750a761b6429c84fd10fa177c7618eeb1a862af47418ed100a220543af86c510721094211865918aa01040ff8a691e2e029c3628ac310b20bf41a5881f1572208c27889f51211029e7048a6d014e2ae467087e304aa187431f8643058e27c46a58dff103e217c2518407072621ec02a404195862af453a8001156e14ec36c83730a720bdc2ef83d307962564028875f0d8a20e421284230cb2205405f8d6d1d061ea42d580411c1202d4098869d11be2ae44f88254816b37d463587d9156e33d467e88090c82081c5ba887d18aa2af429d86d90a721b1440a857f0f7e350c11980b51e2e20543ec8cfd101213f47618eeb1bea3b440698a6d1d8620f40b98e1f0d22242432986b31496022a069c0d51c8e12ec0958cdf044e207c23440b5957209544f8881f08d1029e53a8373107220543ec8cfd101213f47618eeb1da2027c72384bb0256337c12a83350535027e52587f71211022e66f812a80830bf455c866d158611dc03980510f52147c36a85ab0d1a11240e986f70ef2041405a402b9466077c26184a2800f02fc2a94001800e099400040078002001c37a89751586062422f872300a2173c5ed4007800217240038ab910a6000436d805114c218cc3b586c5046e014400086db0f522b0c19685cf023e1e7c48e82e8800f00042e480070a722ada003c00115722e044a5800701f61b644a68200800f00040038ac500a21b6c55c8a7512961ea4561832d0b9e1e7c2dc891d121a0b3c045400795722b1402886db14ea2e04561866d0f520cb41e983730b9e147c23b8073025e1a342248445020a25d421181d3000e) (q (ReplayFast.packedGroup 6 0x2d7c0ce893f006e00f411a82830c3d04de56080f314d501ae562813708be2b040c488150f46034455b89570e46216c19d82fb01ce10941b98885034e06c40354137958203cc53580e7026e03440b34137958a2ae433687a7102a2adc4ab8ac107ae039c4ba80f30846109420c8373110a1cac076800902f2075c4198a051236242c4188a69041e05f40b2813709722914524819713da2adc4ab89ad0316198417981d10465065e0df89a1010e0c240fa890f15221e1c37b81f911e2084408584f3016904de4f68ab712ae2b040428a13134616f418489d1026e26b40c5839f0f86065c17981c683af05e455b8ac106e6039c1eb80ed1572255c4ba817d07ed07462c985ae838f127c300418b902a2adc4ab89a9079e1b120becac102fa2114184868082fb19b4560817d010a06fa0becab712ae27540be868682f32adc56083d706e603b40738423084a1cac4428419157219b440a895712ea03cc23089e713d2071c4198a05106229a42a5820f0e4621740e88031127e21c40bc818b04221c120e8c8310832108c55b895712ea1434109824f03162a4437b81f902f9071e55b800901da20544ab8ac10e3e0fdc373819f1336084c03d82e1097e06ac4b081c70f861a1456883410612235447b839e81db177445840e78dea2b1453a81e101e6075c2168815008a2ae40e8866d0f4e2adc4ab815514960f6c31c8a1314d21bdc1dc83090f22039c1a184110e3e111452785e906c21634076824c83c3075c2168815008a2ae40e8866d0f4e2adc4ab81551496077c0f0837f06fa1ef442d8a75157218e437b83b9049a039c36c41e183ae292c55b842d12ae2ae43d3866d008a077c0e880f314ea2ae433687a702aa292c1ed863914261bdc1848791049a2c8c076834283bf2adc2bb858d0e32049c0d540ed83fa2ae433687a702aa1bdc3c883b912ae0f6c4b986d9094e0b544fe84f701ce090411f84c906c20fdc076858d10e619120ebc6f5158a2b041ed837301e6110c55c81d10cda075c50983090d01075e560837307b6021417841d188c210420e7c95710c503ce55e80f315822af456280450de606b42ec85df0aa503ce3ad8ab6808b03cc02241cd8a3e06b20dfc2cd13450236046860c80d72adc2ee845f0076062440a894b10662a440df88fb08c60ef439188ff129a16142c98a4906122c1c42e86ff00d506fe55b85dd08be062440a894b15220ef439188ff0b2621744b0887510e205e20d8c9731572117c01d8189102a0ef43918bb910ba06c41b741b78dae190a0d6cab70bba09da0d3c45f00760624068881512962b142bd872311fe24fc47d885d10e22c1c43a8309156e21142ee817912c214242c98bb91521065e1a0882c83172adc2ee85d9157a20544a589e913ce1a1c0bc88cf12c105f655b81c70a8616340d54179956e1f0c3438341139505d608985e682e714e4315862682e30f4c310416788322b120b2c85d170621820a7c69f1285034600080d0827f10940a741398dce2682098c45d04a1040e4b2836d04f9022e18d8cfd0206157404583068257292c54686c50dc1049611986f7128504563f386d70229048e6ff8e110bad048655a83db05f60e3208fcd5904f6355a011c023004228fa080c0d701b22dfa069c0df01c22dfa00dc019003628fa068c045158901de6fa81e8808b01140fe8ab7158601140ff8ab5157a1f1c069807708ee04bc08084d5092e108c34b4077956e047c55e831b19ea33f4081804516a614e470480d30f8e07fc55a8597102a298406880770eb62af203bcac107ae23542798f1715820dcc723849516fe2af42c18e830bfa35043278eeb11ea3b0c6fa807682030d9436a81011581047e55e8ab7008a034c3e38ac303fe2ad42708197033e1b542ef83c8820720fc2be40d3956e01140ff85390a76040c55c8abd0f8e17745c080d2822b28640f34103956e14e424a86c515862af4520845f0255038e5608209070e1d8204fc5890ad210ba037c4f311a9011655a851f008a292c0378ac314ea1aec04f8ab90cda2adc29d81550db2038c2308411099e1164211888481c720540aa8b530a7614e43be831108e629a409086f7075e16343d888d4813f2b0c37a88ab0675025e1ed83bb06bd01be0378539156d01be0228ac30d722adc29d8a6900de25d420c887902422c9433283a5046e19dc5dc88f113e2095455c406f808a1ae455b853b14d22d4c0378abd10f21bd455c87a702aa048436c86f70cc219741d784c1016a1854081406f808a1d6c0378ac3008a1ae404f8ab90f4e21e42f1894b0dee025c07189751182104204fc0451586117c0c4887914c220544a585370d8a029a04bc81514c214dc3628ad909b2211c33c82f480df2b0c2418189157219b43d381a1083211c452080e3168a1742022c0450f69012e4358ab6808b2b0c560804506e62ad428f86bb05ee02dc286874a808b2adc5608373158204c455c866d158604fc3558139156a33d408f840d084a108c4ba853b0bba20544a58eeb07ca37d40b3804b158204c455c866d158604fc3558139156a047c2128423081a25d440a89f108d611d421f816502d62b0435583e50a3e1aec395822b0f3a0b8403d84bf02e6298c4d888230946267c25784ab06120d14022839f10ce025c165823500de027a025ce09024606840cd8441133635b4127807b02e2) (ReplayFast.packedGroup 6 0x8c00d828c8123396c04842a38f56065c2c0837081230d040cb8e630121070e0e1855283cf0f4c55a811503ce18a418082a306ad0e4e06b873e871f173c2b6888d085d04466a18abd157233843f186428117350c0458abc821b1f5442e810d02210e362e6831486ab38241aa8df50fd10d167048b4106890e0e18d80470c820d2c4208074854700fc151415f86be02e40f48e6f1ce20ecc0af80ca86f722840614147956a170c0a3434f8b020d3a091ce0902450de63aa89dd0bf1076601180d303b10dde0cf821286eb2ad43dd8b10868b37d41a243719c8e2cf21b7c9b706a21a240bc836d01d50d8e72d836286db2a4c1b4817282ef37d45bb40e181b603840bb4133863604cc55d43699dc620da1b2cdff0fad05e677581788327194c0c943638ce2064a1afc4bb03250d563388672869f19c433a407580ea2a5a1a5cb49152d0d1632387dc8687191c728434196ba3942120c62b04810cfe1ed835e842f085c55b4041808e0102142c285158908461088ab6850f201c55d413f850e2ada00bc017027d0cce0238cf50aba1db41998aba867b0cc40d5433b96ea11540d54333972a2104068432f958601cc44a4315862a2ad2196cac1156a24bc43c85cf0653042456e4227844e2b02193c05115750c8e5608a4b11062a620ccc3970332282a064cab5158215e428380c915990166548805886431b5c3f3866e863f2b0c20486c884a30f441284319819a1da217fcd2d1576315418d8cf5026634d4635822b05fd0c562918740808f011c55d43138a4a121a187ca6105b90c1e4f886e684ff09fc51e430398aa2ad455b8c6b10fa18ea15dccf515762ad455b887d05750bfe46587e30501074631588c483031eac0e8864282c305840c042f78ada0eaa17ac7bb0cda0e9a179c5c3156d0a3e1478ab685e3033c066843a85df04042d242e98956130c25142e18b8a17043cc4197975e065a0c0c15703010616156818500490b764ea8aca85b32adc4a7875e859b25d4239427d910e09f2165c7e716fd0b1e6968cdf1a8218ec55e8ab90eca181a15fc03f16310aee62a8c6b0456201a0cacabf0bc2065215bcab50b821eb458842a796062afa0d2cabf059e069214bc37107a60f32143c5c1050d0a3e3158b78850f1f1c2c54285881a129a046cabd011a08d2140cd2d19be15f469a8ab901a20c7c1404283902a138a140ca3d110e34b43788a3d04fb0c9c08a427b978a2afa133c11b08010996206874e80b7016c11a425b840a086a128c3ed078909360ff81fd0ac509060bb85148447315455a8ab718d6088a115cc55101e2ad2113caef046d047e7048b7514da01dc5e98a3d023e2242112c8a70fe21d22091c1231c9d069655f81a5019e0a82111c87d0651087e3d58bb300ed044608883aa83bf21e40ef421792a6170c57142159586114c2094211929e1ba20bbc94f10f205da0efca6103bd083e27586ac826704cc2be42079112100a101c7c50f9e2b42100c84515a100ae015828883eb255c2ed853b05d507ae0cd848283c7398c5bf8b3c83c311ac5cc41df902a252c29b4175821a05d20ebc7310e66234a0e8c3b30229072640a88a8838f13cc35a413390821ab207ac0f5000604ca023c0e51082011a0dfc21901cd06c61cb87b2835737d43df41339cde39c409983b107522d3a0d3c3330d15065e7348e7c8327399c33e418b8bfa1932005c00b0c9905f6325864c82f33c5c2aa41739e2e123a0b6c52b037d059e4ba88de829f1b3c119414d9356053209bc01b050904c622b85ac824b0b7418940f78d022b02063ca67157d031606380c481e70d8c56140ed8b96053a064c0c91569039e2dc8abe81a301d42d3409783421de203dc45d057d01d62be861c80d71f1c2e0817280b30664092402b80562b0a023c19316c1011625d8674807b16943658280805700ac0738045007a0c5c17e8ab8808b1034562403d958a2adc0158a4b01ce25d421184250832034401e81890f5e251c02280e712ea1064015803d01a22adc4ab88790f5e062440a8a4b07b600ec22f8255067e1c8c38f885d121617ac43b834f0cbd011640a895707b600ec22f835f067e1c8c440885d06ce011201ec0e7083220540688423084a1cac55b895700560554525897515721e9c33683db008e2ae433687a701ce106440a80d1156e255c0158155149625d443c86b90bba1bdc02c8ab70056055407384190d721bdc2ee887907b619b43d380d1084610943958957149625d4079846113ce27a403586f7156e177440a86e314d20a1c548853503160a9c01e890880d7077c035837f042a01e455b85f5097e06ac0b685b080d7205421189750a1a266c12180310e4608cc19f885d0cba011202cc52b021609340c581df0dc60a1a023c35f012e13a44408a4f0922125c35d803106ce011c23086e7067e1c8c0e581c900b1011e3be86f70499011643b878a807b00f4377402b958a01ac23b8ac107ae039c55b80f3008a108c21283730e560cbc1e680ed07da0fc403a81890f3604c4286821300561e7417084bf0b620864226804680eb2adc0738423084a1cac56083d706e60cbc022813700d60f341f883ed01da11dc0798a9b0a1a084c03d879d05c212fc0d585b104322ae433687a7158225d41a9834b02ce110423082e7037e09844e989d50946145431b84ab01ee01d428941679572)))) (q (q (ReplayFast.packedGroup 6 0x79c59a81350f2607a402688a51ada08f4012404d9bea2b0c55d8477081a13f420c8ed11d86391c450837b06c6065c195868902f203ac0b98369152601341f883531cb6074c73180f509a501365618abb08ee103427e84191da23b0c1e98373079a0494027850d009a074c07a83e281b701441c9408f8432084455e4005800a0bf455d4005800a2b0455d808d956a2ae43dd8ac5158615ec23b8073065e11243738abf088a19b43be82f1074a2adc4ba8205053a2af4515821914c211ec2cb86c5108614941ba841d0a5900160028ac50aa6023c0028ac51176256455a85530b8a02341c9832706b5023655a8ac51586001455b887d19be315418d857d0c8231ac03a818b03862dd419888bb12b2154c2e28ab90cda3a0c3dd8599021e06843bd86f905a60ea455d8cf51da20ed44ba8ec300e6022c000868d157a350c27e8e470cae10c406d85930d8a1bdc34887f51bea0d64046410f958a00142a980bf156a2adc2e28ab90f76267455e8ab5158a2aec2bd8df509fa3b0c0398ac308ee33d40028ab710fa22ec1f68cdf18d60f4c0e18e830b3200f4237841116be11247688423033e266c109801c811f2afc1788aba811b190c1f4401d98aa022c6a1831b0afa190403a8b7503160cc43df8e4707d2190c683801d025a06ec0de808c807b31540458d4319be0c6c2be864100ea2dd40c58331156a2b142bd8df50f7e13f47238ec315722b0c336859908c209a476883e90c8607f41228d0703b6023a002c005157e00f45608073157500f655d8005157e2d945628ab5156e253c0a78abd04d200f40008392807b315466f8cf50aa22aec55a8ab710fa31ac1c1831b0afa19040c580051ada2dd4198894f1586043c2308ac50af613f455f80731c8e3b0c23b8ab90cda29fc53c8b650f7616641348ed100020ed46a180db01161b1432b81fd1cb600f43bd87830d3a1a7c04b84310cd2182411984f10d2212fc3178df5148a1c4c3fa81e902be20844bc82370c861b34450837b0bf20a8c731816b06a2091413985fb011d00f65618005157e2ad455c87bb16ca2b14336810f08c22aec134800101b607f462a8cdf19ea154455b887d18d60e0c18d857d0c82062c6b68b750662253c1da808b0cae15ec3628d43007a190c08a80830e960dcc1e9897502d9053e55b894f15860ed4520848281b72ad406c80db02161dec28b403d958a001455f8abb04d23b44561810f08c22ae453f8a79069a37d401e814e84d32b0c241841f06ee1aaa0a7cabf157601cc72381e91142030c0cb8045158a15ec27e8ec306a2396c731414781b60c4a087c005157e2aec55a8ac508de00045b2810f156e253c1c9410f800a2afc5b28a7914fe2b1455c8ac30cda2aec2bd8477033a11240cf86a714c612dc039812f070e1044211899b00fa0194087824f156a25d423780010d8a2adc4a78893121a248448e83d301da0c340b6830913ce267c342814f0e1e1c5c2b3865d028d043e55a8ab90f761494085851913ce043c368849f075609a438b871112561c8413884f885672cf41f04005956a2ae43dd8ac515860fec55d826503360bcc346832915862b1455d873d0846066c55c868d156a0bcc097866d0f762adc4a78005021604143c780291579001655d8ab515721eec5618ac5033611dc2248ab7129e07ac132868d040a0bcc1fd82b3158a081419a8ab515721eec55b82f3000a163439b89050d6100165618abb059e2ad455c8ac5025e066c23b84490e7a108c55b81eb04ca1a3410282f307f61b14278869114922914002823700522adc55c8ab50f1e1dfc53f834d00022ec433442b3957a0ed4159890d0e6d0ca65608579149624bc43c831106510ace55a8abd0b9229842cb894f1586066c17986c509e21a4438787170e260a4c31289f7046e0a9440687f5035208cc25e8905056500a6561819b07b10016002880d03520a6453d8029097e165c53743fb92ea1cf455d4393956a03741c943e59d861f941f243f995161eac1f5c12307c10fa61b28bd311420dec1f3c363032e0f9a1f1ce5b07c10d461958350834f07a43f487ab167a26dc731849d034d0f861958e6306a31a2426983e2834f0d445c581a707c10f9e2ab89b707cb1a241f1ca9307c305e41b4817301d50f5658a8a1c8207040c73141f3956e17740f942e985d22b12015c02b15750ea61d48ac285df1eac17782a287a31eac1b743cf9d860dbe76884fd06dd09fe3df827e83b32cf40ec837a878b16045a643b989e60f52015c02b1589083e66f82df157201dc5e98a3d0046034c107878083cb079411a43b5956a000413b427f817207a413f42f7956a00042ec4175956a1eec4a588150a4a042c0ba85e70d3a218c08782f715210ec670481231682065c1b1836e83a3252c40a8ab5020e04342b68a90820b2adc08281d08113022456143ad902a2ad42e18539104a05921d4c40d0b510e961788073084d0e7e3368a4b15861fec1d2813108210d56704839106a90e3655a892f07190e660a2829c82072cf40818122823f2dd408f439788fe09521b8cac308be062439141b383660b7411b434192ea1d4a172c2cf05ca02fc3cb42cd9586066c34682cd0e7909fe3d5836e823f01dc13f811e80df2ad4292806e860b1c84134400b80160a36099830483c32b0c22981e080df18ac1d5406b8b2e255c035806e8037) (q (ReplayFast.packedGroup 6 0x1d42020c01d1586252c40a871f04a9007600e8029956a170c55b401d958a2b0c00e8abb0336022455d801d156a2ae43dd804d0af224bc084802914960e345618ab514c217240ef86d903d606ca014cabd003a00a455d804d156a24bc2bc8ab90f7604241e3804110f22054473811b0851010655c8ac315a608f4336819b0d8a0814020405194aa207c3d0404d803a12dc102802915760174029805d003a2aec56181eb0052337c67a857d15a608f40288ac3033612dc102879915a608f411d8017009a2ad406e80df0a9a035c2d281eb1c8e3b0c6b78c55063619040c587ff16ea396c19e80b906de31ac3d5808b00ed014e55e858f14c2252c40a80530f7229ec11e888f11f2019202ec01d1576017400e8abb158607ac0148cf515a608f40288ac3033612dc102879915a608f411d8017009a391c56181eb1ade396c62a831b19be15f4320818b0ffe00145ba833d1a863b4427e8ec31572382455a8ab718d621f4045807707220d7c1d8818106dd017655a8abd0b922b0c0f580051296205402f828f00b9017e2738117156d01763628a61129625d418784d9046e19ec55b818d152225342cb853b02fe0fda029cab5157a17245308ac30336252c1528ab7043207d42cb81c9040e2e84232894c80a3298425b894b102a2ad455b828f0b2e072453d888f0682019418784f2809b22d41e9805307b100a65628ac3157600a4206878c8053007455d8ab90052007410280bf15862aec0cd894b156a2ae40f5800105d60aa411e866d009a2ad400e8ac3157200140f580010cda066c3dd88150a4a05d44f5872302ca0744089869d0a31013636280408053027c55a8ac303d600043dd894b0052013443c83c711ce099a026c4b7013e035c06e8205017e2b0c0cd894b156a07ac00082eb055208bc11e8815009a20c44198051152229a436c8a630dda1ee40b5888f04de019425f88f914f5013655a8ac3000a07ac000894b102a216c076804d0db205344d68661129900a60148ab480a320cc4188a69156a09b4135816b097e23c41c78232808320543a5833505360102026cac3040a02fc0cd894b156a07ac00082eb055208f433688150e3e0106222897506e60f4c373816c803b2ae455d8abf156a1eec4a58815158a19b400e8579071a24bc43c83c7048e15ec525839f0d720c945348abd05ea1c640fe812702de1b1411b814b02920de44788199097e09ac2668a2f116623844f789ed040100f65618ab500a203a4000402994c22e042c7850f00b1007655d8a7518aa0c6c66f857d0c82062c6358ab5156e21f403a80051ada2dd419e8abf1576031c7238cf5157238245618ec309fa053c6fa8abd1a86022c3c981e90fd20d8c0fe86ab1cb63b4400e81971cc6001c1a883b3022a201200ec0051c121fa466f8ab9167a076401180d309d62cd2003c32b06a21a241d98179140203ac048836c800b2aec17e8abb158a2ad400285c505e6154c0468ac0800b2aec0468ac5000a2afc55d8ac1000e2b045618abb08ee2b140028abf0336099455c88bf0cda2ad43dd8ab7129e007412b857305b218a439b839304320d2434789331256147c1ab8069089607bc1c2809712820c2417d8691043a273c1018abd0b3e00a200ecab7129e2ad45618abb08ee2b140028abf03362ae445f866d0f761cf4097844912ea108c00e871709e21b1408280291579007655d8ac51586001455f873d12ea2adc4a784770336099455c88bf156a1eec03786c50d2200745628ac3000a2afc55d819b025e1cf421183d8803b001455f8ac31576066c23b84490e7a25d436284f10e1e2af45308597052608dc40681a911a9001e1788552800b2aec562805f156a01cc56082911176256401e8ac3158a017c55d847704aa2ae400e819d1bea2ad40398ac10522017420c8ed118aa33d4099831b0386001c0028ab7144615fc66f855110fa31ac020808b0cae350c55e857b09fa3b0c7238e830b320fa40db804c807b036c1ad401d9bea2b0c5628abb00be11dc12a8ab500e62b04148805d08323b442118007000a2adc5118abd10fa22ec1f68c6b0af613f41e981c319ea337c7618e830f52166434d803d08922d7c00e899a818f037c06b80dd156a173c16c805101e9017e02f82fd1575017e063805f01be035c06e8ab50b9e2b145618abb03d6000407acab5156e253c33740c795722aec55a8005158a03d402880010df2031a04fc88d013d03d602f8ab50b9e03d4481839281eb2ad402f85cf0f521cdc55b405f80be0bf455d408797a62cf41f3405f95722b0c02f8ac1062e2aea02fcab91586017c18b8aba80bb2b1455c866d025e222c1c3805c80bf2b1455c866d156a173c1b9805f158a2b0c206841912ea0f4c1b98ab5157219b42e780051576000407a8087009e05b4346870d0d8503d655a8ab719be315455d8ac50b9e053c0218d43157a2b0c23b840d084625d41e98ab90f52001403786c5009a0a540ce84490c22266c387890906121a8202fcabb00bb2b0c1698ab9156a1ea4002847708221cec5a286e500ba21a408586d902a1013e55b894f156a224c2e789d513a61b1428b85150a4a1f2c182404d956a2adc43e8cdf18aa0c6c2be864118d601d40c583311bea1efc5628ac3081a1b1467a8abb12ea0f4c1b98e47157219b43d4846108b6114c22084f1134205b425c830900be) (ReplayFast.packedGroup 6 0xd9c53184cd12ea22dc45988b900122ae41b883ad10a9002615b8b5a800f051c55a4005957e2b04003857b1d860012003cab50b8a173c2a94005800a2afc55a8ab70f8e001c12a88ff13e21502003cc550636000469682db1ada31ac55a8ab710fa011c22a83f516ea0a0432b8abf000a2ae45c087ad0f8e2984560837307a6391c7688ac309fa281c2ec813f01fe33d428f853b000e20545308ac1096e2b0c55a8469094e097c1318975084a0a6c16e82e700d6067c4644007858e0d94004894d1d06002c4ba89710e9620a4311867905a6001a005ca611c8e3b4427e8ab50a820b7442c8006801320542cb8a6111a5001e5bf8e091682021a002cc550636000469682db0a4205f46b68b7506622b041b98abd08d2298c5618e5b09da350c7238ed109fa2ad455b8c6b10fa011c3c08a3d0cae001422f818905fa01dc40a835f014e27544eb8161057612641fc40059da233d47238c550636000469682db0a4205f46b68b7506622af42768d4318d62ad455b887d008e1e0451e86571cb6337c1818a8b00ee0d7c27e8df506f600140cb8e6301ba035c2d28350800b391c62a831b000234b416d852102fa2dd41988abd09da350c6358ab5156e21f40238781147a195c72d8cdf06062a2c03b835f157213f445080c3032e398c1a88007076604541114001800a2b0455a80010b8a2b0c55b85c10b7e255c55f8abb03362b14150842704322af44018a610b2e11ec421867b0cf206c2002cac5156a00042e280090aa5000640a8ac30002001455d8ab7158a002c4ab859b1579002e55f820503362b4c0d28427047608fc06680170776278a002c001158a2afc0048ac3158212dc10283730632154c06789e280032b1455d8ac3000204a455c86f9083200745608ab50f5229d42088461149607ec33682f910d2268c239877d136629a426b84ff0465000601e8cf500520bdc55a800100722b0c0c28d6d11fe0dc40c4845f000a382455a801d1bea315418d81330ffe2dd4536800b067a002453a8ec309fa00047688ac10af239143d48e83102a2adc635887d12ae022c449810d0fd201dc362812b069e029c2b7855714a21a240bc80eb02e60da454989b7078a048c59e811113d22c4a014ccf5005100f655e82f680732adc4ab83928053315466f8551156a00745608ab900120e7c53a8ec3001637d40008ed10b02391474180051c122adc63582f7008621f44ab82b70706350c19e8a6d06420e4c11b81350fd201dc1a7855707ca26dc72d87aa803b2aec561800906e60f4c5038553017e2ad43d4801d083211c40fd849b0252010455c8277072619b437c8b45157a042c2e883890d8a00fc46389a2803b33d40028ac306e60f4c5038815156a00041da8393157a007422f818906e223fc42e80390dea108c0fe8335014e270437e86c502d6086443b86ff077a05c425f80330231007662a8009156a2adc43e8c6b0aa602fc6b6837307a6281c1da808b1a862af40008393005200240fe8553017e2adc55c874b12ea315418d8c6b156a21f40238641031608ac1c18d6d16ea0cf41b98a751d86007472382b71496228c5ad401d80ee0072014c37307a6281c1da8abd03fa0cd455c8ab500020e4c55b881514ea00a40aa82b70d8a00f445688dc807b292c56186c1062a1b6427885bb121100a60048a751d862af42a980bf1ada315455a8ab710fa31ac115838316ea022c6a183730636011c320818b067a391c03b801d99be2ae40048e83000a315472d835f0aae0c744db87ab032e0ecc09181150c8500260148ac515762b0c00e8abf03d62b0c55d801d157e066c55a800906e223fc5cd8219059e150455e4009803a00245608ab50af221e4497850b11c6239c67a8ab919be1eec1ac838d0aa2042436283af009e00147048ab5001237d46b78cf5051a04cc1a58b7514da002c19e8ed115762b0c55f819b040a0a9c5608a4b09fa1604722842715a60b3c158822f047e00f44ba86d9094214cc4fe85c9116a25ec72d80cb17a6064c0d3404f957a1724026c6d9061d00f640a8ac3061e13c43918050803b00245608ab50af221e4497850b14960c8c29f8abb12962b0c40a87a9065a19ac16289d5157a00740fe838d01921c641d38149007a23c402682eb0332066c0f584bf11a2270c1378299112d013655a8009158215e43d48a4b065a19ac4978879157614fc00e80c9074e0b1455e81fd009a1be40df88ae809b2ad40048ac1149624bc43c80c9157600040268609156d01360048ac114962ad43d48579065a0c8c43c892f0dee016406481f8803b2ae402a8254801300a45628abb003a252c5618ab500120ab4102804d04f621bc10c82eb156e2af42cb853b14c2210c33c867b042e25340c64009957e002455e8abb029d013600e8185157a053a020c03d157d002655f8ac31576252c0fe86ab076a2afc55a8009071e164c55b40099ada0c6c67a81330ffe2dd40028e09003a2aec3f1800919c21544065839100160cf46a18abf156a2b0c0fe86ab00023b4472d84ed0af613f4761818908be252c0638b3515162d041a2836300822a4439188ff1bea2ee45bf82ef0d060d0c731800680832054561871f04a9002655d8005157e2ad456181fd0d56000400e818908be252c40a8ab7018e013c4498009008220c4419872311fe029c3c38165103e294453c86a70066))) (q (q (ReplayFast.packedGroup 6 0x66c29e8ec31cb60dcc72280071d06160427e82fd09c20a047688df504fd001e0128ac303362ad455b82f3000e0dcc1df8e45009e00b429e847700ea22fc18b8041007100b672d8879156e2b0c0cd8ab50b0231ac3ec887d18aa011c320818b000234b41fa84fd1c12072467a8333157a350c2ae84ed0f2e0a1c4538ab919be2ecc19e8a7509c201dc1aa8ec31da21eac6fa83510fd2398c0918b3d059610da003c02510f22ad44978ab7129e2b0c0cd820505e600740268087158611dc03a800712ea1cf2003c03f040a01340128879156a24bc55b894f1586066c25b83350682278c06780330836001c346802c807f013c102804d1586066c55a82f3004a2adc18b868d062200e4067850d035e11cc58882c1007d021e40a80810106106421184250a1a1784019841b0dd62c44362800b066a0a6c373802c80830c444ba873c80172b0c0cd8ab505e62adc20d8b1110f224bc4a7800b102a08140268ac303362ad41878311157a085423086e70df6022423a82b10556021a005c0390082002c55e4083956a2b0c0cd8081102a21e4497894f0e9618d40d78897009e298c1ae81070a3e2b7436289cd139611c41ef408192ea18d444b8a63046101d6561819b157200cc28680fc807f0ae404782a4807321e455a892f0836109c5888abd01c2089a016c3110fbd0096561819b040a007455a8ab715820dcc25b83d3012a0cd41a080250926096c3a583dd13c6108c2128243019e00cc4f083cd083600a4184802d120e2534003866300720e6c346803f066e2684547848680732adc40a803900ea275433b89c480eb2adc07a82bf090d00b6560830113c22b0c0cd802d00ea066c10a806e80eb0e740418235039209d435840398322274c4f8813880532b0425b820507ba2b0c1b983d3079a02540cd83a1042a01ba012cab50b8a0bcc2a9401d957600a400e8381010201d45608ac3000a2adc0128459019e00b40198ab508362b0c2068975040a20544ab875b06ce2af416782e1084e2c44362856f012200e40b38159062202d44f389e907de1f0c26d409193e220ec37381f081171bec5734033819e2ae41568801006608840e0851a804b00046968c5506360b6c55a8ab710fa31ac02383f5005200741bf837d010201d47228ac11586001410288150eb62af46a182cf0f02022c00084ed114e08144fe8ac31cb6160418d8d2d05b6062c27e8185085a009466f8e09067a0ac4155830301722ecc03b87ab1da20ea426a8ec308ea0d444bd81771cc5022e43781950d8e058c11c82290a8e09bc25f87fc805300740798aba803b0204561808b003a00a420c846d088900a6045801d018202cc05880af156e020403a8ac1158600141028ab507522aec0a2847f0b6a1114373818f12ea108c55c85e106222bcc14e82b7109a2e4c40a800b107600a2045c081042a2aea00ec01d1575010e15589a7004f27cc176401d81162adc040807515822b0c0028205009a009c040807515822b0c00282050832108c21285e101222ad403a8ac11586001421184250bc22bcc20c8ed1011600046968c5506360b6c6358ab710fa011c1fa85811c8a062c16082ad05620aac4d38ab919be25ec4f98a7101a20f0c1e68e5b00ba001c1f6833d1c1202e43ad8abd1a8637d42768043060629b43f38bb317a633d42ad801c81231bec14f800b1579009e26882d50942009c53188150152225c04680bf0eb60d8455e84bf059e21bc1f9822d07a9023640a8ac1000a2ad4579808d05820ab41558ab913e60f0c3ad8231009e001c014408d8df620ac55e402980522af2013c42d10960a9c28989f307da0f2c01383cc81172adc03a8ac101161d6c55e408b800a081425684c30945022625c89850946298c053408795822bcc5078909014e0c245318b3110cd0206561800503362aea027c0d7009d01d6561800500ea066c55d40759586001403a8423084a17842a9890b06e6246c55d89130682081419a8ab7102a2b0c2a98419040a072435887b906162af425f8a9114b2109c0c282cf056a0b0455c850d000e00b4362829909b2183433b8a1880eb0014102874a80df02ac04c80a1028a2c2a003c0d9000d01ae04080a3015a2b3a034c02b0001017e5eb81dc80bb34b4453827d044901660cf802c806b00d40a1405595820f5c07b405383da0792002c00515862aec20c84e101e6067c16a84cb087a2af402986a90ec5014e560875b156d013e5608879156a24bc06e80df044d01365618045881a0d1a002c0051575010e5608ab5125e21e44a5804195822ad41d78bad15b900f60c183ba80732af40fe86c5046e2ea4028402988e61b1440f8706802f12d41424005800a2afc00b8e4500163b442c08c550636000469682db02fa2ad455b887d18d6011c1fa8d6d16ea2afc039833d157a13b46a18781147a01dc022801d05762a2a00ec57b1d86160427e8123078a0d4472d8e62802f2afc0028073001615ec761837300123a0c0008c55063634b416d817d156a2adc43e8c6b008e0fd46b68b75067a38242c08abd1a8613b43c08e5b147a0d541c88557063a26dc3d5834505762a2a005cab712ae2ad42e08a6102f60a3c2ec813f0a761b6416e8ad9108e2e4a004cab712ae205455a85c110f2002455e817b10da176425e83af0a760132004c879156a24bc25b807312ae20542bd8469094e) (ReplayFast.packedGroup 6 0xa2418b80011ada2dd419e80b91c1237d45368abd09da350c27e8ed11d86252c1df888f005e27c455e81fd102a0b0c1b98ac1149e040409b885514c609ac25f840111ce0ebc362831100a213440e5869308b100be5e987ab06a2398c59e87e9147a1e040728c6a805b1354373845906221aec0188ab70a3e26d42c985af11c60ebc31e8b6a801700b412184590016031455b402d89fa3b447618df500322ae40348ac505120dcc56083171c1216047228e5b149e223c0008d6d19be0b7c69682db04661b645c08abd1a86148417184ed06762adc3c080b9164a28f408f87e90f560d447318b3d16fe0c441838bb8803b160472d82df00d234b416d818b0a422dd419e80b9157a13b46a18e09158a2adc635859301ca0d843c081d5147a047c4bd801c805311d416f80691a5a0b6c0c58ac5000235b45ba833d017213b41618df51c121aec1718c6b038a1e0467a8d07147a047c5eb87e90f5616cc0818350804f2b141b98ac110620352010c7250e4e234a00fcabb158a0a242ee8ab68033000c55f80011589000e0018aba802b141415e874300c1002605d8058800700540018abd158a006448a801f001200b455b852710da06b428f80210c522b140c484e114c2090422f86f50cf211244ba89f11289008602a806915821edc1eb8085057a00ec35d802702421cac3184015805a00645628915003e005437a84250a1a1cac0a0400983120eec22c80f312b613540b58008803f000c55e802d039a061a00ccac50002000c55e802d00d20af400c888f10f22234488891f11122b0404283d7156e149c0d687c7003e17bc01a850315822b14000802d0d4e298c01081ff049a1c042af4021958a2b0425b8085057a278c03680b700c5007e0d1861301f625ba00cc003157a072455b4003800607f45624003803e000c034807b005a0f5c0428421057a2b141b98bc9096e11a40198279005e02ec07c809d0369000e0ab8019005a2b1400184b9006602ec02c80930469007e014802c800700b456087af10f2056c0a9815702ba0af40c48a1309a225d4211899f0e56275401c83af0006024c11a4019805a01a415e81890032007c010884914fa01840ae815309722b1425884ad0f5e284c268802d158a108c395802d00fe0af41ed803b01f204f409d8396807300ec0774037816e1e741dd8ac4806701a415e8ac50066278c286803c80672b1403c837f016e01c41248253094500b6562800580020012014c03b012600ac15e845f031206e434a884903fa2b12013cac1070e1c72012cac1096e01f415a81c700c900560088015158a143437a8aba803b1eac3f482b2801727c4222400993e22f0a003c63d01e100065618abb000e2b0400082af017a066c0458ab6800f2aec00080bd06e606d40158085040a0abc5e483d7096e280c16b82c90012000401582c3017a0dcc0da8085040a0abc5e483d714060c0400384530672263404e806b048900261d180a50132144c4808007800200ac1578481096e0dcc10280bd000e00dc018823500ae1e942868410800f00ac04283d7055e24fc4c6804900b5000655d820515862adc00380cd06fe00243b48ac10016001c06680090ed22b042c08e451d06315463580011a5a2adc55a887d004a0ccc102837f009a3b0c3ec80470c82062c1fa8e5b0eb62af46a184ed0576229c5d9833d007d002e1f98ae68013001c1bf80cd00260034561819b040a009c561819b156a08141798025000e0dfc06680150026007455b8081010610640048ab712ae298444d82dd03be038440d4009957a0b941ec8ab90012002a013cac1096e0f4c04a83dd052e232410a806e804b0814003837f009a033400a8013001a2b0c0cd8ab5156e0094179894f004e0834168829d157a2ae410c85970d1a16dc0148041048100a6561819b156a081401282f3000e0334013829d04320b641688ab90d1a004c0068015041a2af41088a6106fe013455b8ac1005212dc1e98341052e0c244648337046e20341dc40279586066c102800706fe0334009800d00e62b0425b83d3012a0f7414b88c9042a01ba012c007019a1da45608073000e0334561876915820dfc1e08959002a004c006819b156e083455e88150b35001e561819b040a2ad455b8025000e00b4026803308ee01d418b82a7004e2b0c012803308ee01d418b802d000e2adc06781a507820a0c55e40278a1a278c0f081af096212b401c85c500860b5c013814480870a9416080431622263c1ca82cc807309441cc403398aa31ac55b8ab510fa33d42ae80011a5a0ccc003802d00723914102804d1d863a0c01285811586066c3ec80470c82062c1fa84e1042a013c561819b09c231546358ab7156a21f467a855d000234b41998007005a00e47228205009a3b0c74180250b021f64023864103160fd4019805d1cb61d6c19e8abd1a8602e42768287043e0dba027c50d13c61c2c22284d1112e28842568a6308ea2ae4046805d017e0cf46b782ff1cb600fe1aa807707a100e61028ac3096e0f4c4f089e2805b001c74180250b022b0c0cd8c6b0fb22adc55a887d18aa011c320818b000234b41fa83730702391472d802d039233d41998abd1a8615742768287114e2ecc19e807706aa1eac53a84e1079d00b60008d2d18d61f6455b8ab510fa3154023864107ea2b0c012847700ea0c5c6b78b7508aa)) (q (ReplayFast.packedGroup 5 0x9c56280690016007455e801700421ae42c088791cb6006455c81fd19be0b7c69682db0a42350c4a58ed1058625d4211842515561cac00384bf00e214344cd82430062085455b8b250b2608cc33180251c8a12dc042824505d213242668b29116e22cc04d8131127d001e5628423084a1cac4ba80011ada006466f82df00d234b416d801d0a422dd46fa8ab90512008418b8e0914da160443c8e5b004e002c55e801709fa07dc3df8ec303fa350c40a894b1da20f6c00f842914120d8447385a1066a1c1c72280b9005e067c01486bb00621b9c28f8ab708e616bc3158006805f2b1421284fd00322af40fe84ed1a8600046b68d2d19be143401b8c6b1402039467a8bd30f022f5c3d58a3d10160faa016c2d513fa1d2c2088a6306c213243b78e45171202e40168a3d023e1fa43d583511cc62cf4500807f156e21cc0b4402d99be0b7c3c08cf50d5900960348ac505120c5c7048df509da00046b68d2d05c61e0451e87e916ea07dc3df835509fa3b0c014811f0dce1eac18881e306a100860348ac50016007455e81fd102a252c16183db003e2b0402a8699096e02143a5824505d20cd4180839d084a1324555872b01322ca410a8453033e266c1b580370bea141455b823500a612fc12e826104960964010851f0dbd00864698067004a246c1a986ff039d007601388151296002c5628289003e006455c8a61005e00744ba8423084a1434395824f00e22e0416e8a91097e143c50486f7046610e4012401d958a0a244a5802f004e20540058001003e006455c82d5003a2b0443c802d0042075c2668a2d06c21c1447288e10d721bdc39a8a7f01ce00cc5e1402d80162b14144894b005e0074560801f0d7200b2019c9ed143500b643c8a61102a252c55b804b035a14ec25e85970f8e0ebc4b787d2803b2b141ed84b7010a1d2c3b1820b0412038c17d8879003a0e8a013c00b158a0a2400c8ab9083211c416a894b09962af40178b45006600d4005802d063e00640138ab8805b2b1420c82d50996298c1448ac1043607fc0164035958a002c20c82d509962af4531828910f207ca019cac101c6086a017c6bb039900b61458ab6804f07ec188401d871623a42a7881708f9002e5628a4f07522b140798ac5004e006455c828906e62b0418b894b149e20540058ac5149e01a41448019157213f47688ec3058637d41b98ac1062e16044a58e451cb600046b68cdf05be34b416d811d157a350c29081fd005a25d426a89fd08ea00a41dd8163003900b656280191572252c1b98ac1149e0efc1db801f005a2b141b98ac10b02391472d801919be0b7c0348d2d05b6062c08e85211572) (ReplayFast.packedGroup 4 0xac515862aec002800700120f6c0068ab700060f0c05d850d001610b400081fd0eb62af2001c005000e2adc006800906e6000c56081c9157a07f40008317085a2ae43cd850c80030004002400985120012001c381158900060078abd158a000455f801100060034049802b1576004c00b84230a1a0cfc00484890029005e0088abb0312117c2234013884a060a007cac500022afc0088003001a2adc562875b03922b041c0874b001e1432008c02b1a5a337c16f82db158a37d41ed80011ada00440098ec31576001c741800d07862adc63580bb01ca143400583f506761d2c7228e5b0b0202e42ab875b157a350c18e8781136e047c3d54013808a2b12008cac5002229d455d40119d862b141b98ac10b02396c722838119be2ae40158d2d1bea07dc70480011ada13f40088b7514da06ac05c8abb000e03cc7418ed10aae1a240bc80eb02e60da454989b70f562f4c03b802301a6006c51e84eb0026350c67a820e802707246368cf501ca017a008c2df05b614841fa81c90c31003e00780110cb10036002800d002602dc1e4400b958a2b04071874a800f009c56280690016007455e801709fa0a2400c8ab91bea07dc0008d6d19be0b7c69682db0a422dd43df8ec303fa13b46a1881512963b4472d802110f20c5c2c08e09005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a000809000000040000000000004000000084024000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a000809000000040000000000004000000084024000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a000809000000040000000000004000000084024000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 74, 77, 86, 91, 122, 174, 204, 207, 215, 229, 231, 234, 242] 0x404a000809000000040000000000004000000084024000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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

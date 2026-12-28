import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c629451883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe0dba24c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0x11f88e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfbdf025c)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb5563234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722c454889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12a8a4)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x107607262)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe65c5250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcd593242)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x101dfc260)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdbdb035e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec59893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19626c45883) (leaf 0x10d613266)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe35bf37c)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a473869)) (.fork (leaf 0x1422744d895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x120890)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xfedf63ea)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb956b236)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023e470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12b8a6)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd85a9248)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10a60d264)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb155b2b4)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x129822)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd159b244)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x103e003fe)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11e88c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xf7de825a)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12689c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1578fe))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x10fe18268)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746689d)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec568ab)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x144858))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe25bd24e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc758730c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf23e2)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11b806)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xee5d5254)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd65a5348)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459833) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10960b264)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1d239c728e3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xe75c7250)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xcf597242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x102dfe3fa)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc05792f0)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xf5de4258)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xdcdb2362)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d459895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x10e615266)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394668c5)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe45c1380)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcb58f240)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xffdf83ee)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbc5712e0)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x5)) (.fork (leaf 0x1762bc5582b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf1ddc256)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12581a)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x13623445883) (leaf 0x133836)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da394718a5)) (.fork (leaf 0x16a2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb355f2bc)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xea5cd252)) (leaf 0x1181d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x151872))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04262)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d88b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc3d802fe)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c45788f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12e82c)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdfdb824c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b3))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a432)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3546689d)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c629c51883) (leaf 0x146685286))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12781e)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc6d8623e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfc5f13e0)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb6565234)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22e454889) (leaf 0x148860))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xed5d3254)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd5da4246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459893) (leaf 0x152874))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1328b4)) (leaf 0x1f637c6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xce595242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de39c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbf57723a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf4de2258)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdc5b1360)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d4598a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14266)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe3dc037e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744d895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xca58d240)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xff5f73ec)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xba56d236)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10c16d) (leaf 0xf0dda256)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4e891) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc598a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10ae0e264)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239471865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb255d2b8)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe95cb252)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3945686d)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd1d9c336)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x1318b2)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc5388f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xf8dea25a)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x143856))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdf5b724c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x110619430)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3545a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe2dbe37a)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xfe5f525e)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb8569236)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2b45588b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xeedd63aa)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x124898)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762d459893) (leaf 0x153876))) (.fork (.fork (leaf 0x15224444809) (leaf 0x109e0c264)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe7dc8250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4d897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x122894)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1035ff3fc)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x72064)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b3364)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x134838)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846c8d1)) (.fork (leaf 0x13625449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba36c668cb)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1288a0)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a2544681d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x121812)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x130830)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbd5732e4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12c828)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x15587a))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10ce12266)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb4561234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722a452889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xeb5cf252)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x123896)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c456891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605262)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc4d82302)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c45782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef25c)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14e29451883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe05b924c)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2d452895) (leaf 0x2b7))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x11161b434)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x109145) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe0dba372)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc658523e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c45782f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfbdf03de)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb5d64234)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xecdd2254)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x132834)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe65c5388)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1025fd260)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x4f01e)) (.fork (leaf 0x1da2b45288d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xf45e1258)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdc5b124a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x10d613424)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(prev h 26 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16228448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe3dc024e)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744d895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc9d8c240)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xff5f725e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb9d6c236)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023c470881)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10a16d) (leaf 0xf05d9256)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd8daa248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x20238440861)) (.fork (leaf 0x1e62d459893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19226444809) (leaf 0x10a60d418)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15229c52889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1298a2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3946686d)) (.fork (leaf 0x17e27c4d897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd1d9c244)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x131832)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xf85e925a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227448821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdedb624c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x110619268)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3945a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe2dbe24e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f82e)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb7d68236)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc568ab) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xee5d53a8)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x124818)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10960b414)) (leaf 0x1f637c6d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe75c738c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1035ff260)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x6a054)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12d82a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e899) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdd5b324a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2cc52895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x10e615428)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846f8dd)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x128820)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1005f93f0)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c71867)) (.fork (leaf 0x1422644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbcd722e2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x85)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12589a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19623445883) (leaf 0x10c611266)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea394718c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11a804)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xeadce252)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x123816)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x105e04406)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc4581300)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2fc588af) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1171a1) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdfdb836e)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2d452895) (leaf 0x2b5))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x11161b268)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12789e)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfcdf225c)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea39462865)) (.fork (leaf 0x16e27c4b893) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb6d66234)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4346)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xda19426845)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x108e0a264)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc6d8d3)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xe6dc638a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xced96242)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x102dfe260)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda19422825) (leaf 0xdcdb224a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d459895) (leaf 0x15687c))) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x10de14426)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba354668c5)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe45c124e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17a2844e895) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcad8e240)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xffdf825e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1722644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbbd702de)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x20238460881)) (.fork (leaf 0x1762bc5588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf15db256)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd9dac248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10ae0e41a)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722a453889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe9dcc252)) (leaf 0x3a03c0700d119c32048050)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd259d338)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x105603262)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc357f2fc)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5382f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xf95eb25a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x144681286))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xdf5b736c)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 4 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x17a2ec5a8b3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689510))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe35bf24e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x120810)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfedf625e)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8d6a236)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e478881)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12b826)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd7da8248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19224444809) (leaf 0x109e0c416)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe7dc838e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd0d9a244)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x150870))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x103e00260)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x73066)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf75e725a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12681c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1b235c6a8d3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121892)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1308b0)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x87)) (.fork (leaf 0x17a2b45588d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x142854))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xdbdb024a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19623c45883) (leaf 0x10ce12422)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb4d62234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12a824)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b448831) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x106e06262)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x11f80e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11620c05803)) (.fork (leaf 0x1de2c45788f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xfb5ef3dc)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16629451883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe05b9370)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2b9))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x111e1c268)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f42eac0d901b60f9a2ccc90d11f60e1a2cbc96b0eda0efc3b8459584ea09c41f0458d84f209dc1f0457386d20cd22b8c2d105aa1cec3f3426384c609941f3455f9bee381a232c46518a115162328c4e8a871194626454188ca312a29fc4651891106e20d8b688a7b106c5b3453b88362d9229cc41b16c514de20d8b608847108c5ad453588462d62299c42316ad14762118b548a37108c5a9442988522cf228cc429167514562148b388a2710a459b450f88522cd2284c00b1659141e22b8ad48a0b115c569450388ae2b42280c457159d13fe0ef8ab2887f10fc55144fd887e2a82229c4531529116e2298a9288432a1422d842114ed13ee22d8a72841f2574107410f92b2043a03ec95d00f901ee4ae807a89f323ec21b860a89bf089c19a44d186be0da44b784cf8a4a168a25dc5a70a2e15b224ec4df09c225f224dc407085e1d24212447d81a2258a239cc630db63192232cc450002311a231cb3f0a3e2d02230c6290c5618b431783fb0e5a1cc44be445f83aa14bc30e445980de01a222ac56d13ba15aa21ecaab155a10e621c896488532cc42048b3288472d3c2988b50883f2cfc4d78b40883b2dac2a78b6c88372d742068b5e814311f40508966818f2c7458d8aef13522bc2061cb0501862c1a005c00b162e2c1458384170016109c22b8b17018e2b1456a8ae70016115c0ef8b17018e2c6457e8aff15de2bc45718ad308be2b0a20bcad9134e2b6a063cb07160a2aec4ce8abc80171184063845715ae109c5648455157210fc554841d0836107c2118429082e002c7028e031471002e0058a46882f105c52a44298852297a211c42314d9107e20f8a7c8837106c546441d887a2a6a063c457084e077c21f845315d62bb456c8adb15aa2b145638abb157a2ad45518a95018e108420e8a7514ee29c453281e114c5031e5428a7f1502031c22c446188ae109c0ef8b0116062bbc578845d15ce2b54563845f95662aac4cc8aac88bb2bc45778ad913462b6a22dc45b14c21014531445b883a299222cc4b112c5115e565840b1599109e0ef8455156d077e22b8459084e108420e8a8715122a0453a8a7714e229940ef8a6288b3114c54b4457887e2a9222ac45508a610f454c4455887e2a9a229ca8f00062a4221fca9d080e2a7a21ec41b084e2a2a20dc41f083629ea20fc423083e29aa211c42908462972214c429087a380c7008a36887b002c5224429882e294a213c41b084229e220dc41f083629a220fc423083e296a211c423084e38046ff8a34884f002c5214423882e2942210c41b083a299a20dc41f0836296220fc41f084237fc6fe8a328843002c520441f882e293a20ec41b14ae107420f8dfb1bf228ba20fc00b1479107620b8a4a8837106c20e8dfd1bf628c220ec00b147d106e526841792ba2922005c9591475002600489db0015105600489d90015104e00489d70015104600489d50015103e00489d30015001e00489c500150016002898d000d1036002898b000d102e0028989000d000e0028987000d000600089850005102600089830005101e000898100051016000897f00050fee4af895b12f10f9e4ae895912ed0f8e4ad895f12e90f864ac895d12e50f7e005895700110f76005895500110f6e005895300110f66005895100110f5e005894f00110f56005894d00110f4e005894b00110f464a3800a879f251400543cd9282002a1e5c93f00150f2649e800a878f1bbc00343c58dda001a1e1c6eb000d0f063748006877f1b9c00343bb8dca001a1dbc6e3000d0ed6370800687671b7c00343b18dba001a1ccc6b700050e4e35a8002871f1acc00143858d62000a1b9c6af00050dc6356800286bb1a9c00543578d4a002a1a9c6a100150d3e2a280068693150c00343478a82001a19ec53f000d0cee29e8006863314ec00343178a6e001a18ac535000d0bae284800285d3141c00142e58a02000a170c4ff00050b6627e800285af119400342b588c6001a155c461000d0aa622f8006850b1174003424788b6001a122c459000d090e22b800684831154003421f88a6001a10ec4230005086e21080028433107c00142178836000a10ac417000d084e20a80068407104c00342018822001a0ffc40f000d07b6206800683d7102c00341e98812001a0f3c407000d0796202800683c70f8400141e187b2000a0efc3d70005070600383d5000906ee00383d3000906d600383d10009061e00383cf000905ee00383cd0009057e00383cb0009056600183c90001054e00183c70001054600183c50001053e00183c30001053600183c10001051e00183bf000104ae1dd800882530ed4004412787660022083c3730011040e1b880088203087c00240ef84360012076c215000903161098004817f07b400040b583d60002053c1e90001020e0f3800081030794000406b83be0022033c12900090196080800080c7020c00240618102001202fc06700010176032800080b7018c000405980c2000202bc05b0009015602c8004809b015c002404380aa0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc44b0804d006e000c014802b004a009c20287030e121ba40ec851712c907660ec87bf0f8507660ec89610e121ff44b180d70d321c0c3748219042e25a416a87f50de625bc38e86d712561e5a10bc9690fea085a10cc6990e062584250849f043225a423a83e30fea0b64170896f092a24ac10d471792ce152c33246e38fea25ba10bc7d112de14bc495861b043e085c38b83fa84370aac311421986e625a416a86f30e3a1aec1b8879707f627bc37141d98e06258438486e90ffa25a40ec88190fea086a0ecc96112c601fc06b81d905aa0b444b3854b08f61b74332821905c21f141f147f586be0caa10dc70312c21ff43e182a90e121ba44b7821b0fea0aa41b986a7043e0fec35d86f30e391fd61f1851112c91dd63ba896a8e2f12541f1421b8892086c353449592de14ac172871709291fbe45f832a8fa3086417083e28f8b0dcc37987e887270d84195437386e60e4c38e478f8f2227bc3c747978d760dcc1fd84450f0d1ce634a84470bba1df238dc5a70a9214342b54717917e0caa0d5c1ab12cd1bc6190897a8dcf258c0e780d68d830d7c19544d186ce134235bcdaf082236c2340c9bf035501fe4b181cb01ad01f66bf8d81112622541fd401f81ae258a00cc02b0052006445c832c8033007c00c8451004e00c44b08035006600dc0018029080a01f400c803112c200d4019803700061014339805512c901f603f899b00f912661fd86c50ee905f640886a681a31a5434c847c80ff259c0d6868100aa259203dc9631336034202ac7fd0862126200cc0270062258400c87fd009a00dc01480250d6e01fc0be801f88a2006402a801f003600ac0128011001a01ea2c2ccdb19e105f64b38961133605f44b186f1035513366a2840f1a8d113e6e8844e80ff009c012802b005200c401b804d00321adc4b087fd00aa007c00d8011001a1c5c4b18451133601ee03f807a86df258c0e780d0842327441c3407d803201540158025003e006c008800d00fa01fe360807f06de0842064c96906ce096a00cc0c91032006224ac4970dc21b9a249c7971bb5113e3cb8dd885330a644b54019805200ac00c88b906590e6623784a2841f152429586ae819715d42c2856e80331f1406480cb089e00cc0188961006e1a5424980190dd2145c4b24019800600dc01a803112c2032422780cb0f8a12542498019092e0fec123846f094500660148969005600641af832a803300dc019803112c2032422780cb0f8a124c37484cd000600d424a82a900322584218896480330fec370896f12d21f1406480cb089e01540158025003e006c2028011001a01f4353807f04360e6400c86e7042222fc10746e790ea25ba1ccc3990dcd133639c849309991b861e083c50e3513362ba85850ad1126621586ea892f0ec41d9871a892b125424c87d113c613320bcc179092e25920fec1fd12d9125e31586248927124c24b84ca863315a418c856685530aa4370433b868e0cec2b247d1892a126426546e18dc20fea3e1c7c312c111a6234842486930d2419e85648f8b03240188961006e1f0e3fe87090ddd03260198035006200dc014802b0006101406487bf92c21c0c3fe870912ca10ac21886ea8dc31b841e1871a8193258c0648451006600d40188037005200ac0138003080a25a416a89610ffa1b744b381ad0d02128423a849f0e061ba44b285110dd60f8c15a86f30ea21c741b8878e8ed724ac3b5429b88f624ec3f342998532272414d46e185521b823dec5a70a1a15ba3ddc5a90b451e862d485ad12f916266bf83131b0115e62bc85890ad11e7e6e2839d1b8d1e5e6ea84131bad1e16379875d0d761ae23c1c52f10dd1e0634a877c8d6f1adc4b047398e72258a2f0c5e10bbe0f8a3bfc65911c11df6491876b8a5e186a385c75b0e15083e107825c8e971d4c3588925076a188418b83fa8e7313144f884c68e6f17742ed83e28ddf1bbc4b0471792c219cc23684a08e1b11d425046f992ce05bc36546b78ffa1be433986b68e171d641f147098cf62592381c8b906590aae155833b07f516762cd8a070b391be64b38961035a11f4378c6810ddf12844f8849e8d83097c360820f841e1b6e36d896e8ddb0ad41fd46eb8dd2144428b83e307f61bcc35d871c8dd3159c50385648dcf0b941f146e585e2272417946e3856a1e3a370c3bf07f51b7e3c78a250f1106465f6819117dd1b764b086730d6d1b4645c83308d9f06b44b3463b8c7625aa365c1a912cd1b263af85dd08ea1092363c5d91246186a361c75d07c51b064b4825f1396096a12fc25f12d11af635f871c8d6f25843fe847b094108a6114822307c101ce039843b12d51ad64b682ed05ea019c18783e68c2308bc30846b387ea16ac2b743b58f0e0ed43c646b1924a186a357c4090ba2144428545b58b6a16ec30b46ad8a56166a354c6d70f0d1a9e3c78a1b0f191a96490873f0f0d1a8e2a4860a8d4324cc47a88b712851a7e4b888f1121e19c234ec6770cfa25f2338c97111d2289c4724659905e20c41f1464f92ce05d40a481a8894b12944b0464d87520e02321c80d101e25f230bc7970c2d190613d827d07c118fe4b789150daa2234438463b8b2e1dc430bc79b07f512a6254896086c7167c2f3896f06c60cd2308c22b07c1182e29588310a15179e2d28a030b3d0eae1d483ab0c41178e21d843712c2) (ReplayFast.packedGroup 6 0x432438c409027a0484082478580021e12437c40708d11b2620386c882f305bc0bc445f8396117a305c4090c151a8e20486a28c9b19344b8486b891a173424d40d792c6015c02180d68c131f8c4fb87ea835f259c0d589b7035d181e4b2860913d2181a1c4c38912e101ee03d80d48dcb1b944b6420f9062083a042c40b01090e1e1c3897087030e044b84869871225c217fc2ff12dd181630289648c07180c4b248678c122592355c0070d550a5614a896a8d73000435c441188222312431c87112dd218643c896e90bf21cc4b74413882624c242ec86f12dd215643b896e877310541dc40b981722582250c4a112c1127e24f89608947128c4b046618cc2259a32ec65d12cd119e20584668ee71dcc4b5476f8ede25aa0f7c00103dd1dc63b8896a8833000c20c4823881e208a176c2ed12d9214e2048104852f0a5c4b5429d853a25aa16dc40f05b5151e206854690a3101c03440b38166258205ec0bd12c102de05b8960817702ec4b0402f880a00ba110c00504410bd617a896c85e30bc44b642ef85de25b2179c2f312d90c1e183896e860b0c144b74303860625ba096c40d0259142e204850a84b309644b4426184c225a212bc25712d1213e4728970909b23a44b8400980122522425c8e112e1198e33189668c0318044b2484991d625c2423c8e712e121164718970819f033c4b140cd819a258a419c38312e119960d78966836306c44b344cb8996258a212c407084913162628962898f131c4b1465f8cca259a32dc65f12cd145632d8966877b00241de44538b5a22ac2b544178a2a105c5928b27163a2c6c0638833082e2c940638b1b163a2c9c26d8963160e2c2c57a845315b2028456d483392c203844b18b0516162bd4229850395b2122c56d44179066140c5838b05082e140c5828847106621142298af715ba14043e8843d09fa116c40f84fb14de264c53848478a062c14419896115e22bd44228452882f2bbc57a841708a5211656c808f15b5210e0e581b2908334240128d0a907f259c32e8a0b0cc120f64b2843711f6147c300483b846608e41f046a584160824352896e90731f8450e87e6906f2e742d78b9e8f6700241de40d381a6258a267c5a7099d0c562f383150b560fea3d7c7af0f6625f240fc81f1505140e2818b0e805700ac6e5483580563722419c503162110f621e8aae8fa31f4455f4267996e099c65c482d97da18c45f7479d9a121e74685482b80f220444b148298ffa00cc3f186f507c5209e11d82350fc5209661581d5185120865fd8bed13862fba3a2c209060d0da61b489688e870494182469b86c21422349c8f511e225f2284c333139a0caa282c7990f2a25f227fc73f0e8612b63268970887710dc21d8961017a264405c449192da07ec1ca82ec88bb1134358445786ce04cc19b41d58d26259c0ea869b12c510a64b381b90355109e0bb817507c1108e297859a883f0a8c3ce896a84bb09744b4441b92da0d041764301860225ba1f2c40507c9077e293862b0c3d030e3a4874507c5030665b826f197102a63f28a210fc1002e20f88210836108c21f8b4d0852141427f800b03be109c22b8b2d16362cbc56c845d01822b6c56c8b1d16362aac55680a909222582060cab3158e030c56d8ad9163a2c6c55d8abd018212b44b140c395aa2b0c5698ae915fa030c58944ff89fe2b8c28480c715f1141628480c70a0a2bf458a800b165d208620e8b76883f2e245c38821083e2de2410c43f169214d429e8519883a2dd221fc5191042140c58a843f0a0a2bfa410cb2b0a062c3c5828b0716522c744d58b1a8a0710fc57d8af908ba114e2108ade887f108427f8ae48843140c4108825087e114c40f8420904b10f455848218fa22b0240fc81f12c62a042018a7e903f29fc0298a80903b30dc0038c38903731c40028c72902f31fc11d8c80902734ec4098d38872f25b46cd83451b3900ae4b6802b1b8e0e5c6e2402b805625c240acde7082a37a2283cdef001237c2282c4ff15d2141c3e88427158913fe2828815087a13fa40ac7d1158510f65558965155a10f4039896088e725a46328c6308e608344b747f98a5e1a2c31147d19576114455e47c596362c743e1c4f309da0fea363c52f0d161b1a3dfc40b07cd1ec61f8856e8f4f14942d0479f8e3e1c941fa83b107f51db61cb88c707111d863038964863735fc18d8d8088d711ac1f583e48d5b1ab41f145ff8bfe259218ac59b062a167a26fc35f09bd0e5e1cb896c8ebb13541fd44a7894e25820d4c96702d605240e581a88e6b25b41a182ec8e130bbc361c30f06220f9a34cc09101260f8231bc72b0e6a0fea11dc23b12d113264b184c904821312319c76d12d516f61ca838a8b7713ac4be44958f621ed41fd43738fd227e43f5410d821a1b92170c333139e0cb20d6c967039e04c40d6405380a625a216cc0d707f600142ea419397da064c5f7425b99be1d8467041d989ea13dc4be40558b7a16ec4be404d8ebe1b0a01bc6f307c500ce3ae8032806b0dcc019c6f30fc500c623a875f0fc500ae6e28dc70f3e23f44b540298c6e18cc4be40278b46278c2d040258f5a1e9c1fd4019806600d40188961009a00dc00180290056009401384050032076406a87030e121f0c02a89648437096c4b4421997462ee210bc79113da1e2a06ac0d512c5076600c8033006a))) (q (q (ReplayFast.packedGroup 6 0x345469249d3846a25624e8c967039e27360a186ca93930d7c19a420b841607ba37cc1cb0df127162b381ff0ad926fe4fd8568937316ac2b449b79aca26ce6bb8d86883f107c1f349af91fa204c249889b0a32113c29e41ad835a259a4d5c30b12f5131e0f58213098d06b60dc81ac92af05bc4c289ef12ad26a631683fa934f072c4b149a38a9215341f1499d979a2f824cdc71f142e1c824ccc42f08491bb64b1844d0f1a0ed437684ca932718b431049918a2e18024c6c62d088a18824a9c96107e61c7c4a9821313ca129a4c5c42b084926264b386cb136619924c3c3f50e3e08542b443e987d20f924c2c5230c56188a4c1c71d04021c9224cc96b0c76185c21a849893030fcc26a84a692ff185c1fd86c50ee525e609c897786860b824bac34308ad25ce224842492bf258440283f712bb258421b867b0941256e0a1832a92b3050c1b3832a8387259c0db81c30cc9255e291817892ab14bc226892b0c3519ce339891c921b258c04f81cb01990e76486839d12d5254e109820109450a1630082850ec125463368716929f19b44a28666929b149c311494b8cda24762a58666865f0da419740ff872a247207ec0ff01fa25ea330c515141219824a4c3ed07c9155e2ab855507c5251e2ac832c826b04d41f049458aa615441f1494387de0f924a0c12110a524fe4b584350c0a0b5c3b8493d828619b42a7865e926318945028620925f0e741ca8846887310e44b0491f83aa0724330491d873a211248dc1f303dd244e0b9817107c124460fb81ee921f047c4294807872a0e2a1cec39d12d91206196834112d90b162408424847f0b14403896a847b08f411f83e09217171c4b2490999fa337c674490592d61fcc31946a192ce152c33686628cfb0d0426f44158ff6105433e86a0816f258405e8997016d24061a08227066123fe6af8d749143357c6b845419aa634c42a048979a1a347a442c51d19fd220e6728cfe9103339467c487f997a334a239c473194d21f66488ca6903b32446564817903a205a43dcbf3181121e65f98c0e90ef146c5ee487597922f72412cbc917c5143e2878bb8812302445ca481b96fa2e5240ac091171d200e5be8b8e8eb714fc44b8d0e8a7f14744428cfa8a3b14744418ce68a3b13f44408cd489fb13f44128cbe89fb11cc40d8ca888e711cc27e851d0a7e316a239c473192513f635b84fd10fe308235bc6b710fa302a35bc53710f62fd229bc51b10f22f7a28dc51b10ee2f2a28dc50f10ea2eea287c4590a6e2e9222cc0910a362e4220ec4070026163422c4091872e10745bf4069880e0244037816d00d111a63ad842b080e174c224846883bb19f420a8803116e241c4a1411183ba0442210c4211141116e2108b0b08b6205459143978842143c35b8b0c80570e5c0154899913200aa44ec397113923f644c889c91f335f46c648f79af63632475cd7d1b1523a66bd8d8a91cf35646b548e59ab235a2471cd290a8923866838d1a919f341468d48c59a0e3462461cd051a31230666d8cf2917f337467848b599663322459ccb5199522c629d8c9c88cb305423248af982e1192456cbeb17fd22a65f48bfe914f2fac60048a597822f52005c00b1761228e0058bae91432c2c28744219142108457048a195ba2bda283cddf0a0d14f66ee85068a6b377c6f145199bba378a20bc417173113ee20b8b968017105c0058b9a887f13ec5c044179142146429e8535082e10fc5a548a189f62e1244fc4fb1705141e6f085068927374c249402b9b8600aa44ecdc1005520d66df8834913736f441a43979b320e5a44ccd97072d207e6ca881e9027364c40f47d19b221f422a2cd370a89150e69a8542899b34cc26688131a7d13362668d4a912f33dc442cce311073344440ccbb104b329440dc473191d14ee630853a8a73317c29c453398ba14ca40bcc590a3911ce29f88171036315c2398c669037206c63a4817902e320a232cc2708c9144e61285128a03308c280481d983e13f229fc87f0a7e207460e88251859207640e8c3a90ff301c43ecbf110f72f6c43ccbc710ef2edc43acba10a6f2e3428dc41d16f5143e590845a883b205420e85370a362d0c58f850e883b10745b7481596121ade56e8af2887b29c421e455f94de10f2283c55f0a0e20546f645078a0e37d22afc55f0d6e20546f546b78a0e37ca1cbc6b71b5a0e5c6d146b78d6e36da40fc81f1b560e5c6d0481f8d6e36d23e8c7d11b520e5c6cf47d18d6e36ca2a2c5451026350a2a2c4cd1a9d150e2a188131a81150e2668d4c8a8315044098d3c8a8313346a4453b8a7615042398c6e8a83206c63e453b902e322a29cc5390a7611cc636453b903631ea29cc817191114ce299853908e631aa29cc81b18f114ce40b8c868a3b1474299847318d114ce40d8c768a3b205c642446588ca14744128c348a3b207462145138a8a144c4128c328a27207462045018a8614044128c308a03207461f44fd8a8213f44128c2e89fb207461e44fb89f614ec20b8b470a6513ee20e8b7288b7116c29c851d0a262d1222dc41d16e110f628087d1087a13f422d84fb103d20666d283691b4d0b5640c896305aa25a216cc44d12c6114422282d88f2f0dc43cb4105881204fc08f810490e7259c09c84288f4f169c3d347b18b561ec2235c407010e01e40344405880a11aa086c96d0622) (ReplayFast.packedGroup 6 0x2a82043c08701120f8255cc313064625bc1f3889315712b763668d6495af00cc3f186f50bc1048e09181be92030d9c48042ff92de0d8417f4ad592de0d841824ad3891e12341f14ad192d607e44cb499f819a267c0674acf88a21e1a4a0c13f12812b3649288ec90c30da41af896f12422182565c22712d1265e4b5829d132e0a5a564c68d0c35032602880c890bf25bc4308a0310bd2b1e025807a958b145c1fd4ac38dfa18ca21cc66f086e1282039c07308712b0600183e6881f103c4bd4abf8b9e23ec4764abd8bb2248c4764abb91f6180255cc00307f52ade36b86b88db31b5c36c4ab580a2258a559c47b15631ff43f146d98db20bfa557c9670b9e19b441f466192ce07542ec8660955b1b5c36c830695571ffc3f9829495530f8c32c86d70de61ae254eca9d12cd2a9e0ea8622954b1b543c54aa3890e258a36ec96107ee1b72550c92111d928ce23d84871466258254fc2d507692a7634586a080c311f403080cc9537123c026408f811e122c4b14a998e4a260c1e183fa92e7120c4b943af92e20ebc3a988468ebb134c3ae4a4181ba037c4bd4117822e214a080c10107cd283e347894a870725c41ca83828eff25c4491877e841b08344b44809818e0e5c42a8b0490032004404897c91f3259c23d893b107d20664b6881911f120562318b8b14822bc440a88370431281e40c8a0e935f20644d7489990322262471ca0711c515066a88a070a811f4640c87d0899b281c266489f88c6227a40bc9ab102d14ce4d585328a7326ac29c48b1935622c227dc46309f510fe231843e812310f42318090882f118c20b451d887a26ac231851d19f111ce21e8463135611ca43bc463087a21da29bc463087a14da29fc43d1356118c29f44fd887a118c4d584fd19a52a5e21e846310291ade231843d0d6d143e231843d0a1d1166231843d08b10e5e231843d072d031e231843d018d146e231843d0a362f8a452c00b1149221623189ab087a221247ec81911f900ae40c802a913b206444e481f9032207a409c8191025239e6a888e691cb35444724543940e150a2a2ca071a56151254acd511aa91b366a88d5683fb1b340fe896a942f048c4294141827a05041f0474d92d60f8c3a686bf0c65263e0a4814b07c11dbe05d898f01711d3e3b78a170ee11d363a6874f07c52a4e4b1808d01a52a461b38145065529963fb8a6480e701cc4b24a8f92e21764492884a951b11143c54a8b924614bc3114a8992d60adc14c44db963a136c58d4a8792ce050c0e481b0950b19ec2b34a8392ce072c0458664950310f42318459106e086253fc7f708f21f8a53ec6f514f71fcc3f14a79869604cc1984a77994625a46628cc714eb099c6558c8d192928d66608cc304ce323443e4a0b8926226c2278a7691471874506861a8b9317244b2455f86be28d2005c4631146157c5c5816314ea002a2afc4fb0015058e0b18b7888c7118c4b2443d887a0fe42af49ab9356282c4b54a079a5e34b4503880b9016258253bcde50a0d29d621f841692ff25fc4b54a738906111c2124a2192ce022c0e78a20826f022c09b803894e304e41af833694df12142008942808f0d7c17f4019808e00640174a6d857e0b0c4bd41ad92ce022c0d646d38d761b4c35c4855963a038458d43b7876e2152535c2b7055929a604c80970fc528be241848507c502be3f98a2e815702bc05582948073013c01c49e5877e0ec43c84993924a24b44344039807200ba265c4cb03ce13124c0c96109aa0fcc4c084d993ca128a220c4411325135e26b84d912f926064c0896094cf25ac3668a65886e18ca022c019008a00ba437c44710dd1bbe4b0867b07ee1bba531c34512d929860fb8a5e87771c7c1dd871c9323259433d899094bf08240f74a5d87860ecc3c54a5b82020a9c1f342018426080424f43b7876e217252cc38d0715295e4b381b902721b3a52ac13906860cb24f6c9ed0e49294e226862684d309a41f34a5187520e2a527c07900d129362d38517097627842b74a4b867225ea4e6c96703922732524c5a707f5291e492844d0f0d23e66bc88f9135e29166c38d890b1235b46b94a439ae6360a301c9650c5a10d4210445b92ca19dc31486068843259430189fb0c09031e21080c708b529062af83f9087928fe64a8caa8b732e742dc8b9e9397145c27cc67b09f1058e5ce8163173d0c0630b82170d4e1b5422183fa837f25bc18089cb060903ee4b281bf01f6145c1a3856c947b1e6c221878c947735846b94a398a3214f20f4c4230a5e07a22d9cb9d0b662e7a51bcbc5179928d63be896e9467036c4b14a31839e1b3a24acd09092a342a18bc621062e186a0e3c1c703a60c32517c6cd130528ae11b823107c128a60b5816d07c122e61fa88b91335289628883e29443259c0dc81310d9d286e4b2862b01f528666708ce88b632e742d88b9e941f25bc6b7858911d235dc6c389ae9417314c0fe8c54875f24841d7896e940f34b411f8d2e9357314c3668c5485af11143c682d70c410c3618689aa940b1e44122878693ff06f40db897a93fb143428549f7924a113422e83170c4107a60f485a293b318a44ec49ed93c21c8a4a6c62b129903ee4b281bf0a2e1d8207acb1d163603d407d83e693d7142c1f149e7867a1d824edc963039e03324ecc62f12f9275e6808d14842b08540f585a493ab)) (q (ReplayFast.packedGroup 6 0x259210ec6330ee2165c3cc84e316e2236c1308963079a153c2a6821d16e606c21e6cb6f0a3e114c22a86fb13ea15bc1e686790c852dbe5b782ec96e325841fb896b0fe62dd42a789a308ea2ccc5b884a096eb25ac3f989610b2e138c3b887990f2a18cc1fb8b750a3e114c22a856f079a1bec33c864312fa24dc4fa4b7592c22dbc1764b738cfe12825b8c9630cfe06c228fc51f12c92dbe4b587f30b2e138c1fb8a630ad219ec4b24b6d830e06ec4bf4b6b92d610dc4b24ad78c162b5c2854b4584ee25ac1bb80a7017e25b439a8a55168a259a5b4c965085e174c30046758cd619d44be44e38b4e25ac2d584e314912d9e2d485ad0c852d9649d85cf141d2d8e3bd842486130d7c1844b618c2e270c22286a696bf022c4b14b5d80ce0bd25adc54f05c12d664ee849f091619fc3324b5792d618ec21989c2915b19fc5a94401880222b25aac34b02720b82023c04712dd2b5e4b78531008d0bfe2d3856a82bb0dec00b80110c8209dc4b580b5017e00040ae875705fe0dfc4188ad709162b4c5178b5685ff0bfc47d896485ff2d5455e896682bb25bc17f815d07252d5e4e88962957b24ec55e4b5592b225a256bc96912b22d544ac805106ce259c49d8ad696ab259c4b18aeb92762baa56bcae104ad265603b8b0e84c3005c008846f15ad09764b48261132a09722e8c5d10ba60f8a5a9c1d50cc92d4665b863719712d3e28b862b0b4e151a5a6c96906da014412b4b4b8a5a142a4d3c9a7131121361ce8395109913a627484ef00f92d264b182d1009e00bc056847c922f245c317861e91cf306c33f8c18882f239c20b89bd1725105e20b8baa937b2e745cf89bd17152d1e6bf8ab91b0111de23b8948968b25942e788fb086e147c337860089c710cc31d44dd84060fea174c4dd09c60fea10ec21d05d20f8a5a1c44d0d610ac615682bb056225ea5a0c6f507d12cfe33187cb0cbd00e609d8038967b021c20e4b3b92d201441688256967325f431789030c09287e3c38a1f0f112ca64b288fb0cf617445944b37884e214a340c9670d021b3a37cc6f912cd030e35f80c30d71283649185c7129a26a4311475983aa072431044038eb21aa2029c40300a6258a4e1c61707f61b543c849a5856a127a456c695084506c64b381ab134a06c2453c8ad114e2fb45f78be513862f62251c6cb15d22832123c4a3048e1282472c16f15051cce4b18b050a06031a366ccb70e6632e21a2c34512d915162a286cc8a67151447245018a0214ca27dc4fb1755239e20b8bac8d9b1b34473453b8d9a359a266c4cd1a1a348a29cc539135614ec64f4b1f8a72326a54ac539193113362668a948a87349c2a14b1181462c7a238c08f08e2258a245c08f0916258a33fc67f12c91226047848912c52b5e3208b10942b285456b40fb837203ea4abc5c912ad24fe49f896492e71cec2178972846308c41388a60959b1cfc5664785905e1b543c243af87520eba330c1cf0cc129be2a68a6e8073022401c42c58b9a10bc162474392de0ea43a1441d801a107259ac23314bd1016200840496671d544b94ab9864a2ae2574cae912cd1d3e3a7896a8aa3172c28885510a15206e44f881a8d9310b422586c88fcf1fdc23787e69663258c03b80d2962b171458a484983aa072c451435592422122088c11106a9033e4b180d5134a033a597c3f70dd2298c1704b2d91f6211a595c925108d2ca6288860088ff11ec34585d90ce502663f483730d9e11fc04c8960964f0d041964b259a4a150a591c3f70e392c8648883e0963f02941f04b198406079c2d249fd8a4227f21a2c2ef05ea147c1a28566962f05bc5284acd91f6171c56640b38176268405940f992ca03e43004389925a24941c44b15885e088a050c2d10559027604d809d07c1023e04780a112c1238e47188e4962709ac136897a96072c0c3ce896a96231d5c2c6896b10221fdc3f34b0f92c6034c4ca801e961b3444585ca951a421332584c7f3104d0dbe4b1805106dd27764b084a513ba129a524c5ab14912c0e68482a71a152c060118021163a2c6c07a80e512c2136c4b1465b8cb6284c32e49d59a0227542a14aff8b1201f44b7426d996e09b465c426b997232dc135896884db09b44b44897912e150257ec9670a961a2c33149f38eae1f8237bc6f7197100de37a80368a2b259c28a89f30cc52bee07084ed12c12be63108a010c3d0e761ce8964941b29944b0411d92de0c4408e81be9013202423f8adb018e2c1c58284db01162bbc1cb480992c22bc40478adb10111dbe23a842b0b8a088a2ffc76f12c103e650685fe81e70c3407980f90d852bde5ec882d17c22fda542c3f715092bd64b08af110112bce40989b78d9a26da558cd871025299623f8ab093eb1fac4fa87e0832723ec5324191832606444bd4aed8b4e148c2d1442192ca18ac21046b189960c5c37645dd8896177435846998ea21d541f142238eaa112c21241f384ee07cc1118a5e8077052c006822f00761a62575c48715cd292e19f8a4a90432ff44108bd917c1085638f83bb042a0fea53ec7f30e8e29f401983e295d306c44d086ca95cf1d4c572c81110712b8e4b0867b0de12b8616a875310712b7e04e802e94f71d1c53d469987c21a6401743e58a9a0fac1f246f192c21ff41fb84a2880b153420246db9afe360418d86f0841b083436d4aa18cb2) (ReplayFast.packedGroup 6 0x26de6b98d11136d2b5e68a8ad696e72b746bb4adb912625b41a08ada807f0b0401f413b92da07ec20d4135827604d243dc87b102d09264b681fb04912dc602983e496d72d9c2b74249872a0bd201fc03f04912d8e4c7832c95eb0ecc1e2885e95b70e540fd82f495b3259c0e5809f1311139e0e581390372022c0d943c792de1b5442f83c7042d139658e8b1b09ce13944be4459811e258c583885508b11e263c58a230f111ae61f186990d71140e11d895912d1136e0478963160a136c22c4397811e0e5c57a408f95b22b6c281808f12c52d4e1d883c110bd2d1654a8cae96530e541c189c110d12bce3ab838295af2c945794ac3980a194c6014aa78b9617341f14397872e031c26d8b06950f0fb437a87fd0e451dd64b587f30ee929f62e4883294df1bd45374a3786820cd24aac69512a928564b683e703f21ad201ec96101b600f24a4c479129120fe4b3866f107d280e4b385cf107d26e62808bf7181926de5858d608327064c4b549a182160bb2031c29500c60a72280c8e70a01205e47388168a27239c28948af91ce22ba232c8e708c911ce473847289fb239c27e495192da0e5417a494792d623ec31948f388de1ff43f648ef8a7620646b08d5c91bf259421b8b28918f259c0e486ca807b258401e80b6917f0d0c19848ad94c60fdc1dd473592c220141fb84a08d4725c447d873f109d17ee11a85e986ce0caa2b9cc95196215c44598cd9117e33b44618d0111c634544748b25136e26ba2b8ccb114ed157e4b1805113b514364b8893b0ea6212a22acbfb104220b451b421d8d9e1a0455341e19256112c50f41c792ce2a1c4d089cc82bb356c6b040bf8b82259c3458a9d13f2254205ac1c704ee25ac4b2842f06f60dfc2cc81e112d2087400b80110c821fcc0ae83770eae029c05a80bf0002268c22a85fb0a3e144428b82ed0e6a0f8c24c8a6307de26e222ac96b085e268c2cc89670fe6115428685ab07ea1acc2b985e912c62dac271450d92d610bc4d184990b4e29342f8850d0b4e268c107852507c6151c1f788950ad6298c17a450d92de011c1af8531060e151c189896c89c720445be445594aa25b21aec6950a5e189a130cd851aba22820f0c1c704ee25ac00b80110c82000449d835d017e25a400080170022190413b875706fe0dec0e3826103c22724531854b12d61fcc4b285990a2219b44e284bb09310d765698a7d085e25920f0c96b12de24840f088fb12c907864b587f303c224ec476883115a629f4217896486a735fc6c08895168d030665b8cb9018209a2130c001002e0044320875704ee25ac3f981e11276071c1bb80a7017e25b439a83430a3e251c4e4896512de10bc3058ad314f9088e4e489b50fe9071e13b896b002e004432087f306f60ddc1bf8757014e02fc000896d038e1cd452a83430a3e259c19a894712ca24ec0f085990ee225a41af896f0c162b4c41c8b6314f9071e13b80170022190410e896b0fe605741bd837706fe1d5c05380b5017e00044b481c70a960784111837704ee005c0088641014e000405f80b50eae0dfc1bd815d043a071c49d896b0fe60984288896484c32b4c41c8a7d084a1dec3b888fb12c9088e1118ad70c16232c4b787710b2e27243cd8a4914c615b43368964844725ac3f981e10a9624ec569883914f629f4212877b0ee21dcc47788f30dfa1bec5b3856a83c328542ef8ad2838f25a44b587f304c2078446488db11a2235c49989370446165c4b587710f3629244b3896912da022c0e3851f16de0bb44bf8a6316e1071e2b981c70b2e25ac3b8879b1492259c2b98b750c760da450188bb066a1414531856d01f60d4c1ae8a830c45071e31d896f115a0d7c4e482cd060e298c19f81c701f61992111c96310222ccc5be855f15ad07864b4826112ce25ac3f98455118e258c0458b730ae62ddc111896904c21154463896316e615cc5bb8967011607844b3808b12d61fcc2b8896912d61fcc56184e30b4e143446f89fc89c725a44b587f316da25fc52483f5168a138a2b8c7eb05aa15c44b389690b4e14344fe85210c16232c4b7835f1392095c531805301f62d4c2d245718ae2057c31d88fb12c915c65b6896912fe29241fa8b4516d507865bd896f008e272429881e0844715c445686a3044629f25beca2f07c61bd43f448ad92d225bc023835f139214c412b8a6300a615b445685a496f7259c0458b7506d2280c19a81e194c615ac2b681e10cfe0f8c541866503aa17725bbc96b0fe6169c561897e96eb2dd433f89e18ade27842b64b7592ce022c33281d50a5e168a2b9c967011616ac1fa86b30ad619fc5318665139215cc0ea81e912dd2dce4b587f30a3e0bb45318b7312d61fcc0da815f0c7623ec4b24b7396de2db44bf8a4916e30fd44df896496df145c4b24b6b8c1615ac4b78a6313912d162888964958725ac0da815f0c7623ec4b248c792d61fcc4088ae70c1228bc56181b502be231c51e4ac392d61fcc482896b0fe6157c46f8ad6918f231c31d49058b4e2db452448df89c6232c561455f8a222592271c56b15ae1bec465890488ab25ac46f8acd12c90f3628f82ec84c3259c2a7854d13460cac57482610ba22592130c1d51666258c0e5844b0abd087613b896116d61b7400080a7002e004432082770eae0dfc1bb8961168a2dac1fb896b0fe6087413b896b11f6)))) (q (q (q (ReplayFast.packedGroup 6 0x31c4014c3f998a2e4261eccf5110112b632084ac985b01e442840fd963a03f458d4bf192ca2f0c4168bf0982722442094c11991a2ea2606cd031a29301e48c8412975320745cb8ba1994621f2227cd83089d19a6407880d12ca27642e0890313d219a432147758fe61dd45c7c9e90ee52d265698b14967b16346034237978613f204ac095046e2d2259bc017166d22be0ba88708187004c00a8b3c80771bcc0ac80c280230044007803a8a7322bc29c446588ca14e2458c8af116114d623288b08927124c29a451989261462460cb8f11812e565c78cee97232e3c67644fb89f62e5220bc4171729144e609851296db2ea45c8493f8b2e24fa1b1ca6306c50d164d6834496cb30b44b843ed87da2582594c48b1741139e0b784e695c32ca44b84ab583822db210dc96905aa204455a821a915b0d044564ad7890e2d92472c8e512cd29ce1688ae08e931d24539486f885621ba4a4c6f5129127f62a489fc817f02fc4b3410f8a3e043a18fcd0115ad0c7618e831f0ba92a4e4b18a411525175e2eb844b0d161daa231cc11181a144c2314ac792c6036c56343e987fa0fa23e1c961093e2db43e14a07940e3602075c04b01d611f2564c44d15911cb63968822840b08140f74c3b80f2033261ccc011b0d26662258998980330046bf4c3791163602603ccf5180d3086495868b184130d63458bc18b82199a493c927178130ce5fb88788b7735fc6c088911b0201f4274888b0b7530c667a8cfc985f1144353443988722582616c3950b1a2702615c001185311d423c83e288cf25a413183e7040a097a221c44308cd2a9649589a90c2e2a924d7c8e9135d309e10c8824978f06d45e3498992ce072c0b78988887b33a46808cfd1a2a3444592843c91df204c3e888ee984b204c2274c239256113434a8c218a5e228a5cbccc3172d307e0ea86628a2b1a2c28a4c1d95ba2e6241ac82d17ed1cce399839714422bba174cb1d01d62c6a07acb1d16360ba407a444f80561f4424988350a6a113c28349ad92da0bd44d682ee96730e741ca863289ef073c0d944f592ca10dc27a84f7167225923dfc40d018104be6bf8d8100fa0c9419187be821704bc0854c1b83ae033260cc97102de0e0260bc53b1aed305644484d683db07b425041ad8e660e5c0d68aee81ef03dc0794c0f9822144a5d3cba7172129ce2178a72981733045cb42e9881a0ba2604c803043114063f9860888c72a54280846280830fe4020871c94e71714539449b8b8a126a603ccdf08c530065f58d8097ff08645e7443d8a8a2c2c21e4bfd843221d25fcccb719721b34397897c97eb20d42274bf3992e32aa5f8c87510f52fbe6608b9719d128d651a8b96929f2f3c4a7481795ba36ec40b494f97b22bdc5f0894e97db30342804a0b84322f3c5f048179aee361c4098a0a8d6f1adc40b49b391d22b744d7c9b3135d2fae191832507cd042e0b8810a97d3145c3034be3979622025efc5d5161d2d061fe8b4097bb241c481897c8cd319a41e64bdb84a607ba162c449058911ce23984fd10fe2f5e1338c8c97ab25fc4f48498979721f443f4bc98d7e2ada2e1c5c30b8a0f8a5e3c15f0c2e110c0be4a018f361d3a4cfc99f12c501ae365806b0355167e500859e976b25bc36a8bb497831a440044bbf8406127a49fc9650cf6264449f83fa95fb259c2ec8afc977b147c2b74bbb8a7e1e7444b4bb98396027c3654bb78a52142a5dac89310c52ece36a82169763259c04f89d0907f259c553883e975f169c28b856e951b1e6c5464bad83aa2ba25d5c89116cd2e9604f86f8974716ac1f88568851f0a1c14789c0974311ec23786f912c507b60f684a491df00ac41a88ee946b328c4b48c97195628d252cc40b07f50e861d08a58970b079c2d04b8188e621fa51cc1e7093d281e445889112f90fb623c83ed0941279e6758cfc90df171443749ab91260fea477c493089e28e2130cd6d1ae6098244dc89b089d239e3fb873b0eb520664b8838d07420e1a3f3c39d05d91d6e237857390221fa22a0c73b10221f9a155c2130555118e4f38b850ae510f65c288ee82bb2e1429d8819140e0572047c9e7011e2e044738541135610f4231875b1a3d2e6e5c28818902b023c5c0881495032e040478a8097332e1450349af970a26ba43fc9e710fd23064f388c08b0b279c2c24091811e024228ec9e7011e2e04473851c88e7023c5c0847290ef023c5c088768a6f023c5c085368a7f279c5c0808f11ce14fa54bc08f152d1ade0478b810d6d143e0478b810a1d031e04780c684332e0410c451b9702023c28d48a597022292005cb8100162f045eb488593ce2e0404788e71109124e5c28492889f2e142274b9793ce335a5cacb81177d2e465c08bbc971f279c66c486985ea0bdc43449c192e221a44e08832935318ac4d443cd8c0a181c1ce83cc822b045442944fd9702279c0478ca309f9282e5c2889d1415253e5fc8bc510e9130e261894e971b20ec3604b8990ea21e643c8500970f25c43a38b2c970b37344968dce93cf33343ab8cce93bf2f9c410486d8a6224b443681be819303244b440ff872a25c41ce80ff145a211a300c4a513be12a21a7c34f13cd0aae30082ab0c09042e085890e970725ac39d87f70ee12e065d985c917692dfe4b8839504e620ca5bdc97104e60e0a5bbccb70e5632e25bacd8319fa) (ReplayFast.packedGroup 6 0x1664b282e70526170410d8227051a19b44b6860d0e762d24408896300a220343db82d5047208ec49d897113f224e449a80af068e261c30782e7126a24e410d823b044e1cec5a487b7101a259414980af0b8219b44b6860d1022258c0288239127625c44fc836700b204fc34581210cbe2cdc0e7828880b30b9c39d821b169220444b18233044e2594146808710761704336896d0c1a01443db82d5047624ec4b889f9068e01644c387890d16016c4ed865e8c1f25bc307813f0e4a25d432580a7039e022c16c8aa50c0e243c49849758cda27e4623460f92c6014411989711076021c02c878900b6183a487c51f121d1c960ba8c468c1f276c30740af92ca170433689450d7e260c38e80af0e491e26419838318bd01660bb80590c1f197c0ea899e8c1b04cc4bb421b92da0d9c1738965051a19b44fc832b027e25d44ad8b3b18ee24e449a85c1025a0d1c32f89630e860754028860d05aa086c4cf825708a208340768789125a24ac077896f0baa08245d9460d92ca0a4c2e0866d0e7631ec28889c50c0e2094307860d07692ece043847c887b32ac5c88c0b08790a2628f828896d329242b44b4984761fcc1b94b2d8b5615aa3ebc8fb09311e3e4b0873507ee1bc421983190ad213761dd84dc85cf08d449a89390f9a1f5c1b38b3b06560b9c4b2866d026631dc2e083470e862cb43c747438f321d0a173c23506ce258c1738964951b24ac5464b3b94c60cd2596c20d16752cae30b8bb307f50d1e4b285170ada0d1c3034b098a2e20922a8c52d0aa129764b885cf148723ec42249c785ba0c1a49ec9710bb22caa3cacc8f0ad11d0e3ca861700ab0fd402a455b85aa0b4414d446392e2173c59642919162118a089c45103aa2c3a041c08312e224942ec8c6f12c9031660f80cc815f156c30388250e522762053c10902262cda041c54b014e08d43f9823b0e760dcc408896300a20b541b3896d12ca0a34041866d015e075c4cf882b107628b40858171023e22fc08240af92ca17041b380a7046a1cec11387f304760dcc16a881112c60144062880f12da07f44f6828d0e860d9c053873b044e1fcc11d89650472020c0fe893b017e050c21383330522298c62c80ae8e872c240ee848b0e86276c1b7864908a21754610896f01de24b41d58a5d08c122fe0b088218a3e16bc4f04743817e2592057c0af171d0fbe0a18c6112790b9e096832a8527123458a42898ada16bc0b0425d826622fa0b3c811090e20e2053c36712da029c4e38334817725bc6b785891485029e1b3829312ca0a341b38c8f0fe61cec4b281fd0176145c288825d014e0a2463a8775080e1e6c0b3425d92ca02ec288851712da0d9c19a82e30656323c0fe8993025a09741b38c8f0fe61cec0fe8993025a258c02882d1011a321463e8a6b080e2a340b3877484bb258c028825d0de62d2401b42938a9e0caa146c961086e1b7212ec7f30e761c941b982d5043631f4546863682cf00dc54c412d890e322205dc96d12ea0d9c64787f30e76259433689c50ace15b454283f907de02ec1448c8a817732344ac8c03178625b44ba8b79087e105c5e88af1072e31e45e68be71042303c54a88a5114e14d41b383351aba0b8c16e832b0fe61cec3ce8cf512ca19b405d8487191102ee4b18b0710aa32445408d1d0a7a328c5f68caf14ee22cc46088c311c602ec62d89c10e86173c5b48c9281770d9c12e8ca3066a35744ac8c0305ce0b74195813f1b1e1fcc646873b0f3a33d44b285070b82322c4128c4b10fa181c14681f705262ddc5ca887f0c6231d40438d0119d6101c05d8d1519fa17545928d1102ce2b74585812d1ac2046c5cd896f1b7623ec649c93b154132464b182d1011a29ac6454c8f94c60cd25c7c4990c2e2e3a645c9650b82209430381c1156a17e424c4c898b821a3449e4a2d828a28b2643ca63066116de2db8504990b01441b382d118ea020412b4c8381be0b6a640cd8f102531fe08d8ad480ab01542b44a138c3a284c30f4ba1974221fa63ec20d04ad1126224878685230a44144883298f71fcc01b87e898f3206c41b8ba6956f196455b4995841a1e1a0dfc96301b22652077c1bf12dd031606280ef04b106fe08d8311037d097606280ef04b931de2a7832a98eb0d9c5488a2d065530de61b8d7e945b04fc1f0453d97862f3429e8964908b211c516884498e7258c06c8b3097ef2fdc2894c65872e3192638c44d0c4131be4b8893b170d11664b08af108b131b666288c098d721ec416896498d3259443b882d10f5319e6bf88951b01319640d8ba6800f2fe40038b1298c725e44b44c6193f2198a622c98d07f5102e060840b16a12bde6228d1492532f3457b478d889a1e32004c80f12521a5c0044bf192e2171c351450797b22fc2249c4930a0d317e1ce849898bb2c0c44b4c5b873a23ec4e04c598d161704621472383ca1c8a43cc82d10f1280621a8a0098af34442a14131811604c262ac08d0141314e58f8cae8f7f1efc5a84c5182e611aa621c5230c56310a627c34707f527ae2ab89ea93df27bc3124c4d963a076458d4c4b994625a464b8ba9195632341338c0a904b17044d486068a7b209441a43b78a5e0eda28cc5190a7923e64b385cf0cde23e2624c52510c5311e4b385c10d16197a622cc3f1a01310e31289ef130913de57b8bec826306e409884f69883)) (q (ReplayFast.packedGroup 6 0x345429989af15ba2c942a18d1d1a222dfc48441ad882e13ec21f889f171606b45bc4c8b90760caa43cc44d125621e2644c971074e25c40b78386990b109c1c54c7f8ea60d5259ecb3d0c82347218ec31d148131f60b7892992ca2f0c49443b9837a0ee263bc841000603ca302c96511f610dc30246cf83aa1a2c3674c6f925a24941084b8992da25e44b4485197b220b45c4417392e209cc086c971084e0e0a041c139010625bc4b6834304bd01d615b817280db01b403a885081ef043407b493d873a0e5449e445792e2109c41941318686097a041c48712da020c098817702ea0d0c4b4883b08ad04c64b1813108f62582041c651091a25c4247865901051cde11a82228d631cdc49286b098c325bc1d4811c898b258c0ea844d0989284604f80a086ab24841aa8a11109508860fc8220987b2c2c61e8d12980f1724574494392f225b22a9c55312852f263f089f50fd6122c3ff817281ef25b41f386c301ed2e7e29881250c352e7627484be971f25142b34b698d161c5a548c239152126ee1b083328df709cc12245ff83ae01440b0417392c217542ff83e682e305c40b9883a89f713ec5ce8417087e2de44dd8b9e86a3298c1a846618df61b1437e8b688c0f00dc330434f8c0e259215cc14d069d089611282b8956f2e3c4b546018c0225822abcc0712cd143e28785568e4b05343924a078a1e281a28ac51512cd054e0a98ab6904b20944b24a7b927629ea53ec5c714f92d26336896488db08d45a4426f88da09ba053c00f014d26663a08998940328044b54927917a249a39ec73d17912cde0078b36942f05c450b421192e208441c04bc184f22f022efc5550bbd27be4f78622818b0754062465b8cb6259a162c741058900ee0a7803a81e703cc684435586aa25c260ec96d1aba3072551c9671452273248fc1d71546247a3bac77512d526d619589b5066923362e4839d119a20ca3b6c92d0ed9317e1a0833498ab1e746708880882322ec2084c518fea25a2625c34116c521164b888450fea25ba46ac5c9125a23541c04c47881a2102612c98f0655307e4228970936324843c849ad84762eba2dfc96f060e26c4181441f8b7e15a207bc1f9135903ce6858b03083d03c607980f701e21b0a1d9c3b107661c8260dc511150930264b582b700de0a52603c1cb14521b2a5f3c1ef07c12f060378c50976730c468b4baf94c60cb25aec2d505a21d4c4fa474d92ca25ac47d896112be10dc46f847908ea1d325a5c837174d156609c855912cd2b3e2a7832c95772e2c5bc883718112ae641d87f495531e8c3d5897c824725bc1d48122954b19ec5d744e3829e051c0a684e2951b0da451b4a7994de083c1f1498192c21ff44c0467192e2171c4918670811f147444b808f14e71e74670460b8c1625ba4edc35f0c17276c1f345df8bbe182a519c9670b9e1a8241ac83512c9281e2ab8bec93d725bc1f386c318fd007e567801e93cf344c58549dd8d8625ba4d0c247149121e640886a890172aec4b245ff80e217fa3c6c753155100e641d80388e530d9c1138a78832725ac3a381928e4f25b41a189a112d91a0e34688a2869f14ac4f542619ada358c6b982611b123092142c285069e0fea230c7290e4e1182334cbcd17ce1152330c3e3145e250a14fc1fb053d155e1cb889f17262e9c5e7851b106a259228ac5570a2918e62a58a4c848b0adc62a421f843e09143a746078a6e21e22b0c53d0a2512fe5038d7e8757258c03c8c1a86eb258c5838855152d097e1b0833284b325a412c89cf04bd0af611d89c912d109a615e880a81c320443c640c588a212fc06640af92c601443308a7308f9020e4b889210a19016631c8235044e016439d816712c601443f9823b0fc612245a4880f101a0b54041896503ba0a3433685c11256277439486070a2e14440578ad3018a19a435f86d708a20384546878b153222ac2b085050d061aaa041c96500b20eac3a388fb127a18e4113823500b208ec1d58a7b09122594146874716920b54243896300a20d9c4b685cf12de07743368083101a203c4ee87290c0e147c05786691466036413486c301de0dd417740af901e157405743ab92e225b44b28639044e08d43f9823b00b21cec3f18489051a2d2416a86090b82258c028896f03ba0d9c406880f13ba1ca44f386490abe0dbc22883ab04d1279e05f896487570eac077472993b21ca423049dd8b8219b43f989ed0d7e1b145698511104a181c1fa89d91156266a307c4870c1d09a606c85d504d2081c12c49db8d86081c183497592c220141fb849e91e700dc4794931885a1cd2487c4fd13cd09be34786728193258c23e80c90ba909a6137826886330c641fd47b78fe61e2601b860881db2d7417640c981da0322392c659169503164ed80c48cd3258c028836f183e11f212bc2cf074e1eca076c0ed04ad02261da89a8805f022401746398a9625942e089650cda01644ac868b0cc5183e3468bc08c1b204414443ef8eba27721a3c58511850b9e31c83fa85730ae43208c548513132c376403980720f8210dc73b02cd02be3f98965101a0a4c057405b8e76204463d405984360b9c4b2828d0cda1cec5a4881112c6014440682d5046625b449c893501060d9c2e0805914c622ac199866913b204fc2a783ef0c06181c04381d50d06147c28b80610c8614141788ab9180d) (ReplayFast.packedGroup 6 0x3422103c96f040e0c3c2df460d9166328c657457194561bea0bfc17f030603322a1c367191514f61cb880289b7136c3b9450783fa0bb226dc1fd0fcd0636496818c88ab259c6028c7d17d910b65c98ba68733303c2898c7d18050b8e4b28bc30a7a2fb4428816f180507be11581ee85231a2c48e423d92421cfc476421992c21d741cc41ad8c92192c3f04173974a259a052c51f10e1028e34a844d0c39017e34a844d114501765f28bfa8093148c5a7402d92ce25bc4b880a312da029424582e3009210240ba8211005a25b41a0824905ee1422016cc8d005a33844b2895f162a022c02d89628093259c051896d00920b8c11e896e8093003400a805f021900b660281ad0016259c4b7896d01460294404817317a6229c0ae8bd917ca1154216802d12da05cc0ae8928805b33d468e85891aba363c6b78dbb05223424685896712da0b8c4b882a705460a94150805d12ce25b4171880912e2017c13f802d02ea2e344b4402d906e08644b3896d05c625c41ca8211074a00b408483e70e4e2de455d825f06c2048452581c502d22ba40b0896115de012426d405d870605d402e8b8d12d110b660281ad0016259c4b7896d01460294404817317a6229c29a8cf51a3a35740ae8d8f1b762f3c4a7850713be2fb43ce8c0f163e32546708cb10ae222cc4608b911a0223844718b9915ba2c945d98ce9180a10b2283c96f12da16246ae896712e2028c0ae8d8f1ade141c0ba805d034208f2283cc05035a002c5e988a70a6a2f3c4ef8c0f152a253c5f68c95196222cc2b888c119ea150c6028bed0a0e28d22a1c8c30a8510b62838ba885c725c40a4814b034216341c1417398f205cc09c8b7882e7227c63c8b4b16f22e4c1a189bb171502960528bc702e508f65c68968805b017c13b898f0b1a00b4628415d92e205bc10240a392e225bc4b38d8f1ade06b40058dbb180a25ac2168139028605240a58b79171620dc21f8b930f3a2e9c5e988a710122aec5e789df181e14e4051896d1aba162411e815d191908f629e89ae82bb19f44b440a3835a002c4b3842d027220dc0a18b8b16f210fc5c98ba717a6229c051880915762f3c4ef8c05181e14e468e896b12de06843ce8cf519be363c6dd864d129e2fb458f8507192e32c42b888b311822e444618d011a2a2c942a2815d1616344467e8a3519d1028e4b88967085a25bc0a481a10296028c11e8b110c8225a44198b3513920b8c4b6442d92de10b41af8968885b259c4b8842d02ea01746458968885b1424195860d0666298c4b587f3091608ec4b3873b0fd225a4408823312c602740d8808b081219fc4b0842d12ce25e44b6442d8f1e1cd41fb854d085a02a41f1460d846a25a2303c7f70acf10dc25544dd92d208245a6418d8a62063456444d392c61a34226860c88930d7c22444c3846a1fd2256c44d10220ed2224c2350655110e1fd89a9088a189a21ec03512d910ce1fb856486ab1e7450c43378eaa1122137c68d14a508164b883a90421069e2568970834b34241508d0a833f10cc22141998fca288c3f1412b97860d3a04ccaa91a1500d601a8099046a25a2054c8050d79026601a802d0476069c0d2819f0912066404c8035034e1224045812b12d102664b18aeb102225c405486530cae192c323809912d608441c1892d0eae16344b4897905c22d0c1c187570422258c408892d040a298c28f89c50ada169c3764205831a214a04cc7f30e760262054c9f301520e0c4b5412b844e2584170897914c60c644b2411791ce1ff44b58af30eb50426084811682070d041b38336806b08144b581a5006a025c04f8b7f12c2258c081826f0b9e259208ac65906a9040e0d28205006a25ac49d8b7e806b29545bc843f082e002c0d38b27191a0cb419f832b02060da46c7820519c225ac0d28d1d101231e45e988a712ca2f0c33488b1006a258457880930116258c58284c31276195c32589711b7608441c18c51025616344b78cf51846206408a80fd150214f42898a9512d2328c4ac8caf1716133c459883718ee102c2c2834f1186331464a843c898700d44b0808b12c62594102896b034a12242698a1d0985134e56b8a0f0706172c2e687570f11130e56b8383102227ca01ac965034e2c9c52a8baf040a25ac0d284890632022c4b180350ffa24ec32986570706306c3ab875b128a00da01ac54b0ffa29541fb80350cda159c60d84d3085617ac30384c30c49134e3fe8a5507ee19b425584d309ba1734137494588562cca18cc7fd07ee19b437886dd048e10ac26e86f3006a0eec4a98657063113763fe83f70cda2e3c4a285170a2215a401b84dc840b2cac146896483e307c4102444389a61e6c22145b7925a24941c345b58b6a16da5e3c23112d12cae0d3808b12c60cac1b4873b12d21b0402c896f0d1e152c2678bad178e24ac59541158212045264dc54f06550ede1db896e976f268c5db4c99905a21ea2f4c2270bd12826504856491ab33a43df8c0a8c4b28bc01b87e48487188c121861a8c3b189446a861c9927050c2fd4381925a24841c0433184760cc41af896893e325844af867b086e27c44ba4c9186820cd2508c595056628422a9c147006e154a624c5ab07fa16825d6c3ff0b56179a12bc1cd06ca095a59ec895189126be2898a9517da2cf2341c683175a228a484c83b12b1150e6dd8b951a02))) (q (q (ReplayFast.packedGroup 6 0x83c54d893b0bb2248c569800d105e212a1edc47f15e10ef620b83ab80162f4c453433d8016229c5e18bd085732a445b2423f86be323a0f2c965086e202a0f1c53718d505666ae88c511c6275460e40cf8ffa11ec0cc40b992c208fc05c40c394c6306a032c3f7068900e60f28a38801b003423d8960801b25b4243848f091a003401c81590f1900e61f1820f12c900360328963018624843a989e5091a123c32c8969001a078c00086d70de600ec01c8a0512d629242b8854b06e61c3c06741e395a6083c4b240cf8e22078c2b440c392421d4c4f2848d091e19640fe8969001a102400b8ad30dae00ec502896b072a106c24d896480cb1234247865903fa258c4b4800d1242122416a87b90f8e0eac067877b077e030c1de883b139e08cc4b5839508361b1c56380650a961dec36383950ef20ccc53182b90a96147c4b2866d093610542b687a916cd0ae61778a171692217c4c38beb112a2962061c0cf0ef225a4246848f0cb22484061836906be14bc42e40c3819e1de4061893b001a30945a48afc8187123424786590ea624ec0fe89691242000405a8b3515a6178442f82b91542030c19e851f0ec60bbc4b58997064a1cca067c50b101a203c16a848d091e19640fe8969001a248400086d7007625ac1ca83db107601940068969072a1d4c490878b05c2258c4b4841b08a2123424787531276122419f8a630672152c20e852d0c8a19443248aa1019e16b42d4869312c9033e2f3856d00a6147c067899f05de074c18e452d817e25921edc96907b61fbc3fa852f10b9142e569820f12c90196194806505d91076228896300a2157c0628a3312c9106e393803887b724ec4c78b4915f90eae406880f091a123c32c8969001a0d0438a82270e260eac00086d7007625ac1ca82490276147c6488b2710c204d4448888b0cea1ba21d5c48d091e196449d81fd12422b4c2f080c30836147c2ef41e38cda259200fc47d05aa007a061c39d109a08f44b5401592c601441d54013836a057c5b0400d801a25ac39f893b1242101c2478659157e2592006c4071242122400681e30cb21f1c009802512d1004e20e845108062b4c2a88964801b0034203801512421224243848f0ea6258c32c8bc10bb22af41ce801312d2030c569815303fa1e144b6896507b6109c36384450d161fe424d85f312ee156459f43db87b61072061c407091e19642a889648027101c247865900261b5c569855112c9004e203848f0cb21d4c243896317822af41ce85d9127601bc00680130b1a00544908787136211443b380c3084e25942858753080e1e340fe8c0915560dca285c52d0d16142c3fc45ef8baa292c076450b8aaa142c2f78662877b08ec41d84090e7a0f8a1d6c3ad0779175e4b1808b039606fa2b2c6790d5514764c78ae88a2b258c0458ac682a705643858152893729242a5866d149a0fec1fa86b3088f15a428f8a6305d9109622688110f0d0de633189f90cbd0c1e039806f128e2592171c96107ee091a03fc9630116175403f4261891611ec365413787c614445db40ad972e328c43e408185a60dac1de4025804a02fc4b24025804a08ec3588036804b25940ba817702de14544b0837f06fa0de42e4823b015a0f8409b8a1d0ebe08ec01281fd01020984040842f12d624444b64261928e24444b640258e72258c045852f12461d7c11d820b0896175c2ee891703be2be442487870f161a5c3438a570f8e203424d8425082a1e844cb85f50be2190c01288ab07ea159209bc96f14be08244e4835f060e0b744b640ad82de08ec05687390dc625ba056c51512c2024c223875f12ca20b40b78bd915e20e5c44f841717862f445f28bfb001622a468e837f06f2172411d8963160e2154027813701222de45a5883715020e641718539163e18344c9844b15f218ac31680ad05aa0b4c16683b519ea0fec65187e11182140c5a883f51b1e2e2c0a58011135a1adc3fa8c8d192e2ea443e896f1ada2e5443f85d70ed634046758c050d9e2384442851d011e19fc0de81b71a2e344c3748b25161617d44b685450a76109436d8d770fb223a413040ad92c6052c05646e382961fd2056c04f0a2a2584049816f0b9208ec56f87f512de1df436780ad01a1145628a876f12c914562e4823b0de600dc358896712761452358c96502ee2024107898f0dc5117634a852908b9111e3ed87c90fa61f741bf85c904761bcc37a8965155e05bc0bb8815131e202401b84470896200a223c9630d2a111c3584815847617243ee87d30fb62594557816f06fe11244b7820f006e1ce44b1844b100520261bf837d041e25b44b78a5f139208241af89c69007126c4c5896b048a2582400c3e30002263a399c0250006296a396ca090ad51ad620b84fb087e227c5c5873316f1040e1138143020513664b084310db910e64b0847b0871129e26c84a68d5f19fc336866487bf24b4490821084c725b40fd834101da1ad4131803e87b7114441586c687b314a435743d387b60f641e983df10021cb23d9c1cb06be0b4c1d687b28fc3328c3f047e792e21cfc23147e5994625a430688b517ae2a523f0cb1f195e29da3c7c3ff08311e264928c708eab04e43404735971620dc21646ed8cd2303a35ecbc30cd11ae64d0856880631ff401846258dae1ae230ecc4701e50c3e583896312c2215440a40998132) (ReplayFast.packedGroup 6 0x4c2031c06312d518de063891c8c6b1d044b545539772259a1eec78312dd0f561ee83d50e5e18d401486368a37122428d448f94b225921bcc37912cd006611c801882a7123c2a9415182a2054a197c54f065d177e4a2896889130e5c2ef430589120c1252dc837140d05666dd882d17b217c445485f500ba22c445a858502b230fc5a284eb17862f32077c96f06da03ba4a6c92b129902460488ba6938b161446249b194a6302a4cac86d04b921464f089c5189d122649689950b7d09762e089b082170d9c085883b04b900561b381990fd6122416a8015107603220edc487091206fa040c3a503b602020abc3670266214419985430466055c08240c985aa0322017c051028a08e40174a5795e2078a35ac44b0f0d13ae5ec882d0d6910e64b087f7087113a65ce84eb09d128ce6ae8dbb19d6340c68a8b2515ba2e6c6b08b0b14663442425c97104e6212a1cdc96107e6295a1adc33906b60cca161c33f07360b0c1dc4a3594c60d0c542429188b211ec14847798ef221ea48bc91709ed1d7e1358be2811b1d7c33a40758046008400d8961011a01d2518cb1d09e62c6a3ffcbd9146a302c3ff8c69036a28c252cc66d02f607045844a5789e60cda529c15f02f62d4251cc1bb03822d42391c01b003a03020f5c1eb0e4528ce67a8cfc903b3234608881d0ce925364a680c503bd28c658087be93672c946dd89b294471704222862d0b21284e520801e8dbf083436f4741885e1d043a7478b846a09122dccb790b721e2a504c1fd12a127ce4b889210d451dde47d873f0eed273e28f8b36938f309c38f49bd815a33a238ccb930e312536495894c936327644f749af915615a24d5c82d17ed1f9e3f38ce10b0a26aa4d0c273134126ae6dc87e702b2338461f49a1872a2c5a4cccc0b0ce91f5e4b5873f0fad265e1198a609317298c170494f8f7e2f2a3ffcc0b146a2ddc3ff465d891210f432e40ef81de182a031c1fb072a018a14ac96b058201bc14a494598a62302494cd09054a342a3b1cc950ec5247641b8bfe922f20dc5ff491397fe309a3ffc7c518d11d8e33187628acf20142b34767992a2c9433187668fa32fd46c787d0853b25ac0fd839505390a564b581fb072a0a5215bc17702ea20ea02bc7ff056e1faa021c04300ae01ea473c73f11d9238635f878c89d313a457f84f1097d230661f8a750cf122ce05f8964913f1cec24c488b829602fc4b24885874a0e7c4bd48758296259c4b8893b10ea2bf243fc2d5158d21f64b7835f040d21d60a589670cda25923ebc7d712d500360068c1e90c301745e2866890a30d9c4da484d887a0dba328cc950ca1159e337856690970e544e0459b80a6166a066c18b031e0332396ca4907f60fd439642238fc608ec1118968906b11bc573449f83fa0d12120c49f04822be2415c96115f610c424f481b85322a241348b2312c1205616f8ad48c7319b431c480b94c6097a404c44515f1200e0bb898e820b003c48981048fc3325c40e47d383aa19923e4cbc1131d1e0e49187828f73259c0458a308f5f08d41af8334818303044b447a58ebe19aa3c5cc4117f91de641b8bfc8ecf345468087638cf21d7e6518caa8eab0da419a473392c20fec52483f1040213cc20c47298cfe19b40d54727806e02a41f1401982960062392c7fd0eb518861af822718bd16463108591142504ee28f896d072a04ea071cc0101c61b6a2b0c96f10c615844d54397872e2e9c5b689bd0a791c7e4b2882d1371107e1fa841e8e332e9c0b180c68e2b25bc1af85be8b3701442cd4711806e033a1e1c3bf07861c82387c7af1491104e20987a90f4a0fea385c53d17f91bb613d898f02e51b1e1fb87fd0e3d040612480ed02011ad65f08bf6818f031c5d38b6d137a3102358c52d0e691a665bc883718c90cf6452833c8ab317c42fa88a700ba1562048c52d012119e66638b908ceb331c5ca466b998e2302306cb1f0c19198e58f8cb08cbf2a543064651952a32c227dc4fb17a1191627d8bd2801713ec0054417882e2f422fac41717a517c620b800a8bc32a0443a45df95022f3a1cbc397103517661cb889e818f031c40d450f94c60da419a4263844e098a18cc31912c104ae287812a822b04544b841378b8604da1a7c50f069d11fe49d847e8ae3152c342866b0ccd0f662a483d88adb05240844561967a25ba262c1cf0989154e0a68552894f31fc4b841538bb61c92059c0b312c1053e0a7815287a713c41e94337894e258209ec811066d029e09e80a68aa317144cc451390221a643f6450b87ea1c6438a8ab688cb258c58388550a350eae2cc8498861f0c3c4b385cf153a0c3c49d8966867b229c2a8430f861e2c14063896312d22b5c602889f067a105c394873507562f4c2328c0f178619a21edc1b90ea90cf6602889f082e2de463c83ab17a611946078bc30cd10c3e18781430a120d9c4b4430f87b62e2c27d833d15ae24ec58380c7113e1cd41d58bd30d7a14e42b0847f061d0cf609c81b9171613ec0458c050d020cf42328c0f00ba2f0c5e843db971613ec41b885516f210fc39a83ab0abe2b5c49d8b07018e2aec2858bcf0a72144c41a83db0a35157e35a8c0507562f4c2328c0f178619a22accc0f08c9154637684648a5b031c44f450b97a62f3c4ef405d97b220b402e448d889a24ac1ae441d9276106e33685c10522)) (q (ReplayFast.packedGroup 6 0x193c4e88177028625a41b3883b0655021e3a085188107342468582a1054a27fa040cc1715b901666ae82a6800b001402c896880eb357452f896c80ab16d44558504808b0e5414f402399d2205c6bf8d81064a233c4718cfd14b22c945b988f7102e24746c08493112a1d0463b8a9c804300840118075179100be05d881e803b27bc4c6831110d900160028ad7000a10744b1896906ce25b400285cf0ea624ec336896b12de007448f81250a961974459814305861ecc2ff802f158e05a406b82d5059a11441868304805f06fc103896f12c6014407786c307ce24b41d185bf02ca0834509401d92de258c4b4805106ce00142e7893b0cda25b449280bf028600d40e78a23003a036403086e7015e0b542288655010619245cf874b02c2202c20f401d92de00143a9896b12da24ec49e896904c632344b18051124a0d9c05f8143144620dc3df81cf006a20b4583852d17b217c42e7866d0a06202c0178cf51b1e2a444bc8c9305c22de468e80cf018e11642fa8bff00ba13ac458865f0a963164345801d12de16341bd88af0242205200ec0450006007406d8054808b258c0e7896f00a201143f38ca3168900be05f896d000a1d4c4b4896300a2249451181cf006a31640178003003a036c1fd82d9153e2132017c96b000a24ec4b48bd9105a249405f814312da00d44b181cf058601441b38a230f7e25bc3a9893d04c632343c58d1d0a06033c578880b1b1e0d6c4bc8b7919ea2c1c2968855012217d402e848909d617c4458865f10e22a44017854b0cda01143f38ca31689015616c884d05aa1d2a022c0f30c3a046c20f8160805f258c0e78081084e32140d9839f13fe2904166884c802f11844f64015893e1c82007ccf511d500160078969000a2044243897112da2b44336896b15c21d5c13c827702ce055c63a893512720ae400b823b02e204141b982050a3e1fc42a589e10f4215f42c085830aee132431f8a48801f25a4002896d12d604b41b38971065608cc1708a6312ee2a44226868d0b822044336854b184602fc4b78afd084e1d5c2c68c6f128211042c883b50a3e2142002c96312d201444b8896d15a225ac1ca866d00aa2f040eb8017000a01dc0ed899f05aa20e43ab89c0800b029c4b6896b0cda25c44b1896900aa2f0400b81d700a20d9c0078ad1072a05142e585cd006e06b43ab82770a96042c09f85af0bfe046408f80150b1a20ec04387f10ff600bc0228c8701920fe41f389270dd200140fc87a10bca17b424d8345122a1ea460941ad92da25ac4b88055072a27020a2c0a712e2258c4b58055178225a41b3896d0cda05142a5810b027e16bc2be85ff06f2047c484414592da25ac4b88055072a270209fc27717820d9c4f0851f020a163441d8c87005e0fe42b440a792d625b402a8145027e2d9200bc1d700a20d9c15c810b002e04fc08f810502c2152c410405592c6029c2e0805503aa073c3504055801e258c4b4805100aa0b544cf84511841029e4b4866d001e015416a896300a227e42e080a703aa073c38b40a7933e11446104055801e17044b1896912e22b444b58abd0eae09e413b8a2d00aa029c0ea81cf0d41029e55e875715a2003c4b4897112d609e413b8a2d1256258c028836712da015441c848b0b8202fc28182c30a5e06b430d84510dce267c06f80dd05a62a44199835b0656150c2138a4b063a094412580a7042204a411085d480ab17041b389630cda27e4199832b0a86298c11d87e90fe201540ea81cf0e2d01564b880bf12da25dc49c893512561704028866d006a195c325852f014e12ec30d89ef05b218bc02a4a5f94be291440987411576124a55ec96912da25ac1b38abd028602fa55ec32b04662bf405f416382c610b23d6cd5d12da33f452c8b25157a2dcc6b088f7161a247468585190f5a2ac63a083531561003e2a5800e917f2474564487184662982007c97112d62bec13b8279145a17044b7836112c619b44b4805115e62c2400781210d160de40e78427117e21c2584c27704f228b455c896e95f725b44b5896915f607dc05f8afd9522043240bc8cf19fa238c52c881695f725ac336896f12d22cd42e0896d12e20e0c54884270d160de2579c13112d92b7e67e8a5317dd024606381630121205e4748b25102d23563b18c95119e32ac47188e9123a14643a088131b0e2dcc59289d71152342c67e87ad11a90a8e181811b05452b46568812d0bf625a2568c96b12e209cc4b1878b12d1207e40f8740854f358455e429992d601c4153829885470f9c1518ad09367230c4eb88e313652b766c38ac9959214622dac7430a2e16d44f04ad59b0e124c564c8130e810c7e18f889a882718bc2094abf9136146255ecd5d12da297c52288130e82146455dc02b155f23dc53a8aab8b1235b254ecb0d102635845224a9b9ac2297a48bc917118123ae4678cfd11c622a44748b2511fa2dcc2498d8711d52a564eb8a8191c62c944748b7311fa361c28c88eb9026226a266cd11099922864508d848a7714ec4754a778a7635e253acadd11d5297e56e8d7894b3340c68b48cf9a02233a454cd011a2d17c62f888a88017002c45448a5914a22a2453c5f1114d251600588a691fb36e447e489d9b72227244dcdb9113524766dd88fc8f0736ec44e47419b76226a15cc93b0571189631283e282672da44b341318266) (ReplayFast.packedGroup 6 0xfdc4b6842b16f616f41ca89a1125a25bc3a9820f006e15d423c87cf06da0f8c312814d8dae1b4c0fe8a05029915d64b0867b07ee10ac01b896d0a9e0b8c2508073185a263c00081f704160f8c1da834516820f942ba857f0ac1090631f83fa81d725944b0896b01d203ac120896712da26844b78469041e125a193c35906720cd2120c96108f6173c50740eb92d62dec4b640e9846a25ac139857b12c625942bb89610b8e23e404f80eb0ffa24943b7875301d225e44b640e98cf60fdc23f841512da2ec41ca857d06d20d7c1b2896f0a5e083c01b83b90fda1bc417184a100e603a42a78327149a09045da863f05e62d9c5de424187f629245c2412992c210c4316824081d325ac1ca82730b7a08d4035870305c2292c09480e88afb0fdc33d876f1936323c25d8c1b174600dc1dd89a910120fea2bdc9650aee258423482cf092d15de4b58b7b12d910ae4b0842b0e1913ae4eb82070bc113964418c3c89bb30c452c44c999ea233a08fc8c5161a238c08f4111822229cc4d94111991a1d8c08889b2898f1ed44a74081964a23142a288e9010113165bc883708e5127e4b3809d0df10b2e3ae888f05950a9e6ae896d15fe2d4415342cb982a1d72158c37110b903a60748296824335b44b78d5d12da2c945b988f705620482075c2cb01d511663a9892501c10e8e4b4809b013a20ec26e412d88de2bac573845912cd01d66ae88cf11c635b40964023992a32ac6b68d5d0046302c471872314a6187403a41db874626c40ed449790221d4c479412d99d204b222ccc9306ce050c1958a2704761c92210c36702861082074c1fd1035039e6bf8d810636300419080e701d1113e4e8850314c9111e26a85ab0f1d110620b88a6875b33a41d640239ada25bc6ae896d0bbe008a0a6ca49076901d66ae896d0bbe32544eb8cab164a01d45b98d6111ee2c3448e8cfd092633a43a08c0b10261c8c61c4147829a051c23c8828860b35bc6ae896d19d633f452c8b2516e6361c47780bb1ac22c3462a89e6825b33f41828c0d025910a64c7842190760caa20fc7fd0ea60b3c01b875a877325bc23c847506da0d461a883e286db11e41b643b5888e2782157c50f055b15ec2b442638fbe11e413140eb855e0ab2072c0e501d60f9a1d6ccfd04c90e8e046827c86ab35b46ae808d119e26cc471830484fb233c54081d706aa275a13dc23504fa09ec612439384fa1bb21c6c4970dc2218a09ac13512ed0de6150887a81cb258c0728b3086db11d432c43518dae0f7218fcc4907c509461fb854d04a10c5e4b0847512610c2e3d089af12f90c166b6896f1a122c0c3ce8a190f590b663e2890e859f176c22e40e981d225ea150cb8b05410ae658e8b1b160213b43df42b19a12342c581891d0f6a2ac428c42a7987e2a52151c96712e219342a9827d04f6263a150cb79106e1c2a14fc47b127619ca13fc149065509965928d5d118a2c3429981f884c711d43bf42518a921c9a110c27704f2263a103c2e9146218720fccd5d12da358453b8a451026226c55d851883b7233c67081d7150233a44eb8c0b0e4618720ebccf5119e33f452c8a8083a3176439a41c592e224940e241c992e2249435141c58e7e211a0dfc8fb0b8e248c47341af859e0eb20d6c437132100fe132803e82e3226c28c41698cf610ca0b2c82d0ef1058e42080031a122c0c13f870882b3259c0b588c682af238c67488e9181623f43918a530926187418f4141924a1ad209ec4e5140d04b65928b730243231458688e31ac223dc6b98d89117d047e53a8d61123a29dc56a411987220ee2087cb731b0e204c4628b0d11c6358429d8d73089d041e39d8ab6814f058c1cb4067814e019c0028119184503ce3a88878819f082c09e406792da00144b3811f01e62ba40e78b05014e2044033873b12de25a426183930476033c3f987e9091610a45bc80c7035e06f46468d1d1b1e14b40e281d103921e7467a8107124a31bc2db8cdf071a2c4c6518158820f03cc4b78067000a259c08f8ae90392073c06780a710221cec4b484c3072608ec3f984e31376298c226836d0d06287c51e80e102ae14c410685c306060dc41898049153103ce002814312cd019e4b5811f014e20440028967089a03cc13c827702822ba40e480670852122c2628c6f0b261a0a033c00512ce047c4b580f304f209dc0a08757014e25a44b7836d025a26ec0678ab90242214c6378425041a0c0c023810700ce0dec087802d035504466848b0311a9043e0de83510222043a096c00512ce047c4b580f304f209dc0a08ae903921d5c053844d12d225bc1b68c6f0d061094298820d060626ec5c682df10a503ce4b6800512ce047c0b28ae9038a07440e480a7089a25ac408896912de0db41ca880718de20cc1cf86830ea6171c523853101e608340018303025a0c2c5364165800a050c4b3411f92d225bc002896702ea05dc08f8ab882af07542268a1f147a03cc18b84c70f3d051616482b0827f28bc41c412d92d625bc1ca8993084a038410682990d860a8a08fc0050286259a08dc7650ed2108454c411992ce05bc0e3402f9b0e33f43c18b0d0a323584017410b8e7625f4282891901c104161fc80b281e702243ac40ef841a109206bc5df13ad033e0a1869a81930e542c68832815f18ac5f44081923a2c3404040a7800a259c4b1808b039e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202a072c4450c5a2be203bc40507c500c64b588050fad008e495852f0d16110a009c96500620a340098961006220144b2843712ce043c33d895f13e225d42388963039625b418b83ed023e298c01188fb00ee0db411e820f024d01de4b1896f18c221f415e8b5d01c9008e6028c8d15de17640878b79072e17d44538535006225944f88b0712c2258c088873b12ce004c4b6867b062e201421b83ed089e2e2c29e863713be303c32f811f14c6257c594854f149a20dc0a581cb08e2193c6c78d1d0f3a0fdc5b28cdf156a1f0c67a85850f8a2c3c4618a0700ee01e441d89c91946008a093c8e10ba104464b089650062043c4af867b100a10dc08888fb046a0c5c1f687dd01d20d7c4b7836d047a1cf42e84111821e00c44b289f112c6259c00981730a9e25844b6895f086e19ec402811116f60e4c4e0873b062e0fb43e78c5b07022ce45268b570d7e2894359411192c60a8c4b7410f92ce25e44b640138062259414689650026171c018873f12c2201421b810f0cf6257c0ee86c907da04444b7835f01d208ec11a89f5101a203c08f88ab13b2181208fc3f70e4e094460d411186da06fa087c96712f225b2026c6c50eed004e4b28961006210dc36e803112ca257c5ec8aef0bb2259441685f1191a301429a89610062201421b847108de11e423a8963160e27445c581d10bea2184607865f0e7601345bc867b07ee077441b853d1b1e2ffc27b8c950cc61e94087896f125604444b2803112da043c4b7892b1ada2f6457785d9105a17c46468c050a6a2584238846f12c627440e885f510c2303c32f8b8b009a2de429e883717fe13dc64a86630f4a11e423a8d8f0cf610dc4ba81dd07ee1cec3ce8b071aba20143e7823516f6004c0748cdf156a33d41b48763118600244eb84e90a6623a448e85190e82204c6c38b7318ae33f46748ba918d228c43e286eb149a153c381411199ea047c68e896f191a32544ba873b12c2201457786bf0de627b44fa8201101e16ec651811106a9047e1f185c313461ef428881290f6215bc2298b6107f616a45b3880d101e22345ee8412822332ac3ff410f97b22bbc2ec8965105a17c46468c050a6a259c4b0847108de258c4e881d10bea2184607865f171601345bc853d106e2ffc27b8c950cc61e94018847908ea363c33d896d0f3a2c1c6ae835f0b1203a411a82391a3a328c67a8cab0ffe02344eb8111164a35bc08f8cfd19d2337c10880c905fa05244e78b2e81d30fdc64d8c8f18361c9a026c96d12f2259a019cbdd0ee100c64b2896112d603a4018804d12da0e543a98835028e258c019847108f611d459489671312153c0a4814b0b1a19ec1fb84150b7a2c5c496896f06da083c01b83e30c4a27d436b81fd10be0ed45d58344806725843a987fd00660664413823f11f1013601880e912d625944b0896d15c21d5c13b8279009a11ec594898f12cd01364b087fd0332209c37a86f3107e25e44c78baf0cf60fdc21586e90a2200da018c9610ffa25941208967024e25b4018823b0de608fa018c96b12da0e544b281270b8e09044b3896101d21ff401882730272153c0a4814b0b1a19ec1fb85bd149a24b409482af08f201344b0896501d21ff4120896704e604e41fb867b024e171c4b6896b029605242c685bd125a04a46c78c0502862e2c157846f160e258c23c8d5d1a3a33845ec8aef0bb220b42f88c8d0a6a1a642fa8861181e197c2c2883716f214f45ff84f70ec61324471854f149a2d4464a803106be162467a8ca31956302c67484dd19fa2c9453a857d0652043c10782f914121e32026c96f06da083c09b804d0da623b41fd8a490d660ed42fe81fd040227b211fcc630cf60fdc21580371346083c60d823f12dd043e6ae8aef12c235bc182810f1796081c63442af92c21ff40cc427392da259409385c701d22584139867b07ee0abc23c826103aa128c6ae80e91a3a33845ec8aef0bb2259441685f1191a0904602853504e61a642fa8861181e197c2c2883716f225844b3812712da19ec157846f12c609840e78b8b0a7a2ffc27b87630992238c64a81d5160e10542e387fd0b1233d43a98925188626344fa8ca316a2203c6558d8f05c2302c53188ad19d21b1c3e284dd08c22c945458bc3098a29d418244a392de248c1b68a8b041e0b840268a6311da11de2fb86e8855f25841fb80310ffa00cc4d182e114c622b435c427392da09044bc8966834b13043c041278482259c4b5896512c225b41c1827704f2263c3b7812718c626b401b85491835049e6708bd915de17644b2882d0be232341208c050a6a2584074896712da09cc4b1896b07061d5c22781d10bea2184607865f0b0a09dc13c898f036219fc5c58211072a357458387fd1a3a2994251806b03a6328c6c7897905c22de4531833f115a0fdc41b853d0dd21c745ff851f0a2e07f427b87c505de32543b18c69024e30442648b131496238c5e581a5146509ce074896b12c211bc4b683830eae204441c424192ca2584074847b0cde30d42aa876f0e2103ae26e8b2481d325ac4b2896104e608d407480eb12c61ff42bb823512d609cc4b087fd01d22594337847b12da2dec2de85cf14060ea42a5875312de199c342869112f218e41fb820f09b2105421582af006e1fb4406830b11e22a8423b8b410b1e09022bbc96702e62b6404f854f0cf6) (ReplayFast.packedGroup 6 0x2e2c046cc0512ce07ac5838b7915de258429e863709ee176434c85f500ba303c6468c950cc62f6441685f10a6a197c3d28d5d106e363c6518cab0ffe023467a827c842f1ff411a857c842725b41a1896702720b82100c971028e04520f5c971124a171c4b0876f0ffa11bc4c0844d12f219ec1fb841515c60b8c22e8af914de1bac24b862f115624dc26b4081802625c449285c70ea625843fe89630cf60fdc04084ad0431076e4b087fd0cf60fdc2158a78833314bc5298bf90d0e2832026c04d07f5055e11a844906be153c3ca400f99c232543b18cab0992055c0074163991a33843b18c951aba32ac02c8d7f1b020c9463b840b13ae302c1d64059968a338464a876300b105365a28c3f04fa302c6558a5b192904d64b3847108de269a08bcb0d14e6139202cccab03b500c62e0862b0a4e09ba009c96912ca00c402c801313f225b408b893b070609dc13c813511660c644c7898a822f257c4b540658776066202cc031002624ec4b68b7b12ca25ac4af803108f62582019c96b0a0a00ca018c01312ca258402c88c911b600c40328967027225b44bb896880cb0fdc08b851712c20fdc33d896905c2298c19d8760806325a44b2896103d61ff40b183f70cf610ac02c801312da00c446888d711b2259c100854f0292052c10983950b1a29444b7820f006e1c944b1814d05c6085c04e823303ee082c1da806510be224c524421792c21ff41fb867b094201cc0a48575185a20ea100c9610ffa0fdc33d842b16520b8453186e90a2200dc100414d806e0fdc3e5847907c605343c6421392c21ff43a64201915a06620f5c96912ca259c009805911b200c40b1896d11a2235c4b08235040205240a5864103d625ac1ca89a112de083c109896107ee0f1c3ae846f0ffa0cda109c963013e1ff43ef85748403259c01889650026016446c896d12c2234446b817312c627c44b589a1078e1d742378ae283d71f7c4af416392ce04e44b6897712d102ee16a87e8806325944b0803112d202ec4b3897912d902ee33d83f70a2e02ec08bc54f154902ee1708a630dd1020634a89f680632584018801312ca016446b83d90ede00da018c969180a32344b2882d15de17645ec85f10a6a058c5bc83970bea0174607865f12c219ec4b681170026016446888d711b6259c3fe876f0102153c0a1814902962e2c072883707b214f45ff84f7192a198c3d28cf50062000c4c386b30e9a298c28f83950b1a0bb437281fd03ee07ac4c7809d129201b43c689dc80632d446ae876f0ffa234446b88d9006221041fd8aff072a16342de88c3009a338461f89d70a66328c6558c0b19d233f462b8a75042e1ff44568d8f0f5e34746ae87fd0cf6328c6558c0b19d233f45868d6114ee291447780bb0da60be417d813700ca11e41f281fd0fd2014c4f682d50e560962040c059002624dc499896512c21dbc3fe816307ee19ec4b688d111ae236c46c88c912ce0b8453188ad0d8e1c7423081fd01020e540cc84790f9609840ea898d0c462a2c09b86e91492047c1fd853112de0dc428f87310402084c3608791166e01cc35582391552163414b4199848e066210bcaf516a627b20ccc95307f5058e4b6896712f225a208bc96312ca004c02c811712c2236443787db083d045e4b1896112ca004c02c896d02c625a41fb867b11b21c9422688d111b608d434a877d01ca25bc261835f0a9e2cec2b481171491058e4b3813912ee25a208bc3c30766085a040c9610cf625ac21b897509f21d3c10082b51589013621b8617009901d61df83b1042d01664b3896512c2066433d83f700ea1ff4215896d00b22dec1c1827904ee1d5c4c78b2905c625a41708a630102258c24f8409006e1ba44a988ad158901664b087fd00ea30146468aef0bb206645bc83970bea229c29a89650cf6004c4b58cdf086e1cec4af89f11aba363c2388b290fbe2c1c4e6854f1a3a2e2c52688370a7a33d45ff879d156a277c3e28c0f140e197c64a87630b0a23144eb88e3164a01645868cfd19d22ea45e181e2810325843fe89650cf60b8c1fb842b1302138c3754075980a323457785d903322de41cb85f5114e14d44b083f712ca19ec4b38bd900ba303c32f896d0ffa10ac08b8b07047a2dec1c183950422347467a827904ee263c6c7807512ca06644b6823d12ce0e0c13c8277131e25843fe83f70cf610ac21b83ed023e298c170896880eb33842c2807512ca06644b6823d12ce0e0c13c8277131e045c4b189610ffa0fdc33d850313a211c4171896905c2298c456895307f60d240244075971620dc29e863709ee32543b1824114c61ba428f85170a2200dc456871d0f8a07f463482ef182233a403a84dd19fa162417c8163010109061708968810335bc040423f8f2e0f8a11ec967033225b408b8b0712c625944b087fd07ee19ec2158c05191a2bbc2ec8b79072e17d4453853500ba303c32f8bd9002625ac66f843712be16146ae83ed1b1e11c43ea87df13a234745c58cf5106e047c29e879d156a230c5ff8a6311c613dc64a876313ae2c9402c8b0d19fa33a44b48ba905c231a42a78a4d0f89045e4b289610ffa0fdc33d842b08de27c4377898112d62dec1c1839504f209dc3ab85b7022e263c0708037135a1c6c154419992ce318c4b6412992d60ea427f83aa8027004c4b4411191ba051c32c410f8286)) (q (ReplayFast.packedGroup 6 0xb4404f80cb0942091c3e680cd10ea263c2ca81d8819b25bc3f78971014a25944b0867b0ffa0fdc215896f041e00dc007896f04a22dc40bf40cb92e21d4c23c87df022902964b289610cf61ff41fb842b12de083c01b846f14de144c49b8134813b0d7c1188428802725c43a9896112ca003c2e489250026259c4bc896c802709044b78263042d003e009800f12c211fc4b8409b90f62f0c1504059919e0164540879d13ad020630e89d680e70d7c4da4029996e32e436683d500520b9c4be404395de0e5c5e68be119ea233c54089d70f3a20b42648aef12c2016454084eb1865003e4b289690102004c4b8875312c21ff44b68c0512ce323457785d9001e03345bc86990cf60fdc4af8ae305c617d421584a112d6338445380730a6a363c0528921041e00dc0658937008625c44b0867b0ffa0b8c1fb842b0942083c01b875306be05340b087e912c60b540e5809b0a9a0f945268b4100a60fec4568335066608cc0a4898f013a30ea04dc971041e24843a9865907c61e343c281fd1492055c42785eb0dd215bc531854f0665010e6b68135160e06a468e8ca3008615345a08a4d10822d441fd88b5115a16141708143171614f431b89df181e2d1461f84c919ea0a9a021c9710ea625843fe867b07ee10ac107803712be25ac25080731242259c57182e3019606a43f482d512c619641f1878d00021e140fe8a4901a6026c4c78b2f02ae010a069c96712c6072c4b0867b05c61b2c2a7898f149a01e41fd839b01a5029600780cd12c219ec6c78c05191a2bbc2ec86990bea229c29a895f19c21ff41fb842b1aba0b8c41b801312e22de4040875312da25bc6b7887d0b120d7c67a80c302c2258c583814d1a3a1fa465182d5014a2e2c29e863713be303c32f8b450b0a01645038b01040e0ba451883e71186103415341a992c6259c11a87cd013e154c16881a911161654616898f03b300040fb83e304160f943c3805308a2243209ac9610ffa19ec1fb842b082a29bc32c813482af0e742fe83b50dd2153c4c540cb92e2083c01b8921082a0fdc33d87530ffa045410088270fda091c0ab84970a9a0f9416a880f0bd6258c5268b4100a61ba40658453013e0fec03d850f0c7e07620a6c3f7029a1eba0b0c9610cf61ff41fb842b05c6260453787250dd6298c3d7415786be0fdc3fe88270fc60cd40a6c157115a292209ac92112c22b8c0ed87850dae0b2c42f41259242171c297844d06ba0edc3158442819b25b44bc8966801f020400989710ea625843fe896708e211bc23c847512c6072c09a867b07ee003c3ec87cb0d96153c52680cd12420db4107862507c6279420186d708a228145878a4907f627842798b590bfa010a066cc05026a2584237896308e2004c4b8800f13a22e2c4b3808103961b2c2a781490fbe34743e587d9126e11e423a896d12de35bc2c48cf5002625c41af8c8d15de176434c85f5114e14d45838b7912c214f431b89df181e197c33d8a4d1b1e357420a83f712c61ff42e38925019a22ac647883b00f22c3c651882b168a2d44636812512c219ec21b84f512e904966708c3f029a13241038a31054d033633d8a4d07ee2e8c06640438bd6213a007c013026a02044b6896112ce11d44b884790ea604544b7835f018616242378471001e25bc1af887d12c6072c0288125028605840218b5d04761bcc01b86d11346306a007cb8b12e224942e38b8719c230146468aef0bb21a642fa88a70a6a25842378b0716f214f431b89df181e197c2c28753108e23c467a847508f204546b7896f1b1e357441b841507ee19ec3fe800f06be0fdc33d847508f21ff43e7823502ae326c64785a70b560332007cd1d13ea328c407800f140e2c7458d8a31189a13b445586ea818708ec3798037066a268c06140cd8e3a306c11f4043819a018402189ea826b020409a8960810325a46028c8d17b22bbc2ec882d0be214d40098971124a171c4b0876f0ea61ff407282131b1e086434c867b07ee10544af8ae30bea1284670805d181e197c2c2823d041e00dc1238937042e34743f48ca3101a2d14130801312e21d4c10989610ffa1dbc10c823d041e00dc4b3896d010219ec1fb84a1042e1fa416a8ca31a3a171c4928415048e24dc4af8ce1180a32345ec8aef0bb220b42f885350d3217d402e8c0f0cbe16146ae883716f2363c0f58b07014a2e2c29e863709ee32543b18cab09921ffc4718ce909ba2c940fc84e504b215345a08a4d1082099467a8cfc84b325c410784150b8e20b45ec8c8d0cb20f8c34f878503322f0c12c42619ada09842a68b41149a21045a88c3f099233d4153426192e2171c32c82510ce21a7c45d85f912fa0d5c545425986f22f2a10bc20f0a5e19ec49285c701ca1dbc120821706d209442a68b41149a0fec36a8863078a0f0454342518cb20d42123c9710ea6211c08a87ed11e217f42a68b6a84830d7c10b423d842608644b087fd0cf60fdc009897112da020449285c70ea625bc6b7858906be085c68e857d04761fa416a80a517160232052c96713a2043c1d180a50dd108664b6897912cd084e0098971124a171c07289610ede11e4109821906da083c33881370f1a1e140fe8a49073a0fdc33d85c7076a153c13082e103aa298c23b8a8a8433084c4b0801312e211c449285c712da02044b78d6f0b120d7c10b8d1d13a2) (ReplayFast.packedGroup 6 0x25944b584370b8e1cfc49f4329968a2bdc13e42fb92c20fc417d42af94760aba18ccbef16ea1f4218bc0a712890c163228944814f029c322427384e6191217dc4d509510bbe489871e8547275c26e879d054509b64078926829f26e43b340398072053c2d0426b82f600e4399422984521634590409188f202420f9c1f308ad039e1a980e70f3630bc58741918426085c51f826b04da06444dc42ed8fc226f2175c96108de0fba0ffc79d03fd0ba64b5863b0c2e136a173c9610cf6145c2b189a507f50b663fb8960859718f44478546857312d415c419f8f4e278c267407592c225ac21b81570c2e18ec3b9819f125601d20cfc961086e1d741fd84a50be6067a15ec35318ba228215cc4b10d4d0ad612c8d82856308fc51d8519055f360c3e842a98fa21462153c43d00590a8e6708bee852f26a41fd85230c4d09f659282638a8a23a4123827d0a31021e1308263010d0a363a08a3b04dd08f667a823c80cb176403285f5114e07e44588c0f0cbe086452d876284fb2dcc13087408053294c51c8028835f0dac0e681ae814f176405381d084e71ac4296871880573624015426f9b123202132cd871139098e6c3878284c3361c64042599ac223fa128cc970cc5091e6c7891c8483363c47e423f9b1e226211ec66b119d08662c288ce842f31b446142138cd6230a103cc6d118907fe33588c483f312244ef41eb97fe277a056c0ad0ce9076e0568cea83b3302c67541d788e625a20d4c97912d1008e2e08022804309444b7401b80360082064c0c912e100c64958030815f02bc4b2416388ca258c5838855091105864b68b2711162d920abc00f12de25a433e896c810302045924091812225820a7c1ff177d053633d87f7024104d62e3862b139504ce0a48b26824325ac21b84bb174618ea069c5d113f903364b888fb0b8e071203bc46900ed02461f5895c811b16a42d6870e80cb02440e8405986c2050c284404d97b220b45c0400f801e25a2017c96f1ade16244748b7319ea00ba009c8050099003e0098965051a019457785d9019a2de41cb85f5114e004c4b289f1160e258433d895f001e32344b38c0508aa05bc0bb81750a6a32545e18bd910c220b41cc865f0cc61e9402c800f00ca259c0bb8175002625844b280cd0cf617244b689f112c60b442108a2b02de257c238843712ea201439d831708f21f7c074811f03ba0da41af8a630e0622ac004896f159e052c0cd880309ea14bc495864108fa039402982550b42244448240599a3a0c5c23c8d8f084220ec5c582a101d220dc08f887b06be1c0c608881d12de200c0008c29041e33d402c4065802625941468961019a2594009808d12e219ec4af896711be0c5c61480370d7e01940a7896e811b004c4b2828d002625944b888fb019a25844af8121171625b4046896512e2003c2e4801311f607143ef895e811b3474069896f1ade1624046412192ce2584009896512be19ec1fb814305c2237c18b847914c61c9a069c97106da19c2066c01312ca03344b084370db903364b3897912d9032e072897e818708342b040a58d0e168a02ccd5d0f3a2314471896f15de25841aa89d71afe3604090889511260b62021c47907d1004e009896712c211ec4b2866f001e17240994013802625ac4b2800f0b9225840b7817702ea20ec02183f70cf625b41ca80a506be016461240a592de24ac29780e50ffa1dbc2be8369014a298c3818acf1116263c2c681f704160bd41da85ab0ac10296374838d0a2e144452483fb006e15a44c189a3070a0ac202cc27714c1010e4bc896c802725944b0897111f2323457785d90086003c5e18441082e02945bc83970cd222c45e6896107ee004c3fe89650cf610ac0b6816b12e21d4c4b68d1d19c201944b78d6d0402363c210893b1716301441b853d181e271c32f858519ea328c6468ce10ec6357402c8c6702c501964b083f70ffa259433d842b001e05ac0b6883b06be323c37485170a2200dc0328c29000210a2052c13912ee25b204ec34314e1010e00989710ea625944b0876f0086259c23d893b0cde2a3c38882eb0cb5010e0098d1d12c2259404e8d5d19c232345ec8aef0bb220b42f88b79072e17d443088b112e211fc6028c0f0cbe16144b681eb160e010c5c5853d0c6e13dc3b184c911c632546c7883717860a8443d8c1119d2137459281f909ca13f415c8ca31795010e009896512c21dbc4b8809d0186083c01b8753040224dc6708c8d17b22bbc2ec882d0be22de41cb85f510c222c423f8c05181e197c2c28d8f1aba003c2e4892501ca25b40f58b0712c634740a18bc3179a13dc3b18cf50196202c6b68ca3008602940b140cb8cf610541fb87fd0d8e0eec2308a491516162c2b440c399c232345ec8aef0bb2259441685f1013a2de41cb85f510c222c44b08971002611fc6028c0f0cbe16146c78d5d001e172449280e50cf60fdc4b681eb160e1dbc3fe8d1d12de35bc1af858901862f0c5e684f7192a1d8c0eb8ce9175221ec15085e10286202c51883bb158a1ba2052c17b15fd02764bc896c802725b44b8896512c2004c47c8965001e17244b8893b0ea608d44b081a30a9621141968a350bfa1b72009c9710ea625843fe896d046a25ac4b2800f0b92259c009816b02da02744b78921014a25b44bc8966814b0fdc20a867b041e10ac01b80a512c6))) (q (q (ReplayFast.packedGroup 6 0x197c67a80a5133a26e46518081968a177c51f821902a2238c3918a53010205c2052cb790d32031c04fcaf1025a2c1a044c9250c26022203bc3110626012463b407580ce25c404f820f0e8e022c0a1800512161ee403a8af10fee02c44f9882f06da140c03b896906de17ec05d407580ea2de421f8143011600145e1841700ce25c404f88fb12161ee442a8c050d32157c35e8c0f12421e744b68d5d12d2040c2fd89591522323468e82330cbe2a8c5ec8c2301ca20b450d899d160e2d444dc8ca30bc2314c51f887b13322f2c10381db11c613745928355161a33d467e409f92de016403a879d16f210fc57886990bea25bc1b08d6f00ce25c447d81cf10aa050c0028c0515d2242c3dc855f0d7a19fc5e18c0f12d2027c3518b87066624cc49b895b0a12274c5488a630466323468e8a290cbe2f64072882d143626744dc8b511946194451f8999040e02943f9874700be20444b982cf089a2df42c3838f0e861e4a052cb070bc233d443d89d717962c9405240598cf61fdc21b806712e223ec0a1890b11be25b402c825f0a06298c45683f70152266c61482ab0c0d02960ed836a813f019c492897080eb0014510403999fa0e12007c00f12d200e40a185e88073003c4b48227027625c401c896502ae2584297876f0ea625b41a0862100ea0db44188943090219641358b5b0eaa052c0a483eb12c62a94624867b14221ff420a8201006e0b8c49b87e907f6203431f87a1014a0c2a03ac969001e04ec0ab896512da188401c834112e21d4c4b0876f0a5e171c11389210ce2129c34f88f5126e04944b18075013e003c4b4822714aa25b204fc67b07b20fdc01b8203001e089c159809f014209d41388c4a8407080c552828508f20ee461486250d761c4c1568442850b25841fb867b0ffa1fa42508b670bfa2782101c32f0a9a0082048c687088501d64b2813b12e2003c4b4815712da188433885c70d3e129c49b8125160e328c1338aef03a217645e1841712421434602833d116a19a46078d6d1aba2e2c0488ce112c2000c51885b3152e244c38f85df18a601d45f9823d17de137429982030fbe34740a88b2518020d745818b0d19ea33f2101c1570a5e25a4007813b12ca25b44b88227068219c4253893712c21ff41f9833703ce080c27784f10d2622ec56785a080eb16cc4b08a31180a2e2c57781e300ea2de2092c8f50b8e055c4b0846f0d2a12342f985f90c02135426b88bb024909ae0ab800f090219644b6854f06821d54200422d98ae0e320f9c9a31681054611e88e317de03ac0b8413b807225940ab800f12c225b41a0839503f624ac4b482270a5e1d545aa89c905c22b3c0a581490cf604ec2c687b114fa1dbc0f9896112ca003c09d867b0f62055c297815100420fac2b7822d0daa26a419d8a48845b055c007885d10c6232c56d828483e704345b2820b01ca0bd20f6c3470ec60d2207cc2ed0fc203e2090c261056103e626e80c3847a09f2057cd6d04f902464b280af0122055c4b8892112c22fc43b78658815f258405781390a9e00e44b2800f027619ec3d8814b029216344b68157072a24ac1a0896914fa124441e838303e6030a057c96d001e02bc1138968815f2c9c007403992d600e44b889610fee1d3203acb55001d00e601c800f12d2089c4ac403992c225944b5843715de17645e1841702ae003c5c581d10cd20bec5bc867b106e14f448989ab024234743fb873b12d2089c01c800f12d2089c4b282fb12c219ec4b68341159e29344b2896b00ea0bec4b481ed045a25b400781571256089c1a08acf1206241c39d89610fee19ec21b82e90a3e2d845b389e080732f64416852f054225b46198341151a28dc567803901f223ec4838903001e25ac4b0896d0c4235b44b2867b086e1fdc0ab852f00722bbc2ec8bc3082e074433484410a7218346ae892b01221cec3ce8cdf19ea0d1c13585a709a2012405786871112170c30a86430d5109ae67a81570a5e24ac4b5873b0f3a337c5b0880d101e2d9c65185a30bbe1a1c4eb84bf04f908b64b5873b12c21fdc4b284370c760bec4b089650cf6003c4b4822712da0d045678a4c83db072c4b087f70cf610dc0bd815f030e0fc413581ed05d610e42458b290c9e2c3c2a7814b00f21ec41f08511185504864b2896105f619ec4b5843702ae003c116896905b21cec495852f12da0d04546862105c22b3c0a581490072190407c839d11f60d1441940f992ca258433d896b086e2e0c2cb812105ce03e217dc00f16aa25a203ac07512d2003c0a185e880eb003c4b6834112d2089c0ab896512c625844b58437151a1fdc39d846f159e067c33d82fb00e90e4e29d8086851b091c1468518871b14cc0b8cb7314ea05c217ac56105e90e165868c5706ab2a6c1aa409192c21fdc04842658a7605c6130826502e10d561ae83551ada16244b6438193b21a1c5454379961a2a6c1aa4357982e23dc120835709250dae67e8b0d0a8a0d721aac53b06a90d7660b88f7048214641abc89b04de357451d43558482098455f435184320d264eb827c818725b4007817702ea184454685c9164e030c4014345801e25b41a08965017e05dc0ba8611159e055c54685c90a5e258433d896b0fee10dc01c80c310062c9a061c96112ca10dc007896d0682055c29781f505ea0f340f7862d01850cee2188866865b) (ReplayFast.packedGroup 6 0x11843e0879e825b32340028b8b105a2f640058c050a6a25b44bc8b79087e20dc21685f510c2303c32f85c719c2357468e8cf501ca308c4b18b0710aa03144dc87630432238c0a1809f1ada328c51f8bef05462c945b988f7025a153c0a78b0302360d4c578826118d208fc5e5851909ca0aba096cd5d191a00145c5882d17b2002c602853512da25e45bc843f106e10b42fa8861181e197c6708c23160e03144dc87630432238c51f82a3164a2dcc47b8bef1882258c0968bc302ca0d4c5e58b0309ca220444b8a3b04de00ac45082a8829f35746468005171620b45ec800b0a6a2de421f8837085a17d44308c0f0cbe338406289b90ec6086447188f7147e2fbc67e8c41161a28ec137802b0a321f44450889711022f2c5e18164813f00144b689790b8e03940a18d5d1a3a32345c5882d17b2002c602853516f210fc41b842d0bea2184607865f19ea33846118b07018a26e43b1821911c6258c42a8589013e153c06384dd164a29d4651814f179613944408a9b04c208fc28c87d11b06096444b811b15e22f0c047409f92da16246ae8d1d191a00145c5882d17b2002c602853512f22de421f8837085a17d44308c0f0cbe338406289b90ec60864471808b10aa171c4b586c105c208ec11c823314c60ce45e1809f084e0bb457481ab09ba33f40ea81d3164a2a2c0418a7508c22c343638a9b15e2098427e823f1102146444b81308237342c68487ab0f461e841fb867b154a0c2c42086290235053e0028b8b16f2310441b8c05105a2f6443d8bc317f9050e51c8b510332223c0244131856a1f42096cc05105a00145ec80c513722e2c5bc8c4110aa20dc6708c8d05c2298c5e18bfd10f60bb426e8b2516e6098411f85190fa2360c51d84e51796075c51c8b5115e229245b78168824b25a467a8c8d000a2e2c4168bd9001624ec6028535126e24cc5138ce11aba25b468e8125000a20b45ec893b180a308c583896d12f22de406289b91aba34746468005171620b45ec800b180a14d46118b0704e61ac44308c0f0cbe33d467087630432238c49285c701ca027c17684dd19fa2c941aa8b0d09ca2c0c3df8ca3179504964b78d6f12f216241af8b79106e10fc21685f510c2303c32f8125191a20b45ec800b0a6a10fc41b842d0bea2184607865f12da25bc2c48d6f124a171c0728cf51aba347434a805f089a20443c484250a621d2c230820d06060fd4223807715e20d1c29e80511416053a092cb07018a26e46518080823713bc3438564818f20b45ec8c23160e03144dc883716f224942e380e5191a2e2c1768c6915e20fdc5528b5117de328c51f40c58d622e2c5bc88371882282a04fc0051716310441b8c05105a2f6443d8bc317f9026e2e380e50d2a026c4c28b50813732345c5882d17b2002c29a8b79087e20dc21685f510c2303c32f8ce11a3a1d8c32881510e4a1f84578809a80eb10fc2168bc31339019e10b89d700b32c94028c8e302e100e6454822c800b050c4b68005120225a2002c005192625a2002c03912d61fcc03389710e8e34746468d5d12da2f0c2e388fb19be050c0028c05124a07143ce8a01126624dc281810f03522de421f8cf5082e110429a805112da140c0d48b791aba00142c4809f00ce25c401c896b11f61d1c5008c8d000a30145e1843f088214d420b8cf50f3a34742e3882d19be050c5ec805d181e25a4651865f168a0d1c471805919ea25c447d85c7038a24dc49981c90f3a24943f987471a3a20440928459084a1fa46b78799071e28bc0b882e5164a116c4eb8bf9187d01664b18b0710aa01643dc80c715e2286c4ce85e10e3e2d4443d88c117960bb44eb8883164a0de2028c96f1ada04944b18b07039e1ee406381bd036e286c33487d716a2303c001865f12d2328c1a3807505c201442978b4511c622e461f846113ae187c3118b2508a203140b88b0f05a6038a087c08b091615cc4b1409f82ae25a201cc039192625a201cc969000a055c096896f12da04c44b48b79194600146028039160a14b406385f510c2303c2ac896d025a25bc3108c8d0cbe16246ae89631022019c4b889250ea6116467a85c71ade140c0878bc3013e338412d88fb147a046a096c12d12d105663a38500825b00140ab812c822b25c4573848512e21d4c57384830229055e1b38143038e0cac09dc16b02da20ea096c0391846258a092c9710ea6248c2e38bf10fe625cc271865882071a5454540bb86ae2a6c6b6858904c902a64b88747148500e64b48005017600e2052c9710ea61dbc1004075800a02ea01cc96917b220b40548c23160e14b42f88005180a050c033896d1202323429a8c931a3a0d9c67a89711242171c0728d5d00ea33843dc8a2106560d6c5e180a5082e26744308ca317ee26e45a28a3f0cbe1d8c11e88e3007200145108b790286022c5e187b900a22c1c03389710b8e20b45ec8855180a25341b78b5101622fbc1518af119fa2c942f0835510f62f2c08b403985a6092c0418cb713ae2fbc01c40a9828602a44b783610a1102a60028969015202ee04581cf02862ba40ac816d0a8502a6054800502861ee204fc82d17b234746468971087e105c02e8c0f010226e44ce80c7013e0e5a054c82d17b225bc4b685891aba25a44e98d1d191a35bc03a8ce100ce25c40028c0503722de45e1843f114a105c29a805d181e)) (q (ReplayFast.packedGroup 6 0x2ac21e864b01c625b44bc80050c72152c4968bad019d038e4b181cb1482063c58740cf895a008a055c96d12e205bc4b58ae104ee09e44c7821103162ba203fc149131e20ec00081f7019e29e203bcc9905d9001e4b68085127625e45138c8d00fe2494646893b180a25b4042897916f210fc0028735077a14d42fa8837144e33844b58d5d1a3a2e2c2c48077126e24cc513893b010a25ac4b682c3000a25e41af820f0132046c2a7814b029204944b1808b0f6604ec0038181030a060c5148b0f041203c41844007800a04944b18bc30116083c04c89250b8e301433286af194600145268d5d1a3a32345bc843f0e6a0ef429a88370bea2e2c5838c4103d6303c32f8cf519c2244c38f87630432238c4b1808b10aa14bc4b5896d058602ac6ae8d1d191a2de421f80050e6a0ef429a88370bea2e2c5838c4103d6303c32f8cf519c2244c38f87630432238c4b1808b10aa25ac4b682c31946001c0f18af10ede0fdc0588b0f00f210a441d8001191e0f8c2bc89488157001c0f18af10ffa1dbc1fb80b1006e2c3c22880790c4e20ec3168c8f042901de67a8d6f008e046c0a58149027602ac4b6896b124a011c08d814b029204ec6b78cf506be16246468c0512f22de421f80050e6a0ef429a85f519c2357468e8425041a16fc189831100ee01242058bc30cd2303c32f834700a22c944eb8c3f19462d12055cb0718822f0c0f582ef181e197c651808080ff25bc6b68ca319ea3014670896b1aba25b468e800517162de441b820f087e026439a85f5077a14d403f854f029605240928963160e022c6208bc303d60bbc607865f009602045e0839511ca05bc2c6898f100e07dc0c780ab161d01fe6028b79087e001439a83bd0a6a17d41078099106e33d44b5896d058633846ae8d1d17162ba40b7816d02d6060c5e1883b0cd21fbc1958c0f06ca197c0448963160e022c6208681161e0bbc0db80db01c60202023c1cb031606244b180ef008d012e4b1808b0bae35fc6c0831b18020c8c19083250096145403f82cd05a6060c4ff8664811314bc2e38695091a20442ce83ff011104ee1ca858d162d001e670896b191a0bb426e8cfd164a0d5458681171a12342c4948bcb0f56001a092c5c70d2a12344088bad0111046e360813b15d102662e381d50396258c079848d089a204451784cb011102164b4811b12da25c44b58395010a0e24637892b04ee09e40ba896f10062ae2042cc8d000a2e2c4168bd90016046c4b6897916f210fc41b842d0bea21844588d1d19ea33844b58d5d010a32340028b8b105a2f64005811b12e225b44bc8b79087e20dc21685f510c222c468e8cf512d60e541618ce11aba162406a86c105c208ec11c823314c60ce422b84270eae1634108856d073e0e9407e864713f2316449a85c11272134c2058c7701ca290400a8d6f013206342568125166d026658380c51356197c1a3827d13ae30fc6518b44810b25bc6b6852f1846258c58380c5188226ac32f80f918b21a2c2a589350b8224e461082430ff211445a886310c5218bc2308099068e053c4eb827d186e0d4c03e84bf0c8601c406c8b190fe2208c3d1808482d3308c4b1862d088a039422f8c06829f10fc21685f510c226ac6708c8d187e328c5a2412d92da35fc6c0889305ba126a04cc841013222ec0f440f999c230144dc87630ca203e443d8bc317f903e66ae8cf519c20864471896d05da03e426e8cfd1afe36045928325112a2dcc63b88f7161a0a32092c51f0e5900562e0854b0d1610f461182f90ed61fe42288461161e0054363819507f202da07ec97112d625b406a86c1047208cc2138211073e0b0c1708339074a03f41ca84570eae08ec2c48c8d000a2e2c4168bd9001625e45bc843f106e10b42fa8861116233846ae8d1d180a303c32f807513721d8c10c81250362020c4eb827d1ade14bc61180b2824b10fc21685f510c2303c646865119c21d8c4168bd9001622c432f8d1d12c62c1461187251ade2bc463480f881ab25c40a581490b1a265c08640b3811625c44bc839505861b0417082390466298c19c8457084e1634574806b04221ca40e98849110a0e7c17e8a4108a20b3415f8b3701aa147c12686e9165e0b6c1fc82810165046e08d896882432dcc090411b824a23444b688d7191a00145c5882d17b2002c49d8c050a6a171c49b8933144e33846ae8d1d12f22de441b83d9087e10b42fa8861181e197c096896f1ade162467a80e5029e153c0ab885502d22c1c06289b90ec6086447188e90332137467e8b2516e6098411f85190fa2360c51d8b0d022e046c5788bc309f9053e09288d1000a171c4b6896b127624cc49b812d12de039467a85891ade32345c5882d17b2002c602853512f22de421f8837085a17d44308c0f0cbe33846ae8d1d0d820b8411d82390466298c19c8075084e26e4574876303aa086462188e316a223a40a781b103a6020c4eb8b2516e6098411f85190fa2360c51d8b0d19fa2fbc6518a3e833320b45ec80c5137220dc5bc8c8d17160bb46348af107ee2a945a88bef194628fa0b4c5c701ca1a5422688110f1212b43a586290c5e118452483ff07ea1064270849d061627ec22941578b8e24dc4998a2712c61a54226881113ee1e24212828908c21f643e08a2f06e227b20a7c5c7126e24cc5138963089a20443c484250512) (ReplayFast.packedGroup 6 0x27144718a01002e258c42a8b0712da33f458683551536235c55781351556010a00bc20f0b8e1fcc3a4810314f200dc00b4143841e171c5c58b79087e20dc2168bd91416031429e8b07160a2bc43a481a508de31ea09bc9230b8e32e40a18461043e2be2074c06b000a001c6ae896d01d225b4002800700d605ac6b685891aba34746468b8b105a2f640058b79087e20dc21685f510c222c46118b07018a2fdc32f879d19be310409b8763138a238c6518a3f030230345928a75048e14643a0826115362c3467a8cfc81d325bc2c48d6f0f3a337c6468b8b105a2f640058b79087e20dc21685f510c222c468e896919460d7c0c28c05158624d432589390526063439d8b8b16f210fc41b842d0fe6282c062853d160e2bc440884e308da03a20c6cbf70cbe2d140c68c3f138a09f467a89d6832b19843ba418d98b232dc65c86cd08162d443978311132a03920c4c65f03d906164b7896906be328c2c48d6f0f3a32345c5882d17b2002c5bc843f106e10b42fa886111623474607865f0306271413e8cf513ad060e6468b79087e2e2c41b842d0bea21846078b450e7620b45ec87f30ec626e448b80c50a7a2c1c578874909c61c9411d80e8830324ac5f78a53147226a403b86530ff101de646800517162de46118b07188220dc5ec8c0500ee2f0c5fe416b991a2e2c4168bd900162de421f8837085a17d443088b118462c1c0628bf70cbe1e7466f8c41026e1d8c4e28d1d12d2328c67a8104826f20dc4168bd918662f0c5fe4105991a1d8c51f80ef9aba238c4b689d7164a09f45b98d7f1b0223dc44a8325048e102c28c8bef026d021e5868a751536021a055cc8d194625a443d807719fa22a45928a75048e14643a0826115362c344f38d091a162c0c263888080eb20dc5bc8bd90fe62e2c5fe82a118822bc4583846f086e0fdc33d8695095612bc451406b92da05ac4b785891ade001c3ce873b19ea02ac4b8839505862de421f8005171620dc21685f510c220b45ec87f31aba323468e896919460a9c06a82e10d82298c19c823b047208cc213810d070e31bc394828b050e0e941cf806b13f231642a5864b09a6261c52080750ca6311203aca63115a04141dd406b92e2109c00588b1180a01d40358c0f13722c4c32f8b45147e03ba0b5cc2312c624ac29780070e7625b405587f312d205ac6b680d505c202cc3608a630c8e316449a854b0ca624e43fc823b08da261c314862f08c2190c5b38023110e10420b5c00517162de421f8837085a17d44308c23160e31045ec80c5135632346518b45105a002c458865f1256001c3ce8cf512da02ac4b883951aba34740b585c114fa055c13b8279131e05a20b5c00517162de421f8837085a17d44308c23160e31045ec80c5135632346518b45105a002c458865f125614bc003879d19ea02ac3f98d5d1a3a03940ab864718b224d42a5864b12721fe45a886290c5e118402a816b01de28fc6198bc317f905ae61b807d097e190c58c882282af30144dc8a3f0426238c5e18bfd10f602b44eb8b2504fa2dcc03e88f714a6091c5e5851903b604de3a08cfd136e09ba077c21313320d22055c0071276289c49989370156235c46883d902ae2de421f8005171620dc21685f510c230146078c8d105a2f640a78b07018a26e432888550b8e03943ce8cf512da357468e80ef16f210fc0028b8b106e10b42fa8861180a303c646882d17b2053c58380c51372194442a85c701ca1e7467a800b1162197c68e8143042e238c6518a3f1332275c59281371a3a1e745bc843f000a2e2c41b842d0bea21846028c0f191a20b45ec80c5137219442e380e5028628fc4cc89d7164a002c458865f042e238c42a858914ea010a09bcd6d16e623dc09a40ef92de35bc2c48ca3147e2f0c07840ab96f210fc0028b8b106e10b42fa88611276301460785c7126e24cc513882d17b2001c6ae896d191a3474055896f1ade162467a879d124a03940a78963160e215406289b90ca203bc6518a3e81e320b45ec800b087e10b42fa88611162303c32f821311c623a46208bfd10f602b44eb8b2516e6098411f85190fa2360c51d8b0d01e233f209acb7316f231043ce83d90b8e20dc4168bd9191a34745e180431afe360461b816500fa22445e581db19fa2c3451d826f005614643e888a1011e2bc433d81e50c0a05ac2ae862913b2015432183d280872de4620879d07b2171c41b882d17b2323468e8bc317fa21ec5e581db19fa2c3454d8261047e14643e88d8304b2023c57881350ede19ec0f2801302d600dc2ae873d008604da0b5c5c70ede0fdc33d8605006e11844cd40ef905a2f64005843f085a17d443088b1181e197c1098051164a275c4cc80ad16a203bc634414f8e9224942e387f3059e2044226803716fa005c57c40f183b62f2c27e8b5101df04d457840178d7e005a071c62b14360872055cb79087e00145c58837085a17d4430893b180a303c646882d17b2001c47d8671105e02ac58380c5137219444b18855041e248c00588b10cbe171c49b89331aba34743ce80e50286328c51f8999047a238c67a89d7164a0d545868cfd03b22f2c6348af1026a1dbc614801303e61962055c74914f1001e0038968810b28fc5e182ee800f02144b5896d0586001c4b88ae1072a05bc3ab827704f2057464482111032263c4b782e10672)))) (q (q (q (ReplayFast.packedGroup 6 0x1431c8c050b622de421f87351716191429e81eb181e2d1418285350cbe169c526867f0cee1a040a5810b160a12dc25c8a830b4a28a42908001145d03064b18b07036231045e181eb05de303c328865f00cf35bc4b48ca30bae28fc0608cf51332019a085ccf5191a34745038a3f0426014459289d7133232dc65c86cd0e5e042a0b8c79d011a32340028639180a2e2c5bc843f0e6a0c1429a85b10c8a2c1c62081eb181e197c4b18bc305de19440d881cb10aa05ec0da8aff081a34744b48ca30bae28fc060899903fe238c67a89d7164a05c41aa8d6d161a046c67e854f03b229345e5867b14ad024e6468013000a25b40038017033218e46028b8b16f210fc39a83050a6a19143ce817b036a2bfc2d88d5d1a3a25c40b781b112c62c140e38005002e25b400980070332073c37987d9035a024c0e985511345074e11d85250a2e169c39d8027149a0f3c45d87ef0a1e0f2c33b81490ad614145b286fd0ee906b611d80050c7225c40b781c3035a15444d141ad8a4a25c40b788190b4e009c52683cf0eaa1abc0d68339067e073420741cf800a25b400b8013000e0664408897102de1cec3f9810f0fd2120c0e780f31345073e29285a7004e29341e788bb079619dc357850503aa0ae42d241c7988225bc6b781eb040a303c66f8bc305de33d40c441b18c72022c0e5816f0df21abc2a78a4c835b169c28b8525059629340cf88bb0d39069629e81ad15e106664bc89688027001c39d80170fe625b468e8013006a191c4fc864b1276195c4b48ca312e225e40b7805b0bae06040c68cdf191a00145bc843f0e6a0ef441b8b8b0c8a2c1c62081eb1162258c42a8cf50f3a062c52983f50b5622d42f3834703ce159c5788163135601ac5e1834e831b25bc43e8c61158204a20c5cab70d8a008a0c0c96312e205bc40c82c315c20a3c1088bc104ee0a0c1d3898f05c2210c19c81b7148225ec1668c8300f6093c126832a80b725c439d87f3058a204402d85110d6603ac4b78205025103ae180892d07be0eaa042c0eb00a1004e0038017015623ec6028005106e1e7439d87f31aba25b46468d1d171625a4651897916f210fc39a83bd0c8a14d40098cdf0fae28040018a53116a04d44b78d6f10fa162467a834700862c1c2eb8c4107ce2f0c0f58c6105de303c3b38050808734746468c05000a10fc39a83bd0a6a22d466f834711c623a45c58645106e010c578853d03d6303c5a28c3f13ae2c945b98261047e14643e88d8314762c3467e808517dd04d66468c05000a25b44b4897916f210fc39a83bd0a6a328c52988b50b560fd40018b8b0c8a02ac41b879d0e761fcc6ae8d1d011a258c58385d70116072c6208b47178607ac1778c0f0ca228fc3b18bef03fe30344718b2514ea33d467e8b0d06aa2a6c0b786f90c9e0984357854f047e1acc2b485190a3e298c3e88d83147635b436189c905e60bc441d837703fa0c1c235412780a228fc07889d4820725bc1af816f072a0ea41c580b504f2263c2148a1705c20b7c09140f1993202b2046c20f0e761fcc271808d041e1cec3f984e312e6238453c408d8ba6049a009cc8d180a00144b6801712d225e45bc843f0e6a0ef429a8b8b0c8a328c00380ab11f624dc49988370f3a1cec6ae8d1d0b8e249467a808d000e1cec00b80ab12da24944b48cf5191a3014002897916f210fc39a83bd0a6a2e2c3228ca3106e1e746ae8d1d041e14bc078814301322d444b18b07009622d442a8c41178607ac1778c0f0ca228fc10b89990546238c592801312c6022c16188d702de2f0437c864f0296263c41d813b0b1a07dc1d085bd04160e9c0c783dd161e1d5419c8a4080272fc41aa8051105e2c346b68cfd023621940ec854f1796078c578876f063e004a046c96f1ade011c2c4811b0a9e052c0a4813b17e2040c492873b0fe6204422c86950e9212b42128617011a0e3c1ff8b7d0a521692081cb0718822f0c30181eb05de2d446078651147e22d410b899905460162055cd1d12da35743ce8c0512d2328c002897112f22de421f87351716191467a8c8d106e040c66f8135077a14d40b7873b0fe620b40a18963160e175c42a808b03961be46208bc30d5e012c2a781eb05de303c3288a3f0ec6197c0c482131ada238c09483a90156000c1fa85ab0d66166429b86c30ad2147c5788a6314ce0bc20b5c97102de2b84108827904ee062c28e414f820a01ac6b68a53025101ae6468b45187e275c5928d5d11c625b451f806b0209050e3a4869510221cec495830101e6268c5d64135991a25c44bc8b79087e0ef429a896f1ade31842c4840b178622d43348347181e0ca2081c97102de2b84108827904ee263c0c58ae880871fcc21b846f07ee19ec2cb8042805735744b689e7147609bc01585190fa20af46c140f18b8e23ec30140e98d0e1eea00bc96d002e25e44b4408792ae06aa035cbef1ada33f42c48086802f328c67a8c8d01d224ec602882d000a2f640038a27126624dc0a78b07018a26e451f896d002e25bc2c48d6f1aba34745c58b79087e20dc21685f510c2303c3ce806b0ca2258c42a88fb14022f0c07840438eba181a00bccf51a3a32340358cdf16f210fc0028b8b106e10b42fa886101d224ec6028c0f105a001c513814313721d8c3ce8933126e23ec09b8ca3147e2fbc6068b251aba2f6400588b10cbe) (ReplayFast.packedGroup 6 0x30140028b8b16f210fc41b842d060a14d4322801d12de004c4b18b0718822f0c0f582ef181e197c016896d1aba171c01dc96f0b1232343288d6f0026001c68e8969194633d40408ce111f61e741d7811d00cd00b60e5808b0c9e1be40a5813b12d900764b681a912de25b42c480130b8e001449280e50ea6001c4168bd91ade30145c58b79106e10fc216801d15ce20d416788110076017c34a848315e200dc02b85310f6e14f46ae8a0b137225a404d844d102225bc3a9835f148e11643a5820d0db2000c181837b05321b0a00ecc8d180a00145c5882d17b2002c29a8b79087e20dc216864510c2303c32f896f12da16240038d6f1a3a2c1c06289b9003a25b44b1808b0586001c0098753124a171c497896f12d20d7c016840d0c56310c57c81d508a22c3c06d80df01ba03643058a1506722212016c96d12de33d4646882d180a00145ec8b07018a26e46518a3f1aba2e2c5bc843f106e10b43228861181e1944620800b0a6a197c2c48007002624942e380e51ade34745a88999054608f459288e314ea005443d8bc317f900760668d5d19c2328c67a8080802b0a8c5e58b2503b62dcc67e8261022e0642009c01d12e200540b78013087a001c6468d1d000a2e2c0ae8d6d12da0e541c182c319ea32243ab827704f220640b3898f12c62c1c42184e70d6209cc5e181b716f20c1435e8b13106e31046ae88b1122626ac32f802d191a2e2c58386b1060a258c4b882730d7a22c432f84e7106e2de45e1885519ea10f468e847b15e20d3c328897112c605bc1c1827904ee263c4218395191205746b68c8d12d2328c0c082e1147e338419c867901062714077402d907225a465182d50bae06041708b450a2a338419c8c01187e020c1a8401d802a05744b7401592da06a44b88005000e004c016896d072a32345c5882d17b2002c6118b0704e61ac443088b112c6215462c8c21088a2d44228868b0b8210f45bc80c5106e252c6ae8bf708f62bc467a88771866007400380130b821a2c4a5896d002a28743e3809312d100560028007002600b44168b8b18462c1c13986b110c22f640628bf7191a20dc4b1885516f21704345894b08f62bc443b8c330ca225b44b88cf5001622c432f82c30cda0e5462c8c21088a2d44495826d1a3a25a465180d50d820d7c51f82e1047202dc4cc823d14c60ce4064821102120e941cf8c77148201ac04e8014803b35b400e8b47025a25a406c82e1033a2c3a00ecc8d0ca2197c68e801d194628fa04ec1dd19c100b64b681a912de25b467a8005002631642e0868b002e16246b78b8b105a2f640058007191a34745bc88370a9619b44a5843f085a183c148847b0c8a21844b18b0714162bc4458885510ee2fdc619865f0ca2357400e8ca3147d00764cc82a30185005e4b48a531472102c5a889a90039004e4b6816b12da06a4016896d1846258c495852f0026005c4b44013800a25c40168c23160e2f644168963011602cc6468c05106e25b45e18b8b16f231045fe887b0fc209cc3588861181e194400585350cbe03c411e899d19ea0e5468e8d6d1aba03e43ce89d7194609f40ab815f1afe360403e8895002500b64b7815d005900ee408813e805b00b44b4402f83a22e2c54b81a4805b25b44b78cf512e200b41ca800706be035404e8d5d0d820ccc11d82390466298c19c810d084e1d5c2db8211035603f41d280830fe618246028005171625b45e184fb00ba303c646882d17b22de421f8837085a26744dc8651001614d432f8cf5000e34745838c4117fa21ec3f080ad047a275c4718b25005e076c176803b19c22bc439d876f14fe047a04ec09d056e21ca0d6c48b15ca258a0d2c8371415064651d823f032106664c28a1b0fa506466c187d10925021e367808682ef148c4c280e302eb1a545af40b38d62301405941718b5631241fe859e824f07040da817b0d2a0a5a042c7e105da08f404240d381a60f8a08dc4e70361042e49284ac81eb0fd459640c18fe6227a05bc17702ea068c64540b39372115443980c4812725c41ca835f01aa0cac11d823904660dcc3ab84568077258c42a8b07180a08da00bc0d50165004e6118963125614bc0af81bb01ca111401185c914fa21241108ae8800f001c3ce896d002605ec0da8aff000a16c420680171aba323468e8b8b03322de431c843f180a1cd432283050a6a024c0b880c112da35740038017002606640498933126e02dc408896d1aba001c00b80130332024c0b8896f0e761fcc46b88db075225cc4fe896916fa0d7c01d8aad0626012205bc17112de35bc64680050c7230145c58b79087e1cd418285350c8a145c3ce873b02f606d457f85b103821fcc4b48ca310fa0d7c07a80b70116043c582823b1882323c64d81eb150a29346078af10cee197c5a2810a816f07040b8896910fa03d44b7835f19461cec3f984e31ade23ec64680050c7230145c58b79087e1cd418285350c8a145c2d3879d02f606d457f85b1081a046c11d86f3191e326c2e8856b01f62a1452681a507f21bdc37e8af10cee07ac45a8c0f168a042c58285d50bc602dc4a3411b99ea204464680050c7230145c58b79087e1cd418285350c8a1e7439d817b036a2bfc2d887f31a3a1c943f48af10a7a07ac607865f168a06b42a782e102360cfc0e581cd17862c1448982ef0a6e064409341ad991a)) (q (ReplayFast.packedGroup 6 0x2c1c13986b110c2303c32f8963011602cc3b189c5194625a468e8077181a2c942a2801b002625ac4b680070f3a34742c48d5d14ea091c249874104c22a6c5868cf519f9006e6b68cf502090056003801312d603344b78007002625ac39d87f3003600541ed848b0445005600d816f000e004c4b5896912de0d7c00a88fb0e76007408d896315ce0564537848b090608ec3798c9b191e034c2e880fb11a6011c332401d8036004c4b58969002a25b467a896f0b122de41d4816f06be1cec47d8a011ade328c3ce87f302522d4400180570bae010c6ae401b8036318c4b6401b802625ac00a89250b8e25a44b7835f11f635bc6518c050fe6337c002818312da16246ae801b0476009464d8c8f00321f5c62181750331006e0028013000e25ac20a89250b8e20b45ec873b11f628046518969180a1fcc646815914d21fac4b18b07101a203c0598a3f003600a45a887bf15f2310c06c81128037337c4b5879d171620b45ec800b0a6a2de421f87350c8a2184607865f138a347447188e917de30345928b7304c208fc24987d11b0628ec5868cf519f900661fa85ab137e03d200ac019191a30140028b8b16f210fc41b842d060a14d43228d6f12de004c4b5879d19be347400d896d0b122f0c67a80ab1aba19a408d8c0f160a005200dc01312d630140028cdf12da35740c2401998c625b200ac18918820bba009c0130036001c20d8b8912d2001c009801b12da173c00c84150cda152c4b78aeb12c61d4c1af85d7002a1ff423d829f07ee156c14d85710d221454406830b00ae23c41d7401595e232340028b8b0026006c5758b070d620c145bc8c4104e620dc0f588b112c6215428d89ab0cbe006400a896d1aba173c095803a803332340028b8b0026006c5758b070d620c145bc8c4104e620dc0f588b10c7235bc4b7801512c621542e780071a3a2f64416868b124a033423f80c5131a25b46ae8ce115e22fdc5a8858910ee197c61986510ec605446518a3e802b004c00d800708362e24009801b15d6258c00a896d12de0ea45e081cb02de10f42de80b5131e06cc0db8969058625bc4b18c610bae1ecc43e83e700322b1c09d82cd061a048a00ac0050026006c2e789250d1626340038aeb160e1ac441b8b8b04e62de462081eb17b203144d58c8d105a258c42a847f15e221dc6198651060a22c432f8cf5002a2f0c35b401592de25b42c48d5d0c722d446b78c8d1a3a1f84056823d11c623a46518014803700740168007022a258c045801b07b625a400985c7000a20dc5bc8007003a00b408a8963178621545838c051716029452b8005003a001c0168115160e1ac44b1801b17862e2c5bc8c41180a20dc1778c8d015233841768d1d0026129c6ae82730cd2303c3b18651060a14d432f87e1047a238c4b684dd164a02ec27289210ea6211c4788415039614bc02580851ada219442d8009009200f45298a3901222fe201ecca31795006e0028013003a001c01684a7022a258c49087530b8e211c5c58c0510aa323458386b1060a14d41398861181e197c4168bd9014a2bc401789b90ca20334670876300e204e45e1896d06860dd447888f501ca357468e883700be022c0dc803d0ea625b42e380ff01ee2194198801b00820024455806680bf35b45fe887b0fc2021411e807d11c6294c5d0805e80e3029457880cd19c220b45ec8d5d12da04545838c8d1a3a2de441b8c690fc20bb411e84dd11c62c9405d84e5178613f2016c9690026171c00e8013005a1d4c003896d01fe05bc4b68005041e1d4c04c8ae90a9e052c0a481250b1a258c1d08a4f0b7a022c41d898f074e063c0e181f703e22c3c06f85ee805b004c00e89210ea6001c2e38415041e25a40168af10ffa051c3b78111006e2a840df87eb11e2203c04f806711760082016c01d0026001c2e38d5d1a3a00145ec882d18462c1c4b1808b0166323442a892101ca25b40d48b79180a2e2c41b8c690fc209cc3588861181e194400585350cbe02b411e88e3041e10543a98071003a004c00385c71aba34740028bd9105a308c5838963011602cc6468855124203944b681a916f230145c5883718d21f8413986b110c2303c328800b0a6a197c056823d11c6162467a8ca3005a02040ed8ce109ba33f447d8b25022e023c2e381770332200c1bf8996811f29d454d8b5104c208fc24987d11b0609645e1808e81030014611896310aa2de45ec8c05160e2e2c41b8c690fc209cc3588861181e1944416800b0a6a197c056823d11c624842e380e505da13745928a7509ca220454d8261047e124c3e88d8304b2225c58187bf1786023a038cd6d00e20014611896310aa2c1c651802c80e3017c0ed8ce109ba1fcc5668b2516e62abc0388cf519f901c608b8a3b04de08fc24987d11b0635fc6c08c371122216442b800900ce1fac0f0803680cf171c40683810c85017e6ae896d05da13745928b73155e220c0158cf51101010603880d9017a02e40ad81550a0e010202bc11d0c1500b66028b8b17b220b45e184c4803b004c02b8007005a0074573848b07b5015e016801d12c6022c1ed402d8026171c003801312de00b4002805712da33d46518c8d180a2e2c5bc843f106e10b441a8af10a7a19140f58c0f060a14d432f85891aba35bc68e8bc305de020467088fb0389015e009801d12da040c4b4402d991a) (ReplayFast.packedGroup 6 0x263c16a800108fa014c0a986ac804712f42ce401d858e0d3408c401b92da000c1a0801b09be25a200dc96d00060d0400280070a961a2c4b5896f002e108c0f4805315da008c39d8c23184224ac0dd845112d20b840ce899f05aa270a00bcacb0ea9004e060896a801b1f2424f400b92da04cc0b0400992d61cec0a6400792da25c4003896900062d5438387050e021bfc11d8341164e28dc33e8acf029605244b78019001a004c0fd83950016163401f8833184604340d0891b04a60022009c10712d5003628b82fe801725c4570827704f2263c593400792da000c4b48227000e25ac1a081fb007e2c9c4b58971072a07ec1a082c1029605242c68063053a0402003c96d000e00344b4800b0006089c4b8816f0e760d043f980050cfa25e419a8acf12de0da40cf810f10221fa40758bad003207541e8868909660f2435780550d4d002e4b8816f0006301468e80051716258c583808b0df2139c47286b104e61e740e18bc3029605245bc81bd0abe19a45b288371882303c66f8cf505de18346ae834712c6175c113897102de20641a0833506b20d944bd82cd0a2a300465180d7001500360018969001a308c310896e801b1e74602800517162c1c13986b110c2303c4b1808b17b225c441680b31946314c29685590c1a000c1a08969044e099c68e867d05c22d5419a814b029233d410b800d03f600fc2c6800917b60432006ccf5000a2e2c5bc8c4112de35b43ce8c0504e61ac44308c0f17b225c441680b319be177c0778bf317860592003c9710fe630140018d1d000a2e2c003873b0c1229a43f58963160e0f6c16a86f903961ac41398b791786052c0a48c73067a19a441b8c4116ca303c1778cdf19ea18343ce834712d2328c28a85df1aba30044eb800a800f1cec003400b8cfa02ba003c00306821fcc3048a690fd60b5400381fb12d2089c01f8009844e25c41ca81fb06820b8451b814b0292163408683831222066c12a806101da119a003c7f314d218244b487eb1946000c66f800517b225c44168b070166301468e81dd0f3a20344078cf5171609cc3588861181e177c4eb8c530a5a15643068267040e0d041138acf0cfa28dc4b78d6d06d214bc07484bf04fa3572001c96d0012006c2e7801312d61d1c47d87f3000e002c4b4821b12c6175c006823b002e2974231896f125a0d7c02b833500060d0c31c87d6802f25ac47d874714021fcc273854b0c7219b43eb86610d66251c288842f006d003610d85d70e8e1fcc53d8373001a0b544b7851506be0ebc02b400b801225a4002801b0026001c56b896310aa32345c5882d17b2002c56b8b0704e61ac443088b10d16173c14f8af1005e2fdc32f841b12de16246b7883712d6337c68e8ca3168a33d43ce8c59002e085c6ae8c3f11c6275c4748b2516e625e41308b79047e21dc2498c33147e0c6200dc96d12d225c400d816f0012004c4b587f3000e318c31c821b0bae0634003801312d600240128c6303ba19b431c854b0e761bcc37a8aa70fe609b4013800518c620dc5c58b79087e10b43228007002625ac004896904362c1c62081eb12c62154651847b15e2058c4d5801c804f15c40c5805502be0652012c96d12e2006c004801312d61fcc0038005171600d439d8ab306e6182457882d512c62c1c05388550396139c6398b79106e07e40b189ab12d2328c28a801d12de31841d489da803b32340028b8b062e029c5bc81f91162197c0098cdf0036002467a896b0f3a0d1c41b86390fe63474095896b0f3a25c40b78cdf029d006e4b6801312d61cec004868b0b82004c003801b18c61bcc31c854b0cda252c56985110d6625ac33687f3104a1b1455b401b800a2e2c4168bd90016002434585c1002625ac3f98cdf000e3234559860915e20744053837510c206944588bf70cbe006c4b78d6f0b1233d43ce8c59002e0d1c6518b45187e275c68e827d1ab9006e0048007002625ac3f987e30caa0dcc002868b0b8214bc62c876b101a203c3bd87750d8a008c0f488bb03ba097200accdf0ec628fc66f896b13ae22a456f84948013004c4b58007019a0024009896b0e76006c47d8a01002a1fcc66f808d12c6046c09a87d68013004c4b5873b003623ec5008015000e328c4b4879d180a337c6468d1d000a2e2c5ec8c23105a2b340058963160e250c4b68d5d0a6a215404586b104e603145bc80b310c22fdc41b841517861d8c32f8077138a30344718b2500121dbc088400995e2075c4418b0d15362abc00e8415106e25ac6ae896d18462c1c39d8acd105a2f6447d8ca319be34745c5858910ca0984004823f026e124c5dd8130803b35b4015853f026e22f4004401b802625ac39d80070036007427381ad07b5007600d8015000e004c4b5873b0f3a30143f98cdf191a34740028b8b16f220dc0ee843f0e6a19141828535003a006c6468c05000a2e2c5bc843f0e6a0c1429a8645002625ac00a8837000e328c4b4873b0f3a1fcc66f8d1d06be2f0c3348c0f0156197c28b85a7023633d44b18b05068e1824620823b05de323c64d806b0dee15aa00ecd6d1aba02ac0bd81b50a4a145c2d3811b00fa0b2c4b18b05102218242a08c4119ea20e43798af103d6120c4d18c0f004e062445d88bd0279006e4b4801b12f225b200dc01319be25ac3ce8c8d180a00145c5882d17b2002c29a80151846))) (q (q (ReplayFast.packedGroup 6 0x26e40518963160e215437d8225001a25ac66f8c8d05da1e740328763181a33f462b802a801b301442a800c803b24942e3844d024d000e0008969046a25bc1af827f00060074001800912dd00764b889c90fea1cdc37186410df6298c2a7802f12d61cec3f98019002623344f4876d019500264b48001046a0d7c13f80730656153c0a58c8f0032001c3eb87f312d5000e0008969046a25bc1af827f12c625b4039832b0a9e052c6478019006e25a44b7835f000208d44b6832b0a9e01cc647801912c61a543a9803512d6000c081810b0011000e49289690ea6171c4b1844d0d2a25bc4b5801d1022000c019403792e20354320896b0c2e1cec009876d01c100d630b845880670b5c3a5402f92e205bc0d3402d95360e4a00bcc17002d00ae6b7896f12da35742c48262805316ac1b18018804f2f0c489402597162de4620843f106e10b45e1891280472e2c5bc8c41180a10fc41b842d17860bba00fc43f085a19145e18668803b0074000823506be09fc0038875089100764b88ad712c5006e4b88257046a05bc04b89c107420e44193814512f5005e47b8d5d051900464eb8c570a6600e41aa86db02ca1d7c26640078b2a0912001c00112c620444b6823512de0d7c13f81af12d6025c161823108520cd413a816d00de01a453581c315121144164830d14960a9436f87148003000c00080071276106a001c96f000625a4310896c801b2f0c0f140078006001c00d89690002001400e8921001a308c2e3896301ca25b4008808b0a5e248411381fb05860d043108a37151a00fc5938acf06b20d940a4858d003e005c105825504a6092418e856101a207a200fcb27029216341a0839503f6022c160842716c601bc0368045020100364b6801b02de000400e89210ea6000c4b48227000e07ec1618a37164e0d641b2814b029216341d0800d0036001c0018969044e2c9c0a581490b1a000400e8921003e023414a401f829605242c6807f000100364b1808b1782072c0068a410452082c12a801e803b000c4b4896f0c4225b200dc00312d2008c4b68621000e089c1a081fb007e001400085c7105a006c1338b8b16f210fc41b842d0c8a30141878d1d194622d4013800312d2099c000830f000a008c4b68621194622d400d820f004a022c42a87531ada35741138b8b16f210fc41b842d0c8a301468e81cb178619a46078029160e012c62082ef18a600745f981e315e21dbc3fe80370056000c4b4896d044e0d041b4833480570ee401083e50fd2014c16a807b02fe02c4541402797b201744aa8c0f160e009c62080c5137210540158bf310f62f0c5fe402b99ea1d4c6b68d5d12da14bc2e3820f003a26646bf8d81186e04bc600823d0546224458188e3164a2dcc55782410a32226c1378a3b161a33f45f78ce1019a072449b885916b6215c033814118920082014c753024a02242a787ee804f20b406289b91946314a012c0010ea6248c2e389630d2a2044226812701e628bc144402392d225bc001862112d9007667a8999054608f402c401b8272000c1a582e112d1001e4b4896d000225ac001862112de02340034017816a07d40f740098b8e26a43c44007800a20dc4b5879d000625a45c58b0704e61ac4000874711f6337c602830f12da3574310897912de35b45bc8c4103d6303c00385d717860bbc3068009002e33d41a38d1d1716310441b86b105de09cc0f58c0f12d61e7466f8051164a275c65185de802f25ac00d83528013000c000830f180a001441b8b070d622e2c139896b12c625a44b6897916f231040f58c0f000e2f0c177860d0396175c3108d6d12de0d046ae879d044e099c04588550e8e23ec66f8d1d003a28dc567836519ea0d1c47180090046258a004c8e9002e2bc40c987130011005e5c58c41106e1ac4177827303d6303c4b5879d19be34740f1801704a233f461f8a59161a2c940904017971620dc0f18c410d620bbc66f8bef19462fca003cd5d1a3a25ac3ce800300020c3c6028005106e2c1c3588b8b04e6258c4b4896d12f22de462081eb181e18843f28cdf105a2f6406289b91946314c46089c511c60d041138acf002e35b4133885519ea275c5928b7311ee25bc49085c701ca328c4168bd91882083c6b6883712d623ec66f8bc317fa21ec5f98bef19fa00ac440804d0fe62bc4196800707722d02005c9a30031001e36480208003000c0008007001625c44b681fb072a0d044a88027164e1424012827910d1009e0a5814903460322012c971045e08ac4c784270a120bdc108400b92d2000c0008227004a002a008c04f0021009600189690002001c4b78c21088a24ac297822712e225b40fd839512f20d04546849b176a0922011cc0110fe039a00dc4350f361d3a000c96d0006000433e89688003001c336854b003625c44b5816f12da1cec40c80030682007401a8969044e25e41708a37032e0d641b280010d1e192c34286490d22258c520843b02361fcc285883903ba203401983d7061500064b5801b000e25b44b48003000a25c40b7801d10321cec4b78341002e089c51b82e112f219b42a584cf0002258c243805a80030d941ac819d000a152c01a8a410002057c0c38bad0b560c5458785a307fa114403c852b10d62002000c0050a96133c30b800102fa18640114001833a00142a58035161e114403c886b0d4e) (ReplayFast.packedGroup 5 0x1bec4b5873b125614bc0b7817310321a2c2a58a4103d2166c067807a801725a40048971001a25b40008235064e1bec1688003000a153c0a581490016190400c80110d1630840d1819d08a220cc4cf839d00a600a40094011800a25a40048971001a000c00082350df6025c4b5873b029605241128d5d0f3a337c67a8c8d17162de421f8735060a191441b896d00162c1c62081eb116220b4193864100322f640628bf70fca0d1c651892b0a5e2f0c03a8c33002a14cc2a780a104d200446b68c0500ee21ec67e8c57002e2dcc26688f71102091c5e585190e46294c3a0812f04c1006611a809701420aec4b882d1039605bc12b88191832063c549401192e219044b5823506be00bc6478019093223344f480ca801b000400480050006258c611896d1096050c4b5400b800a000c61180010012212c0a1896a801325a4004897912d900264b48001001a025c3a980030a5e08d4107800900561fbc00586fb12d623ec3f9801f0a96153437c80210e721774203844b0aa210bc0ea86cf0c66193c574809503fa19042138be70f9e1a92005c969000208d401587530b8e000c00889f3019a20bc5d7892b0f9a1f7c5b08551001500464b4800d12da000411a802b06560d941ac800500061fbc5bc843f0e6a2e2c32286bd001235b410780970ea6171c4958cf50a5e25ac67082450586107413a82711aba30142af8ca3181e1f940198b071882008c2ef82191896323451f803517b203945a8803717de153467e80210bba1b3c5e181b70106004201bc003125600142e3800112d20034015823512d6107412282710ea625b43f78033006a039413a8c4b19ea2de421f87350abe00245c586450d7a301460787e519c2328c58380230bbe08646ae8d6d10aa031c67e80370032298c5b1403799ea01f44208038806b025c0e58557012a1a02019c089184500ae006800912d2000411a854f02960524003801f92d623ec0028003041e14bc0008969046a1fcc3eb8019116e22ac28780e902e207a401086970a0a18d2006c0050006258c611800112d21d4c11a800d000a000c61187530a9e0492006c7ef0111000e00280030a4618ac2d8800112d208d44b7835f04fe20b45c58cf5003e33d400280030b6200044b4823512de0d7c13f8d6f012e2e2c2e38925003a258c58388550d6209cc4b680730cfa0cac2c48b79191a153c0a58c8f0092145c6208a850c72001c18981eb15e23014011896b19be303c03287630f3a23ec00682ed19fa00ac08d819910060df43a2402b8072357200fc97113921fd439b86e30c82298c2a78b79005e12ec21f8bd918b219ec39a8c05003e2bc4607853d1416)) (q (ReplayFast.packedGroup 4 0x19fc5e189d7086616e42998af110f613f417688831102315c2668016800f002c4b18009000625b4206892b000225a411a80970b8e00340a581490022001c320896b083a23ec08d819903be200c0cd845103e22f7a008c5c712d20004005896305a200240028049000608d404b854f02960524003896b11f627cc50d885715da1e9c0ea868b00a619940bf894c801b0014001820f0b8e25a4000800b12c60b4400485a7125614bc11a80970fde1b0400685c700160024001892b0a5e000404b801112c6000c0008969046a091420e8271006900464b588fb091e038a006c1df129a112c02980210a9a1682005c009000625b42d3862b0a5e00044b480970d2a308c018801d089a12344b881790b8a070c00d827b09a203cc4d1400992d200244bc896c801325a4000800d001225c411a86fb12d61cec001892b000a002c3f787f30022004c2e0868b0a9603940f48bd4802700044b48235001225c400686fb12d61e7466f8cf512da002c5938c8d000a2de421f87351716191435e8305116220b4001801118462c1c0128bf70cbe0d1c6208bd9098635b441b892b180a008c0b48bc30ec62d445fe89d710f60bb467e8c570a8a005c266888119462f2a008c00912e200344b6800112d2002c170833f046a0cac1b2800500061fbc19382d1012e) (ReplayFast.packedGroup 3 0x2594000800f017d000605f8969000204e44bb896c8003001400485b119ea00044b48235105a025c5c58b790b4e145c21f896d1aba1cd432283050016258c5838855188207ac00389710df625ac66f879d001a00044b482350016258c00389710df625ac3ce8cdf000a0024001896d064e2e2c5bc843f0e6a19142d88b07188207ac42a83051aba06d40bd807d19ea20b404b854f029605243208225003232345ec8c591786293445880c5016630142dc867b17ee18343b1887b15e20d1c4eb82ed09fa14cc67e888118ae1334016400d89862c9c0138baf1ada32345fb8639023622c432f8c050046021c5ec83470ec6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x410088060000080a0000000000004000804004000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x410088060000080a0000000000004000804004000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x410088060000080a0000000000004000804004000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 98, 107, 122, 173, 175, 183, 205, 206, 215, 219, 228, 234] 0x410088060000080a0000000000004000804004000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j13.mp hpred)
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

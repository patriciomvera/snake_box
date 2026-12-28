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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d041b144f585722582279c96b0eda0be43b844e784ea09c41ad44e592c20b0403780b489c309e413b835a89bf0da419a44c19bee381a202c40518a112e62028c4e896f101462644b5880a312a259c40518910ede1db8b6889630edc5b344af876e2d92240c3b716c511f61db8b6087870f0c5ad446787862d62232c3c316ad118e1e18b5488c30f0c5a943c7878e2cf222fc3c7167511761e38b3888b70f1c59b4459878e2cd222bc00b165911561e98ad488a70f4c569443987a62b42211c3d3159d10861e28ab287970f2c551441f87962a821e6c3cd15290f5e1e68a9287832a141eb83c114ed10761eb8a72841f257410741ff92b207fa087c959021d01f64ae807c80f7257403d441b91f610dc3054417844e0cd2021c961008602d220ac5250b45104e2d385170ad9104626f84e112f9103e3638881109d103636388810de1102e1bb842f0e921092204c0d112c5101e63186db18c910166228001188d0f8e59f851f16810f86314862b0c5a18bc1b983df8e5a1cc44be43dd83aa14bc30e43db80de01a21eac56d13ba15aa1e7caab155a0f2621c8964878f2cc41bc8b3287872d3c2988b50877f2cfc4d78b4087772dac2a78b6c876f2d741cc8b5e814311f40508966818f2c7458d8aef13522bc2061cb0501862c1a005c00b162e2c1458383b500160f441e98b17018e2b1456a8ae700160f4c1e28b17018e2c6457e8aff15de2bc45718ad307b62b0a1dacad9134e2b6a063cb07160a2aec4ce8abc80170f7406383d315ae0f4456483cf15720f2c55483bb076e0efc1e183c7076a002c7028e031471002e0058a46876b0ed452a43c7878e297a1e1c3c314d90efe1df8a7c876f0edc54643bb87922a6a063c3d307a20f141e583cd15d62bb456c8adb15aa2b145638abb157a2ad45518a95018e0f041dd8a7514ee29c4532816714c5031e5428a7f1502031c1ea43dd87a60f441e28b0116062bbc57883d915ce2b5456383db95662aac4cc8aac87b32bc45778ad913462b6a1ebc3d714c20dd453143d7877629921eac4b112c50f4e565839715990f461e283cf156d0f161e883d3078a0f041dd8a8715122a0453a8a7714e229940b28a6287a70f3454b43d187962a921e7c3cf079a0f2454c43cf87962a9a1e6ca8f00062a421e5ca9d06ee2a7a1e4c3b7078a2a2a1dbc3bf076e29ea1dfc3c3077e29aa1e1c3c7078629721e3c3c70792380c7008a368793002c52243c7876a294a1e2c3b7078229e21dbc3bf076e29a21dfc3c3077e296a1e1c3c3078a38046ff8a34878b002c52143c3876a29421e0c3b70776299a1dbc3bf076e29621dfc3bf078237fc6fe8a328783002c52043bf876a293a1ddc3b714ae0eec1df8dfb1bf228ba1dfc00b14790eee1da8a4a876f0edc1dd8dfd1bf628c21ddc00b147d0ede52683b592ba2922005c9591475002600489db00150ece00489d900150ec600489d700150e8e00489d500150e7600489d30015001e00489c500150016002898d000d0e66002898b000d0e5e0028989000d000e0028987000d0006000898500050de6000898300050dde000898100050dd6000897f00050dce4af895b12f10dc64ae895912ed0d8e4ad895f12e90d6e4ac895d12e50d3e4a2800a868b24bc00543299186002a193c8c100150c96410800a8647207c00543219036002a18fc6ef000d0c76376800686371bac00343098dd2001a17cc6e7000d0bde372800685eb1b8c00342f38dc2001a178c6df000d0bbe36e800685db1adc00142e78d6a000a16ec6b300050b66357800285771ab400142b38d52002a158c6a300150aae2a280068553150c003429f8a82001a149c53f000d0a4629e8006851f14ec003428d8a72001a144c537000d0a1629a8006850714cc003427f8a12000a131c505000509462818002849f1404001424989fe000a110c4fd0005087e2328006843b118c003421b88c2001a10cc45f000d085e22e8006842b116c003421388b2001a102c457000d07f622a800683eb114c00341f18842000a0f6c41f000507ae20e800283d3106c00141e7882e001a0f2c415000d078e209800683c3104400341df881e001a0edc40d000d07062058006833710240034195880e001a0c9c405000d06461f1800283070f7c001417f87ba000a0b4c3db0005059e1ec800282cb0f5c0014155800e0f540024153800e0f4c0024137800e0f44002412f800e0f3c002412d800e0f34002412b800e0f2c002412980060f24000412780060f1c000411980060f14000410d80060f0c000410b80060f04000410380060efc00041018776002207cc3b7001103de1da800881e70ecc00440f187620022075c373001103a61b8800881cf0b6400440e3843e0012058c21d000902be10c80048157085c0024085842a0012041c213000902060f6800080eb07ac000406d83c60022035c1e10011019e0ef800880cb04ac002406382520012030c1270009017e081800080b7019c000405980c6000202bc0610001015602f800080930164002404580ae0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb64013c6f30fc500963d687a706e500660198035006225840228037000600a40158025004e0dd400c807d01aa1abc358870f009225920f6c25b12d1032e40a80ca83d32e8c5dc41d98f2227b43c540d581aa258a03ec019006600d40188961008a00dc00180290056009401383750d5e1ac433c807d0a2e259203ec07d0e0a1c3a03ec07d12c21ac43fe896301ae1a64357867903b207a44b482d50e021bcc4b7871d0dae24ac35241e992d21c040f441d98d321abc4b084a1093e07644b4847506c61c04110824912de093c49581ec83e3259c2a5866483d31c4c4b7852f1256186c0fa81e9092a0dca0f6c6ad0c45076616c896905aa1bcc38e86bb05761a941b989ef0c7101f635789610d6219e43fe896900fa206438081f080fb25844b1807d01ae076416a82d112ce152c23d86330cca07b412486e506c51c061af832a83e31abc4b087fd0e1e1c04358867912de07c439e870105b215640fa83730d761bcc38e473d86c614444b246858eea25aa24ac24f06c507c622481f10ab1093e4b7852b049e1a1424a4733917e0caa389c1ed04920d8a372c2d90de61fa2173c36106550b6616c82e70e391af63c889ef0f1d1a9635d82d906e611143c3469d8d2a111c2ee86de8d0b22fc19546818356259a2bac5130a15032e34e80ca89330d7c195443b9b5e0e8c6d8407f937e06aa03ec9630396035a00fc0d712c500660158029003222e41964019803e006422880270062258401a8033006e000c014837500fa00640188961006a00cc01b800306ea19cc024896480fb01fc4cd807c82fb0dcc362877481a320442ac407f92ce06b4340804912c901ee4b1899b01a101263fe84310d090066013803112c200643fe8045006e00a4012843b00fe05f400fc4510032012400f801b00560094008800d00f5113e66d8cf082fb259c4b0899b02fa258c35281aa86df35141ce8d4684bf3744227407f804e00940158029006200dc0228019087625843fe8049003e006c008800d0d7a258c228899b00f701fc03d421192c6073c06840c993a20e1a03ec019009200ac012801f00360044006807d00ff097c03f836f0421006606488190031125624c85850cd1124e3728dda889f1b946ec4299853225aa176c87f10fa25f200cc0290056006445c832c841f152429585b0819724dc4a440198e260324065844f006600c44b080370d2a124c00c86790a2e259200cc003006e00d401889610192113c0658713092a124c00c849906e6085423784a2803300a44b4802b00320d7c1954019806e00cc01889610192113c0658713092619e42ba8003006a1254380801912c210c44b2401986e616144b789690e260324065844f009200ac012801f00360dd4008800d00fa156403f81f105da00643348211117e083a334c87512dd0bb61768668892f125c26545758da6124c2ba458586120c7438d45758aea16142b4468588561a1224cc2ef05e21c6a24ac49509321ccc24bc9e3099905e60bc89650c561892249c493092e132a147c569051e159a380c2190e010a4614f82910ac91cce24a849909951c0638083728e5f25a41af825c8e1f1c3c4b0446988d210920ffc9c90d9e07fa389c0c90062258401b870f8ffa1ac42f640c9806600d40188037005200ac001837501921c164b086af0ffa1ac44b2842b08621a12380c63706361c6a37fc5cb0a1503264b180c908a200cc01a8031006e00a4015802700060dd44b482d512c21ff43198967035a1a042508475093e1abc33c89650a221a141b1821d0de61d4438e82bb0f1d1b7649586dc8df724842ac85bf04320dca377c47b12761f9a14cc29913920a6a31bc2190c6d1bb62d485a28dd716a42d6897c8dd335fc1898d808dcf1ea44be46e59baa0ec46eb46e38a5e21ba21dc43b12c11b4e36989628dc30d7c4b745e18bc2177c1b146df92461b76297861a8d671d6c359420f841e097236dc7530b6624942df862105120dca369c4c513e2131a2f6c5ed12c11af64b0867308da128235bc47509411ad629483628d4f259c0b781a888771ff4353867308751ace3ac83628d6319ec4b246af91720cb2356c21b05220dca354c59b140e1672353c96712c206b420486a58d0217b625089f1093d097e12f85ed041f083c351c6db12dd1a8610e83728d0b19e4288851706c60dcc37986bb0e3919e62b38a070ac919a612783628c7308743c7463785f20dca31ac78f144a1e22319c9610ce610ea2fec6cb11ee212a2fcc1ad12cd13ce279896a835306a44b345f78eba0d8a2f6c96904be272c12d425f84be25a21c2c38512e1179635f871c887725843fe847b094108a6114822306b501ce039843b12d508ae117822a8bab0fd42d5856e8b7f1e1c179878c8b67249430d45b186f21744288850a8b17049417f45898b6a16ec28245878a56166a2b1c6d70f0d15663c78a1b0f191516490873f0f0d150e49988f5116e250a2a0c6770cfa25f229fc97111d2289c472453d905e20c41b1453b92ce05d40a481a88a730bb41b18828894b12944b0453787520e0229ac80d101e25f2282c7970a0914ce3fa87ef12f9142613d827d06b5141e4b789150daa223443844f389e61dc4282c79b06e512a62548960845708ac1ad45038a5620c428545018b4a280c2cf43ab87520eac31044ff81b2036c1b844fd921a23ec1c344f78e7a) (ReplayFast.packedGroup 6 0xed45a38464883b0eec5b943d787ae1204231845b16890f5e1dd8b70879f108c39a83cf083e0f5c20e876a90ef36941b48da6903320b428a85d10a150b5640c896305aa25a201ac44d12c6114422280348e1f259c09c83d88e0b169c38245758b561c3a235c377010e01e4034438992e20e541c441f586ea11aa06bc3790ae9032e43e887f03ea035a004c009019521d61bb846882f305bc0bc43dd83960f72206c0050819140e1bc85028a6f14dc4b8487386120c741e6858490e312342e6840a8c131f8c4fb87ea835f259c34089b7035d181e4b2860913d2181a03dc07b01a9083e418820e870f0e1c4b84381870225c2437c38912e10bfe17f896e8c0b18144b246038c062592355c0070d550a5614a896a8d73000435c43a38746231242dc87112dd216643c896e90af21cc4b746f1800a1bc2423c86f12dd1dce43b896e87730ecc1dc40b981722582250c4a112c1127e24f89608947128c4b046618cc2259a32ec65d12cd1dc63b9896a8edf1dbc4b541ef800207ba20cc77112d50e760018418820b0de40824297852e25aa14ec29d12d50b6e1ce82da85370a6c4b545478732151a059c0b312c102f605e8960816b02d44b040b7816e258205dc0bb12c1210e1ba802e860f0c1c4b74305860a25ba181c30312dd0176001805c8a170de4285425984b225a241cc3b312850986130896884af095c4b4482f91ca25c2411c8e912e120860048948903f23844b846638cc6259a300c60112c9207647589709037239c4b8481591c625c2067c0cf12c5033606689628fa70e0c4b84665835e259a0d8c1b112cd06b60d689668997132c4b1442586ee1092267c4cf12c513162628962899b13344b144c7898e258a32fc66512cd132626489628cb7197c4b3445d8cb6259a1dec00907790f3650e8720876b11741da8b25164e2c7458d80c70fa60ed459280c716362c7459384db12c62c1c5858af5079a2b640508ada8fa725840708963160a2c2c57a83cd08732b642458ada876b1f4c21c8b07160a0ed421c8b0510361f4c40a83cd15ee2b742118735079e107c1eb876b083a29bc4c98a70903710e458287d312c22bc457a881507990ed65778af5076a0f3240acad9011e2b6a012cd09004a342a409c9670cba282c3304809846608e41ad4545841608242a2896e8fcf1f8450e87e690032e742d78b9e8feb00241de40d381a6258a20ac5a708291fbe28085bb0b560dca3b5c76b150510e621c8b0e8eb31d646e547d58eb237223e9c43916210f3e1e78aae8e6b1cd455f476d92d61b2c403876c8f93259431686048f8f32dc1338cb88c632fb43188bee8f3b34243ce8d0a8f7b01e440889628f731ff401387e30dea0d8a3dac23b046a1f8a3d9cc2b03aa30a23d8cbfb17da270c5f747af84120c1a3bac68f0cb51d16336865c86d30da44b444f5824a0c12021c4f512c2025c021474386c21a6e19989cd06551a4e3cc879512f912b639f8743092314dc4b8445792c202f44c880b888a711342d9442186ce04cc19b43e587de1c720eac69312ce075434d896287b3259c0dc8680835706ac1e9c17702ea0d6a1e8c44d09890f1e297859a878b076c0f2871a87870a8c3ce896a84bb09744b44301860225ba1dfc37507c90ede4b2860913fe1812061c7490e8a0d8a060ccb704de32e2054c7e514421f82005c3bf0eea0edc1e183cb169a0f1c229842100160f141e883d3165a2c6c5978ad907b2030456d8ad9163a2c6c5558aad015212444b040c195662b1c0618adb15b22c7458d8abb157a0304256896281872b545618ad315d22bf40618b12884310845718457018e2be2229c457018e114c57e8b1500162cba3bac3bb16ed0efe5c48b870eea0efc5bc477587962d2423384b108bf0eec5ba43cb88be1dd421c8b150796114c57f4775965610e45878b05160e2ca458e89ab163510e61e58afb15f20f641e6c3c115bd0f2e1e0842115c90f0621c87750f5e0f2c1e6876b07811ebe1e78ab08eeb1cd4560476b8ed6258c540840314fd1dae53f803715011da661b800718711d9e638800518e51d9663f823b19011d8e69d88131a711d866cd88b51b391d666e384f11b891d3e6f383b31bd111566f780091be1114e2108ae908aa1cd41e88ac48843114c3a783cf08411d3e39a8ac2879f2aac4b28aad079e01cc4b0440792d231946318407041a25ba3a6c96511f21474300473d8a5e1a2c31147359576114455e47138dea1ff41f6871c8e1f0fc42b747058a4a1682372c2f505de212235dc71f0e4a0fd417783728d6313c446383888d5f259428e896511f219fc30346a58862182a34cc60712c918e628e860688d711ac1f583e48b0f161c1b145ff83ce0dca2fbc76b12d516f62ff89648b77166c142859e882f0d7c20b44f1921625920fec963099207f4277c4d506e513ae19d834712f5129e253896089d30c3c1888370892b0244049835a85b30cf41a4897a84b725a412e8261132a20644b1424f8e561cd41b9424992d61b2c3f9874711ee088211dc23b12d107f64b184c903fa1312110c76d12d507d627784f112f9035e441887f10fa22041b984e909d625f203ecd7f110a3602029c7e913f21faa024c333139e0cb2022c967039e04c40d6403780a625a201ac0d706e6001427f40338b7a16ec4be40318ebe17da015c6f306c5009e3ae80268053))) (q (ReplayFast.packedGroup 6 0x77c2b64a5b93f615a252ccd6514af35dc6c343c387860dc252ac9310ec6124c461845f04be12c2022c04512cd294e185897a94a307040f284c6808b06e40224a4f82de28bc4f78178949b18b41b94a4b8396258a524c5490a9a0d8a523cbcd17c106b62b2856b037e153c0d64a458e3e285c3904a43885e1092520c36113a128fe18f878e8d43258c226878d0b7e1a842654a3d886a1dda51dc62d088a188251cc00107a528de4b083f30e3e26a40f289e5094d28d621584249467212c14988529367259c0d489b30cc928c61fa871f03ce15a21f4c3e9077d28be291862b0c452846155828d0c45282e26789ed0991281636589f78e3a0784392417d92d613cc282843502f927d61f984d5094d27ce28283730d8a1dc24f8c13913bb0d0c02449db92c6134c22184ca88430d0c21049d992d61b2c484822093af0fdc458871c93ab112421249d392c220141fb8961086e19ec25049d182860caa4e4c143138f0d9c19549c592ce06dc0e1866482f3148c0bc49b992d60dcc28284350ee126de297844d1256186a4d7c673131526b61b9831d05ee21224d5c96b086a25124d4c1e503c2128a10bc601042e1a624d3c95512e5268e28e88b510a11db64b589090ed9267633681f0933719b44c0866693330d8c4c283be9327146c45288489323149c311498d8cda262e2a5866681fb03fc07e897a931311745048660930f0fb41df49858aae15541b14983826a0d6a4c0c5530aa20d8a4bfc21d043e1aaa4bcc3ef077d25de090810492eb25ac2178909128b25ac365894492e7214c42886c70a360dca184c8510612212a4b6c51b0c05257e413882906c5257636086b892b7050c336854f0cbd255e3128a050c412556440888306e50f261e4896092a70cb44dc833492a307cc0f7494f82e605c41ad494d83ee07ba4a5c11f020925261ca838a900f07240dc813103650b1601d8145108508fe162880712d508f611e823f06b5251e415882d06c525164b587f30441250e4b3854b0cda198a4a0c9670aae123c22e45438682105a1d9c7fb076619f42a1493f92c202f44cb80b6927b01c405c48cb9abe35c225acd531a6212d2462cd0d1a3d23066728cfe917f339467c48b9997a334a44ac407194d224e6488ca68ed3324465647658ed21d92448cbf3181122365f98c0e91171d145ee488997922f72443cbc917c511f623e8bb887770eec5ca487996fa2e523d9c3bb171d1d9e5be8b8e896712cc45f8d0e8967118c45c8cfa88c7118c44a8ce688c7107c4498cd4883f107c3d98cbe883f101c3b38ca8880f101c20f84630966316a203c4071925107e401841f11223082401c761111a302a3b0c74f11162fd23a7c74511122f7a3a2c745110e2f2a3a2c47d10f22eea23ec46108fa2e92230c3bb08c22e421edc377002613841ed43bb88b20eec5bf46ff8286259c0a38744805f003c0068375009e08a4017406986ee0244037816d00d111a62aa882906f214ac28a86fe85af1d6c21583770ba6112423441dd8cfa0ecc40188b7120e250a088c1dd0221080e16b820287830f0446543d787822c2c1eb8761164511661e084590e9e2c323acc8c10eb110ee21d88c492632304462492f9afa363248fcd7b1b19245e6be8d8a922b35ec6c549139ab235aa487cd591ad1243669484b89217341c68d49039a0a346a47ecd071a3123d66828d1891e7336c67948f199ba33c2477ccb3199123ae65a8cca91d312bc64e4405982a1012473cc17080923965f58bfe91c72fa45ff48e197d6300246fcbc117a9002e0058bb091bb002c5d748cb961611621e0c8cb07822b82465cadd15ed11566ef84548963377422a44679bbe378a22fcddd1bc50ed61da8b98883b0ed45cb400b876a002c5cd43cb883a2e021dac8cb08be12c423383b507962d2a465c41d1709231e20e8b8288ab378422a44939ba6124a3accdc30eb123166e087588fab36fc3ea48c39b7a1f5221dcd99087523066cb843a8ed736543b547639b261daa39acd910e6912e669b84b8896f34d425b436f9a660dbc3b18d3e86df0dbc6a548bf99ee22e6671889599a2224e65d87b3994a1d9e2038c8e895f3184257448198be1202232cc5d08c91d9662c8462880f12cc3b2876718ae101c63347678ece31d23b2c76519051016613840488b7309422d44239846108a3b4cc1f083d12ce44884b30ed230743d98c2c8ed31da461d4891980e22365f8888b97b622265e38887976e21e65d0847d971a11861dd8b7a88b32c841eb43bb8ec20eec23e846116862c7c22c43bb87762dba3b0cb090e9f2b7457943cf94e20f3a260ca6f079d115626084550e9e37b222ac4551be9130626087610e9e37aa3b0c4551be510ee21d8dad0ec2368a21dc43b1b6d1dae3b58dab0ec236823b5c43b1b691cd639a8da90ec2367a39ac43b1b6512e625c87631a8512e61b78d4e896f12dc3b18d40896f0dbc6a644b5896a1d8c69e44b586de3522257c4af096a101c63744b58ece31f2257c7651915120624084af080e31b2257c76718f512063b28c8888cb1194240840718d512063b38c7888cb1d94643446388c611942038c6888cb1d9c63b44638eca3212202c40508c61ecc61a44638ed2310a22dc4b908b61ecc619445b8ed23102211c4b708461ecc61844238ed230fa20fc4b5083e1ecc617441f8ed230f220ec41d095e) (q (ReplayFast.packedGroup 6 0x265e49288ec853b25ac14e8997052d2d2608681031692259a5a6c68d0c35280e4b788591406215a5a5c04b00f50f2628b837280e701cc1e449419282259a5a4c66d130219724fec84d13fa214a5a3c5d9124623b25a2c6d70d711b8636b86e112d12d0e415895c968301444b1495d8de6257236cc6d70db20c1a56bc363128e2b5a59fc03111d92cf61b1853d0dae2cee37986b8826b04d44b34b3983aa188a59bc6d50f152cd62a5856c8c6725841fb863292831a2c4a04a95904a2484476494388f6121c54a8960826b1a2c4a14117822e04d4082408f811e122c4b14b338e4a27dc18d83729663120c4ea44ef89a613ba4f5c963099227ac2664b2f81ba037c4bd4b2d822e0412595c51d116a159a587c68f13190e0e4b883950705083610689689543031c22c8ae31609279e4b589e70edd29564b3847b1276204a43bc8771af224bc5878a548f670f8c5c58aa115e21ecc40081e8950f21dc5434a5390ee29523acc8770eb12436529890c896b354452984b48e6b21dc39a436f94a60dba463c3e3118d1d965428764880f0f8c54283cf080e32b2232ca8508c91206542848091d32a14474441d87c610721e5c3e307950eee1e783e307750ed61f183b488c70f3c54283e308c633e244ac3cf07c62a1444a488b87c60f3c445474f87c60f3c3a7441f879e0f8c542841f19a52ca61e783e30f65200e1f183cf10051d861e783e30ec2302223ec3e3079e11f2230c3e3079e118222cc3e3079e1162063c3e3079e031a3a2c3e3079e1d145f148df8016237a498c877126110ee43b843a8ed721dc3b5476390ee1d8a489cd511225243e6a8890e896f294c25b44b994a634ac25c4b259aa2355250bcd511aad05060918104827b04f40a0835a8eeb1dd44b346418292052c1ad41fd92c604bc1ff81fc8aeb15d41f885ab164918fe320863f06e50ede4b285c10c5a0eda4c7c0bb131e02e220cc76f142e106255ac92311ee2ad2593c56f164b27f42b44b2386ce0514195407380e62592590c9710bb2249440f4b1f888a1e2a58cc9230a5e188a58bc96b056e0a6258acb1d09b62c6a589c82512aa2142260c94709820d8a588c967028607240d84b0f9b0e362403e8d6f1ae50fae1f58b0d8cf6159a585cd7f15ce3602584c9670396022c3324b03879e0f8c230880103d12c061a5813906592bfe37a83fb8fe61f8a1dfc3fb07ce0efa57ec34b02660cc257dcca312d233146638af98f8e32ac6468c9495ef330466187c7191a224a57ac61d141a186a2e4c5c912c92376442831912dd1b0e3368964898323dc361884a80170f8c46e84c11716058c57a800a89831074005416382c62de21f1c3e312c90f3e1e783f90981294e6978d2d14a6202e405896095eb0f2c1da49f393e625aa223c483088e1092545c9670116073c5454af382720cde1af833695db1214200897895d70d7c17f4ae9837e2a8c300404785e20c6c3c74019808e00644214ae7914a228c1b94ae5857e0b0c4bd404592ce022c0224ae3963a038458d4abd957a1dca570c6c70e4a0c744244adf856e0ab256ec51b15af1b04425416783d6059c1b14ad5890612141b14039809e00e2569c2f905de1e42568c925125a21ba01cc0391085131e0cd81e3098d1ffe3ff82b70fd12b3e0b3816509892b362658195098928fe17a8a3e93eb0dcc4b986c7063a1c9226ac96109aa0fcc4fa84d993ca128a26bc4d709b225f24fac9f512c1279e4f3868492db2b244f2896c9597258c2698441099521d622388748bdb258433d83f70bd925b64b2862b12d92b264b2862b0a361a62563c8b10a3a19e2562c1f715812b0e38f82f70e392b0610481ee957f07940f0849e957b0bd44234abb871a0e2a55cc967037204e42fc4ab782720d0c19645a58b4e148c2d24ab5904a20ba53dca7b0e492ace226862684d309a41b84ab187520e2a557c5a70a2e104c4f0856e955b0ce44bd4a6392ce07245314aab8b4e0dca554c925089a1e1a553cd731b0527ee4b2862d086a0f021ebc9650cee18a430343c192ca180c4fd8604818f0f0406383d6954b0fe41fb80b4954714744b24aa189820fe41e74a9f992a32aa2dccb9d0b722e7a20dc67b08352a766bf88a51b01058e5ce8163173d272e28281d90ab21b542218372860325bc18089cb060903ee4b281bf01f6145c14f856c92b31e6c221878c8d9b35846b9420192d61b344ac820094fb0f1c2978a7c95372f145e64a998a46168c14f8624952f148c311829f0b452a5606d89629527073c2fc4a918c420a2430d4a8f8d0a08641104a8d82d605b41ad4a8b92ce06e409885f89513259431580fa950f25bc6b786e9122a35dc6c38a54950b314c3678c54875f24841d7896e94a734b411f8d2e843f11143c6821f0c410c361868a5284271e44109878695071b2c42a4a81837a06dc4bd450d8a1a142a53fc925089a114c144862094fb066c2d14a718c5229c253dc9e10e4529e628d88831091264631589908c7306fc31c896494ef01cc21b80b481f725940df85170d3103d658e8b1b01ea03ec1b84a758a160d8a149c2930d3129ce4b181cf019929c6317897c94df340468a4a6d83ce07042d24a6b9a2a3492534c44b06c5299e11a89c894cb259c0e78a63828606a2530c35f0669082e10581ee94bf076c0c984c6835b296c0d6896694bb072c35341df8ace) (ReplayFast.packedGroup 6 0x92613b82488bbf17842ef829c986b2b541b186f50fd130ce2b789e193c215b226fc967011616ac1fa85d50ad619fc459866514c2137c0ea8a7d12dd30c628b89648a07140c2b5896f11662982617c27712c230bc124451f8a3e2592617c96b086e25925a3c503168e142a33ac8250bf919ae335867512f92d5e5ab896a985b16a42d6853498571b2437286f0985324ec2e78b0e984f16ac1f38b26984b022c4b14c2388921312610cab511c92d5e5ab84f2878f10041e34bdd92d61e5c5ee4b5d869604e40244aeb95d625ba5a3c96f0a622baa08cc10b023215242898529181d05761bd80170022142413b896b00ea0204000815d0eae2d1c1bf883116ba122c14e8ad518452d1e5a388fb12c92d1e6108b4712cd05764b78b5502ba0b9a611ca6512c52d1e49d8b46984327244b44b5d92d2272461089c900a20d9c4b3893b16b930864b3896316d324ec5b44b5d96ba095a60fc07701a526562e9840a84c325a4130899504b930762e885d306c5306e65b824f1971306628b862b0b4e151a60bc08b12c1292e52589b28b1725bc1b6858a982b26244b040ad92c60b440278843015a10225d5c62f0c3d285e60d867f18310ed650b83b5137a2e4a1dac3b5175526f65ce8b9f137a2e2a23bc477130d303e4a38a74981714743658c099092301e514884a97d71a2c34a8beb12cd138e0f1837289bb1374271837298030da41954bff86d20d7c3b940e3889a1772055c44d1599020e04180ab053502c607180b10535162e4b783a90b152ff637a83e8807304ec01c4bf5810e0032426c84d143221425f9c96900a20b4412b442d885a10925f8c787143e1e225f5c09f12c52fa61e9810497c733b46c38d011aee34545d888ac80ff259c03f85f894bb29744b34bdf83aa072431046e78f421b9a201c5a70a3215b201bc403006e258a5eec6c913cd2f6e28283730daa1e424e1c6c113ad0f1e34a83c6934b1d4c40887e091cb259c34089a50361238647288e117da2fbc5f289c317b12eb647c884a9747259447c8216842b128c10a84a0973705bc584491392122592487c963160a10e406344b98972244a232c4b9121d108e2118464883b10745d54a17876a2eb2489ca17122512be50b8d6686df0dbc6868d228903120454284af193d2cc62408c9a964b120464c436f86de2c9225bcd27096d2cae0518ba288e3023c23889628917023c24589628cff19fc4b24489811e12244b149ad92ca147445a82170ada1a640f3829f135928560968b9a89ef046427b45e1942a178207dc1b901f5293e2e48a4e95db1cec2178b30846308c41388ac4822f0d2c5954107820e045a551c54d15d906fe0dc81bf154615b20fec12d03f900e60448038956b06e40df8aa30acd268e55a897092db25b44b244f58682268a162c99d12cd08be11782c487b725bc1d484f4801b00341ed4b6784662b020fac40103e92d0e3aa8b308ebb1d745a1498996ce259a20cc41912d5193e4c48966840317242a7864f035107fe0ff820090f3231c43c493d927a25825c7c5c5171d0d560ea81cb15e90446088835497ab258c06a89a5019d2f2e1fb8679116601225e4c92510352f1e2e7881497771b2c4848776977311ec34585d9135d11fe490853e81331fa402985f908fe02644b04bb786820cb25d8cd25096d2ebe29485c3173125364a6835a974b14a45cc4ba3814a0d6a5d0cac306e52e6e4aa851b10992e6628a850a920f25bc44086d510ad20e648388388a4307544d9450d8a421432558c16f15612e5e2e38996972b02ec4d080b28b7b25942de86009723259433f851d0b7a2ba25c7c42f16d9028616882ac813b026c04e835a811f023c0508960971b1b2c4eb490d921a243a136c07d12dd09ae135826d12f52e0e5c1879d12d5034e4b180d3132a007a5c4cd11170f2c94690836e89b7226c6c040e581ca136c4b1421192c601441084aab8b562aaa5c2c2a906e52e0e68482a71a1500860118021163a2c6c07a80e512c22c544b14b818cb6284c32e4a6b9a0229ac25b426d996e09b465c4b7f83820dca135ccb9196e09ac4b4426d84da25a2462c8c509692df64b3854b0d16198a5bdc7570fc100ae37a802a96ef1884500861e823b25bc188811d06012a86550847f15b6031c5838b05162a022c577845895432584578808f15b62a82506c475085617145b6498f931e258227bc4f7148516f650685bc96eb2f643188b0d97c22fda52cc3f716190c164b08af115410bfe50b8a58815f0bfc057830496e714644254b718b4e148c2d145dd959a2a4435045b3889617742d94b6f8ea21d541b14b6d8eaa112c212422384ee07cc1118ac096d723e45894b5b82960034117803b16b52da62438b62955b0cfc55647b197fa1ec45ec8be095ff1fcc3a38aff004e0d8a5b3c1b1134206a25b2c96f104a25543b94b638ea62d8640887e6892f125c4b14b5f92c219ec3514b5d85aa1d4c3f343fb8e8e0fea5adc35b092a210a351c9610ffa0fdc25141f58a9a07d2106c20d0d452d6616a81ec810f021c044835a915b285c6b246718ce222b441c45e1804e1f8c37a85e08247048c1804b5788660dca5aac96f06c20bfa442c96f06c20c1218bc317110a25ba14ec48f091a0d8a0fcc96b03f20a724cfc0cd133e033a5a9c4510f0d25de09f89769693259c2478b4896a301cc05d4b4f8bb2)))) (q (q (ReplayFast.packedGroup 6 0x22244484c0d998231fc6744a87950e31fa4f6c8f713d92fe65e78bd916ea2f845fc4423981a108a654c1e9179e2f82077c0ef12f5200e4018764994f24544568a5794ae294a652c3f30e3d327e36588f7151d32766bf8c791b0108be2d385190ad501362968b9880770134044822e805f00ec0174bfd87fa2ff245cc68f0eea283c32d4895912a107c45c87c71919326e4f989e902f9326644988b89927064c2d04c918b8617141b14c8f8256141422180d099171e6c20c499f933e258a033c1a900ce1a02500ca010b3d1a463488820908700dc4214b7d92ce17645be4c898396027c0d44abd957a2aaa285c5290a15321e20a837307fe1fba642c6d503b1320e4b3809f14c932064b38c55188531ee2d385170add2c7e3cd8b1e885b175c2164bdd83aa26225ebc96512122f5628e85bc9783027c52e43f18b560fc42b44bb588f611bc52e896295772e2c55d4bb383b612925abc3d3070110b6225842c95772ca455d4af7886e31ea55dc80103d12a1e6518969192e32ac57b4817902e20824edc9db06e527b63658220903b04b409b851b1625133e5ee8b56875f0ebc1d4881c83fb13bc0fe83ff13da133a542c3fd06e524be4978966942f0e8455d492f836a070c0d848c388f20fb42504877806e2f5243ac5c510e921b653e83728bbf230c12f438d92e20e341d08386896b11bc259c8110fd10bfe4368bb505fd0f8e5da892e879f2ed42578877150e177a047c86d011e2ecc50b84b5150a0f3c1f184b31a3d10164368bb508091ece0478bb30f652c0e5d9808f1605294e5da8a52917321b445c44079766023c50b840691e721b4479444f90da113a1ddc08f0775118e436808f1766285c2314895811e2ecc44a488b811e2ecc445474f811e2ecc3a74b29811e2ca2401c08f1766200a3b0c08f17661d8223ec08f176611f2063c08f018d07a65d981e88e8b2ecc047874491bf2ecc46f400b9766002c5e08bd689272ed4249425f976a097a63fc86d19ad2efe5d98bbe977b2ecc5de4c7d90da336263dc80513b127064b8886f13821f4a526c96f0a4a220c33440cf8c56293203bc077019d045608a8104883f2ecc436808f1946107a63cc317072e2b9a162cc5505892fe65fc8bc51111266e28a8bac8987130c4cd4c779012126263ac889111b22342114bc792e223e45e342e985ca0ba414a4c738d96314a5dacdcd125a373a436cccd0eae333a302cbe70f6112a6218860509511ab6298892d10da0c02254c4a513be12a2149c2ab0525181630086ad0c092ece5d985c9176931c64b8839504e61f4a637c97104e60e0a636c68f12c52af62b9857b157931ae4568d7698d3054c0978954930714cc342413b8276260a448c8910ec9319e4b381cb013a26ca632c6410659318e44089fc98c30bc418e8a0298bf08ec4c34adb92ce072c04f89b295b3072c09c81b9011606ca179c2f3063e280a230c08f12c62c1c57184608f131e2c51187888d7322cc197445986c62dbc35c4439847627244b44305811e1164182408f95b22b6c21c808f12c519d65e78be10ce931765928cae8bef25ac40284370bed316e1ca8383138221ba59dc75116753166597807a98af30143298c0298ab172c2e68362962b25bc62a86d51405116622c80c7162a2c1a62ac96f025e054c4aa4c5392d61fcc3424c518b921f4a551c6f51545313e3e287d9098931361a08334989704e4624c34b065d286e59780fd09911be637c86fd094119a63348a1b0ee5311e1fa856a988b04fc0a28508936f1a544db4c4392ce19bc4094be392ce173c409445b88462fdc6064423942e108a202ca1711c22f9c2028bfb11d23044477845b089e2c9447a8caf121a331448a8cd917c6294a3b2ca170ec9310650b845a91cf285c4734c3f942e101244aca171129107e50b841e8fdb11bc3fe87ec987b01cc21285d312c924be6b6896f095e35dc4978a5300fa361a61dc393077100f64b0803d127d20662948818932f1d4c4cb4c3991660fdc5614c3792e223ec39f882e91e308d41b3832a85ff32546588c3511d633644788ced11ea34044868d15122a2ec417f8a52986b32c457d4c2f92c601445394b8592e224ec3a9881e967311b4337866695372fec3d8863115352c462fc807f16710c5e18b88dd06e12a662008476952f24b41d4885a8c7f18fc4b24a63869604e419649a192ce2c444d08a62933b2a644f78a968ceb2fe45e188888bbf356c6b0450391660d0442444df83be2e142b6437f92de211c514885a849317044b3868b026a27e44ce415d849209dc4b2837b06fe177c4b48c2f002e0044284815d0eae01d404080010a3a25ac2178a4909fa259c3f98675186a16ac1fa85d509be17a44b1850315fd30d64b5842f149210d40be85a7155e17c461a85a70a4a151c4414c3592de2bac1af8531060e151c5734aff902230d233ac5e102722adc4b7832d116619d2418c6950a5e189a2efc24904ee25ac00b80110a12000449d8831010225a400080170022142413b875706fe0dec1248c370bbe2984459854b12d61fcc4b284fd0a2219b40ef841302f920c614e8aff085e25922efc96b12de24842ef88fb12c9177e4b587f30bbe24ec4768831053a2bfc2178964818332dc65c80c104d130de0008017002214243ab827712d61fcc2ef893b0102178447b8a9512dd178653089b50e01) (q (ReplayFast.packedGroup 6 0x30aa6bdc7f7099d35d633689649abf08ec3f9805297e716ac2b54b7391f605f23ebc6cb11ee317c59983ef128e2dca2b7c66b0add138e56184e28f9b08d449a89390f9a1f5c1b38d710656357c4b2866d026635042e08d6900662fcc35e40338f3200ca6afc23506ce258c6af8964971b20145c64b1f92562c7a6b8c8b306692fce1068bf2990b141464283729ad724246054d6992ca145c2b6829f0c0d359e1f583629acb22c428e85fc981722c46054bc99162144c41685fc8bb325c42ec8bc880671e5428283f50065301e023837287cb1bd41f240cd99a603322adc55b0c0e34343948a70822704240898b5a8f371cec3cd4503980e140a531c14314c6256a6afc3270655357628e8c08971f12345c74d598ada16bc0b044b18c0e15b40ef84b09a7f204424387e6954f25bc6b786e9154d20e64b084370c6514ce0158b32864f121c193447391660cd21a2c17d0a0a11ca193c5c10d1a256a159c73b0ada0c9c4b28909042e1a6426f834505660bd435e880f0a6a14cc49a8838828b051469f4d578b6e1a4a6aacd8f0ec500ce019856894271874509861e89b7136c6bf4d53874a0e7c2754d518056275a6a7ca5f098e15aa6a6c5191a9621221dfc3bf06c5352e14682ab0c3928862248786818728843a480c300560f92208c87d10fe1042624c133189135263f9802b0fd12c365e68b0d0845351e43c8801174d351634683d0983f258c06c8c1e9a8722d419a430192de046c188830099f717644a38cfa9a83153c1954d3f827e0d6a69ec2c909d5341e5e18bcd1a0e2592516c81b145a205232ec47b0cb92fde5fb8bbc9a771134310452d92de20a429687729a730fcc251446192c22bc42304a1f8b9226ca2fbca1f0bed34de66288f29a6b224431889649a67259444586311121317e365871c96eb27c44b44ab981162ae2115c70f02ea05dc1154a6393f2198a1cbc0c1072e306a115c22b14c524a65e68b748f1b11343c64821901e24a434b882088cf2f6462f422d845a298a220c4410c49115623384549a6313c40be4a6b94d622b2697c3d301dd34b64b3866f08f63412695c68b0b8228f2694c3630a2a1a620a8c1510281349e597876c911b18c44464c8b886a322a692ca8f16661a120fec12d03f9348e68884b681df022c0774d21811a028267ccb31195d33366668c1a88d705cc2354a3d8a4618ac67c479b8f3628f253ac98514e927be4f786249a3f25741b14d1b92aa257c3b9443388661e6c3bb4d19842a0dca687c36312be14544254d0d8b82033c3034d07910e3342305c5c1019e182a258c29f0a09117e22f84b094ab259c2e7866f14a934164b385c10d16197a67fc6d506fd33ee49d88f7132d19a64b188110cd132ee4c7823f197533e631289ef145d33de5ba842282632c7426e8b1a81df06e409880ee99e7031c3b34cef998a2efa676ccf5117d3326284849098fb32bc66288f311ea31f2656c5050d09327e58e80fd163531f66558bbf198234046644c5f92ca2f0c3188cac98a7356c465476d817a02dc49f80730ed92066246829d130a206202ec20d06fd012e025805c9883340c68a4bf58ed231fc65188928ee31fcc629847393d21dc2216c47308592fa611184e506b5167e28d8546846f0ffc2cf40ad9786107a04ac095046e02b25adc01717d1239e009801517e9046609485db02310046008800f16b512064738480987f30fc24048e991ce23a2249cc3f11d1119e249846688bf124c22f48f398fa23ca609cc7d19dd2efe63e8cec883b10745df43b5876a2efa5decc1318812ea65d48bbc95972b2c4b84c37986e25c262dc47918bd27b64f6896a917322e44b34c39993e25aa461c8c312c12ed62458bb495b305bc56c4c2998b625c25a0c96905aa20445a081ec9533155c54c4b9b868230e257bc487185128565cd896690eb04dc50a44f7820613da223c749088d0136414804c811310ac43a402f811200ba3b2caf712d514362a4850c849309244b3410f8a3e043a3b0c7610ec9175e2eb844b0d161b725a5c96301b62d2a264c3ff09910fa61fe83e899972c7458d8ccb01e929ae67a8a6a969b07542044a43889a2d32072c44b148501de4b180e500ed33c6601842299cf1a2c672c5c10ccd1a46493869099c72fdc4464cdd947e0dca66dccf519f93356282895519aa0dca0fec963025e07f2565c39509c2270242cc95510b119a64b1844d12de24ac56584cb159a255433488590a4e1b542774cd988ea11e41b1417f82fe0d8a59bc92b019e141459b4a57922a295a0f4c1e9110d323e09b8c8e8ec32f0c3b043e399d2340467e83e2986f307461b43e39a2a34445d883e299af112424b4cd58daa1b243784cc39256113434a852f15e931fe6618c7e99a707543314cd18c622fda487c90f060a2a2c5774ccf94ee0882077c1cf036503b607680ee999b0e640604ccb800a13725d9c4af1aed06d60da81b2809b170c02644a197661282022c90f060a011457740ff963a03fc58d4cc99a2a33a45d88cfd09722e241e74c119822310218bcd7f062e36025d3cba71779111e21784469983330463f44118822255265fc76703d132f63f9860899770fe4020871c888f1714223440b8b8a102a65bc5271106146c3158546994f24345d88ca6996b07a45e743e389722e1c1f147d583d2222212fc7d504bd32ce64b8caa995b) (ReplayFast.packedGroup 6 0x23432e896093c32b341b9464f8c9e25924d8c6410655193e4b4809712c210ac37986f5012e25841b18a490a2208ec327895f12de29842f088b314b1193e28889e0811b025c046896718da193a287c969026608ec1b3832a860f143c53a425792de0c1c4d8830284a3279412b417f84a205fa1e1cd0b17060f0a26fcd3109bd13364b184ef06e6110c266496d92ca23e44b647c98f922592178c9650a3a171c33f86af03be033a177c2ef05e21c82058c51114b1020e05880830605277e4ef87208f9310c43e44a0f83e62d9a22ec65b141e1172252c66f094612941f9843112a917664b88b850ea628ac2ec40e1898a038426845758ce6152c2ba4d418a96100a698c51d11f20c22590c97112761d4c2ec8a2b1641348647c882e827f04fc34d49538682254a1adc1ef06b511ae037846a90a3147447c885099cb361c6bb88ad1762334e66d8d16849f04ac096824e99a322cc19649c189e223e44e04cbf90022e9a63dc54f0659314e5c58b79100232fa615c8090e01302e47c89648f57342c68486770cfa1e8e3d187ab12f9048e4b783a902452f9e33d8c7a95ff0434081810b15fd2f56496892507012d163608b4496a70da46264b4d9546083c1b14b4b92c21ff426a4b418b9205bc29f4b3d92e2171c491853e811f118c462808f166f1e746704a1192de28441b84b2992c200fc06d80b691ef33444b247d792d61fcc47b88b118e630e43eb401f96a6007a361cd13170d180603986c30c012c7e408856295fb1b3c0fb884b11612a9e28e8bac954b01c44c74a958ea62cf2159c80905652a361b3822715f929ce47c894711d9291647c8a318ea62a524c1c68d15e9211e34989828e4f0da41af852b108d0f8633f866d154a12544b34293842e0a4c1b9428d851a1c9c1f049e18b86142a4bacbcd17ce2a6a4abc9650cf62f5247fc36315aa25e2446c305118e2e4c5d38bcf0e8a33444b2480b8a962aba3e6c3f7116215c23c6c2b71a411e2e2e68424886720142194749867a0cba394c23b0e451a0e3a7888c8cd7341c5de460b92c62c1c5718b288c0f0d841994603887e10922b7c6eb0a9615bc33589e08adf152c375856e8ac308ec53089688abb25ac3a48974857b0af440543fb90221e32180c97112422e1212bc96511f2180a108c96703962a344d940cd86962bca057c9631022258c496844d096102165538c531b0901861fa8b26806b23fc11a8227006a1cec69f896300a21fcc11d87e30912357c407880d05aa01844b281dd107219b42e0892b04ae0a3430385170a22021414e80cd12ae1afc36b845101c22c7c3c58b331156158434986830d55018647f8235006a08ec03083fb091e123467d4085901e1574042406192e201844b288ff044e08d43f9823b006a1cec3f184891072357c16a86090b82258c028896f03ba0d9c406880f04ae0a343058649185e08442288301015d182e124896486030eac180428d94e21ca41f042578b8219b43f98a7b0d7e1b1414e85111a1a181c1fa8a7111562912030c96511fe08cc11382350fe608ec01a873b0fc6122441c8d5f05aa182403085c112c601444b7866d06ce147448486cb116228144248ae114f6182c21a837307320a340578b4d04ad0f6e24387cc81b322c462f40af81b213fc134820704b101864b7896300a20d9c092807b1696075c1ed83a9015e03644cf806106e128462748207060d127e4b0880507ee127a030c079028a01824d7c02b0fd909be34789ae84d309bc13449d1851e0dca4d6c7f300cb00ac304406180ca01840b040cd94e603324abc96300a2084466984088feb0b3c1d387f4929716fc067465d8ce6197247fc54b12ca17044b2866d006a272434586628f9b1a34672460f902212c226bc89909ad156e22788f485730ae42848d2089632b3435042b380720d6a12bc2ab13de2842089c66d0a3a15b2061c4350c1502163f98965101a2e3c2ad40598186349201ac8b112ca1f345c785c1010a089c41c866d0566095c39d8d5f1022258c028880d0f6e0b5411c823b127625c44fc8939126a156c6b48a31006a1f3449a8939010a08ec113873b1abe1edc4068965171e156c2e0866d0566095c408896300a208e449d897113f20d9c02c813f0d16048432f8b5b039e12c202cc7cd0e7602146af881112c608cc11389651072021c40485c10cda0acc12b80510f6e0b5411d893b12e227e46b488ff146226b4345805914e6197a01ac96f0c1e04fc4e88b410c96044c0e7808b006a2cdc303894b12ad2d0633689f91a09183e4b18051046625c4404808711fe26b402c860e9297147c4a549d182ea3412307ca730c1d156e4b285c10cda260435f89f70e3a156c39249ad8fa60e0c69848ff82ee015c307c65f03aa267a210c3e506c5095e09989dc810b0acc1b387cd12ca20e433689f9065604fc21089d11ae2350449c89350b820c9c6b4865f12c600cc0ea80510c1e0b545a0899f04ae114410680850f1224b4495830112de13fc10488fe8c1f25945c785c10cda1cec6a4851103be181c686860f0c1a16fa47fc08708110f8e6558bbf19820f8a3ccc73b11fe1e6463944b18a3e3562159c2b312ca242460542b38f9a1cec159823b044e357c3db88b10d9627dc4b2866d0a3a24245708d0c856725bc1b385e1066a35c46a08d7512ca147448485c103be12c44d68d0d0566))) (q (ReplayFast.packedGroup 6 0x19657b8b0f0706172c2e6875700c912ae57b838310222dea014c965034e2edc55b8cd1107225ac0d284890d46022c4b180290ffa24ec3298657070602c43ab84b513a200aa014c54b0ffa2adc1fb80290cda159c05884ab085617ac34184c30c3912ae3fe8ab707ee19b425584d309c6173413749d188562d0a351c7fd07ee19b43518633042a10ac27186f300522b0c51b865713a1138e3fe83f70cda35144c085170a2215a401584e290732f1c41c896497bb24b449283868b1316246ab4bc7834e022c4b1832b06d21cec4b48499006a25bc347854b082a250c647892b190904560848114974b0da44da4b9991622122144c66d158d0a0e1418288969f153c195428985121a62285ca490a152cee28e8d44963f18c44484a0994121592312cce9199a330230ecad50bff00ac3f242058c46081430d45858c4a235430e433184760cc41af896885530aa438d85850bfd2a9e1f780d8916b0d0419a4503916a140a54dc3f7158d154e081802b0aa529ae11d855293bf16ac1fe85a093071b543cf879092870ffc2d585008feb07341b287f49253260c5ee8af48f6320244e446d18b9205bc4db4045876a10741e588c7171601145bc46b390120caa32cc44d12562c7a328c971074e25c40b783868c93258c22688110d1a121c26545f982de17664b28bc312510ee60de83b8884b009400183c28603075434585f885ff22cc1b483328047008c4b889250ca219642ec423f860225c201ec947178d008e011847b12c2121c56c896280631acc5a74023891e123423d89690caa194417f823f154e25bc09c87b112c2121c4b1813915e20c140188b8b118e2e4c65f8bd9083a2f4c5f28a9b15c62c1c3d9866b191a2c9455381070cb21924244865105fe008c09c89dc8047002c4708481007206e401e829d00562dbc00086c11676109436881b3194632bc475802312c201bc00680c5197624fa011c2b3128608d4113823b090e258c244880906f20a743608b3b0da2328c65788eb0045250e0eb80228f630d2c605423f974a2592083c8b30091008e4b2896f020e0f0c1bc8b6f127a34746ad89611ade34ac1cb8cc511e6363c02488b30f6227dc11f87f313be33840118bbf062e23f44868a731b7629ac52b47b186e6033c2228a3b07561ec249ec92d0f63249406442ff85fe11ec4b042ff85fe2b64243896285ff31d45ec81b9154e25bc6b7803d00622e2c20e800b091204e4571896908f600e4243848d091e2bc458383050f66231c5c98cbf17a62f3c5fc88e117ca1ec45de8481128e363c4f8870100922d743b78dbb1ab608ec119833d069222cc6468d1d07a62c940d980c903a6071c1cf8b9919ea0b6449f82bf07f224f44c78c5f12860c5c0378ce105fe202408383c298eb121c4b14b99965e0e3c1cf848f128e0e1a4a1c9651786250a553cb9912e22a9c01886510c92195409c8487091a123c4b18ad90dba11444af896910f631d40ba81771012300263ac8e7180208ec4048379053a26765b78b4490f71b74222892b0a5e267453e837312aa1b5443d4c0b844e0cda5ccc6510cb229144b24aa788f625824a1cbd90c6231d2212c3d3084900f623d848912c206e44a1803c902b25c41e983828603251c47c8814806300c43a98971060225a2391c97107a61f4a322c8b1154d00c6018897112d20c0623d8961090e258c077817702ea0c044b788090bc1184650c87228063194432286550cb212342478031128e259447c8a73173214543084031891e00c42468947181627e45a746118c221a621dbc96508620eda180c487060219544b1896519ca05d40bb847b009a25844b482b300020a72672c96301de11ec4b043018ca212344b8848f0a7a0c0262fc7f318bd1dbe11a85e0816b1dbc4f38073016902e64b080b901760fe455a4a5399d2340c485890d122a339452944c592c6075422684c499db2e1c6768d129a9317244c44979846a075a2a9c55312f135164c08566988b1a2c0f84b2384722c8a5cfc36106652a9662282e683af09cc3c6416183ae01440b049df92c213fc5528370887b277c3924425978e25920b9c429087a10920b8c17102e620225cec153026e2b8c09889629377258c2378811092d266628c88a510a923fe1b184011331223633f866f0d01107620e8b9d076a0f2c5bc89bb173d0d464598350908f211c4b5405980b225aa341c02b11fd0ae63418964844b089415c4345868a25aa23ec47d111934366868964991725c41398380968b209c5a24c518b8e3142236c2351abd09be236826e98e735144b140e58e8203925adcc8b12d51a4645e8690944b31cc4b54823801e2d6a0a0c171028103264b880c9070120564b88823144a205222ec45d12cd11ae13c846a93df27bc31147998f3225aa01cc239007110b63a0842c87870f0c6844a758ebe28d23b8c3f90169180e3b8896a884f109c30149b5865626d419a48cd8b9213c446687d28f7f209447c89a68d6324b435845ed86820cd225bc4b71a22344c3ce8ce1117d023653a8097013e258c3df808d0bda2592636c6731a812e1645d83a297031c044b44a2d92e228b4380896e91ab172449688d507012b4e0a282e694eb259c3ed848b14ea152c4b34a75970219b44b249e595a60dca32ec3990049193e42f8786811b1f6c327808d12ce1bd43798c5512c902364b3854b0916) (q (ReplayFast.packedGroup 6 0xcb404583b712c10bfe345820506be258c04589610136027c05981a5127a03f400381a70912012434d832b05fe112c222835f00921a6c19586b3116608ec1bc87fd0956195c10d89c306c50bfe459823b0c421ff425589351272259451b82ff019d0ede3fe8a9916de12d2196c8110d1a02bc639840116dd0bfe14686c70879086e3898c5b0d8e2a12102c0b301fa25bc10289b712c508164b7821b034a02cc49e80fd000e069c244808b013e258429789690d1625bc5148829104e186c102844b12be0edc3fe832d009222cc511878306fe0da434d832b0e2608ec17f87b4876f25bc1b4836710b61b544c2886c865b0124459869b06561c4c11d832d05ff0fb436386570e3e0dcc0e08c5a843725bc05981a5127a03f410d82ff0d1614bc42b87830c350bfe27c89630116027c4b781a50052069c0cf8489033213ec1b489610d360cac17f823b0ffa12ac04c864712761d5c3e98965076e13c451b89a689f7069449e821b12de14bc3b944f992de02cc07e89b6843725bc05981a5127a03f40038489110213e405981a5127a03f400381a7033e12240cc808b013e086c045896112de220405980fd000e1a2c36e8969088a0dcc5ae8574843725843fe896f11021a2c36e852f043625a4222810706e60fcc27d85d70dba1b5c3c1885f0f02261404c850f10f513ee1bf8c01047612ac38f8647135113e64b1868d089a1884084c963089a1a34084430792c61a34226860e816725a40d3830712de02cc192c35f0649128e11a870081670c1c4b784a30165132e22688110b7d128e3a9893b034e122438087b5047626944b187fd182d0c1e05980fd127629144b240b3834a24f4244812712de0c1c36a84a3034a049c18380c912e224f400381a712d225bc36a888102a614bc50180b310b6300436381070ffa08ec3898b330996257a251c9610116258c408825918e6128c483840112bd132e2258788894714bc4b74325846a0caa183c1a5024e25bc49e80fd000e122418381a501fa001c0d38489011625a4093896f0d160124459852f12c224f43fe821b12ca2834234802b053e2d7451b430792c61a342268811159a2594297829f86e6033c2228626843725842ba867307ee3462084c6491022086c4f040fd8b822592059c96f11021b5414f8a96800f001c6958964800f00a40d381a5033e12240cc800712c2025c045809112d20c1c4b1881100920cac35988b304760de40848b6912d6049c4b7832512c62da4329864701661d5c3e984f1159102ce323864b0cae194c4b18b69102208ec084896b024e25bc5a2896112c620444b5823b0ffe0de4251897112d603241d383a11166258c408896108922d0c265807308060d2419e80fd02b602ca251c363080229aa192cd3f09562dec3aa87510fa613c44b28a790e2223fa183c969000e25840458963139e0da44e4835f0a9625bc3478414853f0da434d426987ee159212cc7551441092e3468ab2824f25c41d480c881db1d944b24077999225c2003c969034e01dc4b481a709120a7c00385eb06560d7c2f240078912069c4b4829f034a15b4064892d12e20ea44b788830b761ff42f2823b0956191c32b8653074e0e840248525149a280c45d820d0dae001c0768969034e01244b881a50ada03241d083a7053e24b41d4896f110616ec3fe85e5091208ec25586570c8e293445d8a03041a001c36b8233013a0de41b1812712c903b64b184b50eaa0c1c5b74077809222cc1a58c6c800f22cc6368349067a25a44e7823b0732055409b812d033e12241f6898715321c7c01b89630116128c076832500ee0b3412582d90e6e001c39c84f90d3e13ea03bc96904b201dc13445e586560da452645bb846a0cac2928bfe853f15b44b481a7034a12242f285ff12e203241d4896f12be0a7c04f823514ce258c195868f06d2155c20085ba853f179424481a712d217fc4b881a50ada03241d4896f12be012445987fd0dea1c4c255883d1076194c32b86470d320a7c3e645ff904a25bc1af832b0bd71ff449d87530f6917964b28127824e040c62a842b13a2258c04586328adb25944b589090eca1b2c2fb455186c600ac4ce44e38d8e0dca261c85313fe213a255c7e514461f8a1f1c51d0ae10cb63fe85fe84df282c4b1418d889228d2054c7a31a1500a601480a9046a25a208ac8050bc904064c080e39162147452c40a9805200b411d81a7034a067c2448199015200a40d38489011604044b440a992c62da440889710152194c32b864b0c8e04244b580c9070624b43ab84e112d227c402480e307061d5c0648963102224b408a88b30a3e077c2b685a70d4104560c6810482131fcc39d809881532dec054838312d504061138961009227c445986a312c903a60848b2c80cb24b44928386805320e44b581a50052025c04f8c7112c2258c032826f0b9e2592049c551016101960d28839005225ac49d8c7080532adc5bc83cb076a002c0d38bb7191a0cb419f832b01d20da46c7883919c225ac0d28d1d1542351c5e988e112ca2f0c4ba88e90052258457880930116258c58280651276195c32589711b7603241c18b81020213844b78cf519860e3408a8c9f1606341c5de8b2512d2328c4e48caf171610544758801084a0e5c22782b911ea331464a83e280cb00a44b0808b12c6259441c896b034a12240328a1d0955) (ReplayFast.packedGroup 6 0x31c46347f997a62f3c302408197b218c404047e5889a24ac41847b397722bc23c0c00b17a623821ddc963160e2b8c1dd4773801623845e18bd08ecf2c8c5654761991e32121dec20d07791d7e1ae83348e931d3c69a473992ca34c417847378ffa11ec2554501964e064c280401f88120b5400f43bd8d9e0d6a1d6c3ad07791cbe4b1808b0396307a37fc64113111ad640880528343121c0d0404187f201042b346a3889a20443c346638cc627e432f469f91660d04392468396ae25c233ac8f9104a1efc1b98a1910e919ce5c68960886b259421a8bd68cbb122c23d81a88a170d8c288850a8c9331fc65188928c7f0b4c1b583bc8c67052c380461d8aaa2ce230dc5e112dd114e34a852908a5183e37f89c68bff0d8c00086408b1725bc104858a8bf3258c408821a8bcb28242b545d991f21f4a289c51313fa1b041b145bb82662e7a2cec3b5083a0f2c4638b8b121e2de226cccd712c5129e26c84a68b0b043408188b107de35122bac67f0cda19922b6c92d1242032227dc2d1013e09cc15644f98a5216c2267c1550c7d132611385e089231a3c49c8927092112961ac8748892322f440b448987fe0e72233c9251a7510f637a8a98885b04e403f442387a61c3a0a7c14f02c110365c58801047910164ba8c1083232f0c4ba416982d206442b543d5870e03241c084f112d61d5c6bd43d1929e12420e3c1c703690d761ab835d12f50f3e3af8172855304ac1f982a90e3607042ce43c394f234921dbcabb11110cb632e83c2861f2c1c4b1896115c61eca054c0a91a11081e4b78207061e095a18ec8eb194632ba120cbc312e900564b7892b19fe0a7a007c00f16460bcc00a824085ff1b1c60442f386ce1aca00bc3050ecd003e007801704810b8e36388810985096e06584a4849f259c60285f9084509061e98cf1129e176211ecb93174d08166088bbd0bf2300a0fec369169d07c6345898a816b25ac34287f90169070e0e181cd12f506864b3868f03e105ee5e08966826325ac39d868481db1a542268584815f241453840a78d2a113457a408197ca2fea03ac899113e25f2022c523183100b64b3802d027201140d0896f12ca016c28e893d0192053424588b114b2258404589630d2a11345518af50a4614a4040402d92de00b42518968805b122c4b3896f12e2011402d896512d21c04024823b005a08cc1e980c9127a01d44b0808b131212544b181d506f22044226821b15ea1004291808196de02ba03ac93d12ca122c3fe8a0d00ea2594472867f02b22a6a03ac96310221a5422684b504362bd43a884010d69016e4b8816f024d01161028d5b03fa259c076805b0c8201d40408971008a002c09c880102862e2c5bc83cb17262e9c5e988e1014e2a846298bcf0c0a3014608848112d625bc0d0873b091634743ce8cf5029a337c6c78d6f1b7625a4651835f14c2350c0988bd90752095c575838702f613c45f6825b05c608f42d5824f197210146c084db1142259428e81df0ad60f5433e86770326076c4b0853505e508f64b2896b0e761fcc3658993068904c64b7896906be328c1e58b93174e25ac3ce8cdf1ade19d42118b31195e23ac57d844f177e23d4680890d1a2a2ec445683cf14ae2e1c6bf8d81153a344445188dd19fa33a4543839718fa3254646824104c2258c582813112ca08f43b042f3811627aa171c2411919096e4b4835f0e5e096c1308037043508f63b28af08437258c34a83d0840b07f44b380ed00b6190403a8081008a002c09c880102862e2c5bc83cb17262e9c5e988e1014e2a846298bcf0c0a3014608848112d625bc68e879d19ea337c6c78dbb12d2328c1af854314c232341708b2504ae32bc5fc88eb0846113c57d88f5177e340468a8bb109720f3c5c38d1119fa33a42338a8683fb0114005896701da04e4400814317162de41e58b93174e2f4c47080a71542314c5e78605180a30442408d1d12d625bc0d0879d19ea337c6c78dbb0a6e2fe42118b3108ce325c6588c3511d623cc5df88f51a0234545d884b9079e2e1c6888cfd150e33a2057c9630d2a02ba053c97112ce03b44b5896f029206840a580a3012e029c04f823d165601dc284896112c625a43e98bd516ce29845f5844d09e21b3c17188b303fa3534282873b13cd03b64b780ed06be25a2076c32b040a25ac3f9848b0476259c39d87e91022258c045896101d9081611a8968834f1c4c4af41a5844e312a0cfc367044e31220ccc96312aa104426440fd8cde1ff42a5851d07ee18cc3e6821508562aac3638d50816725bc36a82f318c2103204cc31d0879001e4b4809912d602cc04589610fee10b439d8007034e1a2c02488b301fa02644b5890912c903f626780fd140a10e401586cb07e61c6c294855514d903f61a58574816702644b5873b000e12244b1868d089a2044566850501a202644b5896310221cec0d3896912de11b4380409992d2081405981a5127a03f400381a7033e12240cc82ff065a022c04f809b12c201243808c2b116608ec4e6868b0ffa12ac32b8647126a24e404c83ed042a086a04cc7fd06f22dbc04c83b70c422594506828d06c61b0421e43b796de112c3c18d1e865b02cc0d2893d01fa001c244896314860c1c3a980c912c614a419642ff840a02cc0d2893d01fa001c0d3848905fe290c131832506be0cac11d8b690192))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec2e480af104a25c4225895f06ea20a4413805f047608cc11383d307ca25944b383ef0fe21fec4808b490cda0a744c087211272197c10883e280bf0ac4278882512e202bc0d8844b12be0dd41af832b00be138443782fb169e26d441b883b088a21ac414886507a6290411189df05f20dcc01583ef0e421cac13042b184922592108c329056225f2050c35f015e20944b88829104e028402d812712ce17240b8829d12ca2d3c33686170cbd028641280af014206c4108835f12e2219c414882712d61cec18d8b4f1a860bdc2e4816f12ca259c28e8909053a044c33681df0b4e204c10b8bdb06e61edc1e142f7815e0bdc225895e85ef02bc2228865104a02bc05081b104220d7c18d8d43169e25ac1e382f910d6277c19a897107520e1c17284f107a233541b982f718110f4628e8964878f00d4339431b92d6089c3f986cb138508464b883a90bc208ec11c823302e20f4409383870eae25ac27887f3144a1dec23687e90916084215ec02b0e6d097622680ae8363258c22680ae8143028411a8968835b22c433540a1815e112c050835f12d102864da895f0362258c18d8d43169e06b40508a4112ce00d44b441ad92d625944b4878d078d02864af81b112c60c6c4128d43066a2d3c1ba80af10d6219c43289df0816027c4b480a1057a11140d682fb05f20dcc12e897103ae0f1c4b2425d92d61cec3648cd504ba099c1f2425d84ba098401b89630e0a1d82205c24912c90f1e4b0851d07d50f0e4b5873b0d9232b20d6c82510de1a0c4b284f105ca06b456043a38d9e302218dc82512e2350c5a7886910d6219c432875704e62a944b589df063602bc3bd896b1226289218dc21317b60be611781650e0906c617c895f169e06c44b389650a3a257c336858485f30d7c4b441b190ca29041e341ad8d9e3572057c0af12c9053617c831b0e4102be1e18969121e20944b8886b10ce2bd40ea80af035a0922057c86b0786219c57a81d50a3a25a44878865015e092434586950b56258c1d1882512e208e4119840b07a605241fa814d03610e8e5208b4f1a86324c2b541ad827226d40248239046605641e981b1000e06ca0a6c67f158d02be124886b0786219c57a81d512d2243c412897111fe243c412897112d221ac1e1886715ea07540a4814b02861a544b1840b1a861a1c34b8a29183206b44b584e1029a14744348865104e1e2405785ad0b420e8c2b5831b02ca033c32140af921e20944b88d430a3a25a443588670c6e17241e9861f158a2d9c06786cf18121e7c057463787061f4c2788c0905f218dc1b985bd0cfa1b9a47fc32b047208cc1e9868b131206c44b0867f1535190e6488b76881720944b8823310120f4c04e83770aea2b1c1f7895e835b21ac1e1886715ea25a4487886910ca28a44d2824903aa23fc0a681430292277c4d3895f0c8619ec2d58377081625842d088090916064c6a181ac91ff0cac34d88b1047623fa4d2cc19134923fe3f98a04878725a4412897110d221ac43388651452271c4b3805b02de25ac39d896511fe259441289710752271c4b3816f070e13c402d896b0e7625a448789b5099204e44f8823b0d961fcc08383c291ff23dc339896118322694351896311fe2c240a6867f134d19ce4b38a41134208ec1138672938f20944b88965138e05bc12449c7904a25c41d480c912d625a4434886710ca00d4345854b16e229f44d249c391620f944af855d12c9269e2d58c93164d26962828788933b19ec54d498b87de2b1a4c3c0170fa919ae1f7866a924f1b2c3f98724921f0d7c4b448ff92ce259447b8355182923de4b284371212255a479c3f70ffa1c7a063c0c7174e2ea44de8cf291bf2de46794765902e10322fbc96b0d9624242fb8764880b237c202483191020ed44708081106123ae6638bbe918f331c60948bd998e23ca18ecb310639228e5988cb091272c9418e4889964a32c220ec41d17a1221e20e8bd28017107400543b5876a2f4a440c3b5001521ee581888690f32c0c444487596062f3a182c30510f121b618288c6818f031c43c483d91660da419a40fd81fa25823b9c8b11079187609b8772828f051c53145138b9618721e8c3d112e1142e648850a88fb144c42642c5858a259a15cc47d0571217e49d8bb8834306844b344f98a9213e2074c14901d10f3e24183ce8ce3241433844c5839e13122a9c10b0aa5216e55c89668e332e544b044a7894e258212cc81104b103962e280e4899f04b426747178e321c5c2b3485387ea1c6438a83448e8b258c5838ae30e89213e5b78d3e907b14744aa86cb1212215241cc54b15560f8a3fcc6f30f671d445a2478189fa05f23b9caab0a2e15c2335c66d16750c3e4128b3c826b0c3c4b385cf026a0c3c49d8966880b2384202430f861e2c14063896312d22bdc60288c70cd60ed4546840d0f022f4c61f8c11178625d2216c1b9085919ae60288c7076a2de46a3878117a630fc6088bc312e90c3e18781430d360d9c4b4430f8f662e2c20e877315ee24ec58380c7118e10343c08bd3032212043358bb9061d1dce09c81b9171610740458c0500fe1dcc61f8c1101022f0c5e847b3971610744008ae316f20f2c20687810b3a2bdc49d8b07018e314c3fc8bcf09022ef447b87b30e8916762ce8c050f022f4c61f8c11178625d2418cc11187d10162028c3e902f) (q (ReplayFast.packedGroup 6 0x25ca12ec42f0e8210620d3c84d06120a4a0cdc969006a25ac049847b0b2e17044ad82e712d208cc591866f033624f41e9858d0cbd066e23d85970b8225a433783290b2e17040d38a3b012611ec4ad82e704761d9c3fe84ab127224d45068b9f1166195c0cd825d0b2627ba194c58d0cbd069e04983a9034e0494591813b129e0ca4093803512d50ca62e785ea84b72de42dc8328834f069c01a8968834f11ec0498597034e11ec4b580930b2e19bc41b805b024e17242c6865e834f17044958a0d04b628ec40387fd06c2256c1958333047622cc0d386a517360dca403c5c108f6024c2cb876792b61d0a049c09312d119360e481b9000e05bc0d94093806a024a312c6c710a9183e3248ce88b972e4c0b2425b925626420cacca312d2338464a856919563404312890b194d040653889ee8127170404985970cde25a40a388f0812728342cb866f0b82051c4b7892b0b9625a4307864d0b2e19bc2e0814712d225bc3078093125620dc4b887fd08f61604080823b02e212ac2c9858d0b32198c1bf8007100e1b540ca825b0a360a7a080c5c10201193651d89910c9a08ec08381a78ffa1a941b986c7034e0b8a352c1c1194919362e085970cde051c4b4860f0c1a024a12dc92b0b821ff423d866f032a096c14f80cf0a8d096e49a89390ffa11ec12d414f823e053c08240939162024a159c46b056504062cb866f028e0d9c19540938ffa040404986c11aa1183e1b3869a8b9725ac4b785970cde172c4b4822712a5172e2e585c11256051c51d899112d21ff41b38049065622cc11d88f317362dfa2f5c7fd08f624ec3a989690f6a183a2e5c9690bd617242e785cb070625c415e827904ee19340a2804913ba1d9c459811f020a147c52c45eb92d20d9c23d866f028e0cac0248b2313ba17ac11988b3159625c44a7811f020a0fdc28f86788507033c35242178506085c1b940cb8196129a41bc5cf12762912414c63117ed209e2c08b348d4b1a941b948139982231a30bc96b0e7e185a147c2331589066e3fe83f70cde066c049828f00562e822dbc5b700491d7e4b582c100de1d7a339ccf90ce515a664a831a8337066c0c9856883d332d40f4479f8f3e1e222dbc5b701511da64b7821310b11d8624e81168637228c18d473599c2294a0cac1951a71097e12f8d8f0e691d7e4b581fb072a0a523a5c12d026e055433a472b82ee05d440446e38e7e23b20c1c1831ac11a3635f8a948c4b34546698b830c4919ce6778af911d519ae39d817c8c870e941cf897a8c6f052c4b38971127618dc5be40619162100c555806106e518e64b7835f040d18de0a589670cda2592310c967090e22e230bcb7312d500f601e89708c2b02045e289748c1b0d9c4da45ed992a2222028c03700a11796555837307ea17922ecc46f16c5166e336880a8b2305dc32044eb91622b5a271cc970ed113260ea8664884b11ac320440b92461b8a1f5c74b0e8e0e021f1c12109c22c821eac4eb0ebd0f464b18811090e1a3405543c792ce022c54943c389e217621d1cd7f11423602060c0c112d10ca667987d4863723ac6518caa860b2bdc4b142fb86d20cd217cc67f0cda1a0208ac02b022a0d8a00cc14b00310bde3fe84b485630d7c11385ec84cf147448288af181109863108591142509761b0862d0c5604cc28785bb0d3622cc3fe828d0e3e1c941f984e284af346c4b74211860a2e9c5d489bd002d07be46e818283db2594318845a83631b1c6314183970e10946884165974e058c063413b84122baa057c96f06be095a050c8b11505017e4b480af0276017c4b580a10476089c3f98aa68277112c4af405180a2166a050c05f12d60d7c057886b10ce21945a78335116604ec05780a100be25ac4358a4110ca0d7c5a789b513be0cd445982f9015e111466a83730e561cec1958149029606c4412897110ce2f6c13082d505f608240f683d3013a00dc1c383d50d5213c44b081d50d16185430686390cc904ee4b380350d162dc42cd8a7d006e112c4af818302ca317c222873b19aa2f6c1338b588143112c4af405f815e20944b884510362112c4af835f00be259405082270d36132420b8223169e22cc28e83eb12c2239c32082488143017c4b280af104a25c422881b10896257c41380a112ce06b42f08233042204ec47381ef12c1084602f89650142259c41380af10520a74158882700be2594057882512e211440d8844b12be02844b381ad06be0ccc06485e105fa2584473880902ae04120f7c9851a5902864b28825019225c41cf83a5015e028422881b10896257c12e835f10d6219c4148865104e07bc3458d2b130a0a740d685c1000e2ff409c829f038e0ccc08386c705b21c4c1668961185e037c10841ef815e20940d8844b12be0d7c0f783ef116225c4278883b0fa61c4c13c827712c219042a68c2083df07bc09c833302b223920f7c0af104a25c422881b10896257c2a683ef1162259428e8375088a2b1c2b583eb0cfe2aac4b088e50d8e239c0a48c090c8220240f7421190ee166a0f7c4e11589017e4b2805f03de02bc4128971089620a402f85c912be0dd441385e104660f4c4b3829d042107be057882512e2112c4af8375104e06b428e88b112ce0f4c119820904ee2b141d181ee8563259c225898512ce19bc682421192ce147433689810cbe183434c405f906e) (ReplayFast.packedGroup 6 0x140e10686a289cb050c3a141e1801e259c4b1808b039e14ec5328177028625a41b38809065505960f0816489bf0c6c22f42a38b5e06fa0c1ccf51ade33f42058bb118d6247c0c182a2899f28346b344af9a12342c15082a515010dc648a84ce830735bc4b78d871b1235fc6c08a9d1ae60c640c1431193de28ec18886ac82c7058c11e42a786361152151c327095d07e618d845e82370c0c08d81f8853325ac03882a7053107e61b882a303f1133e1938d87095f12bc22f40338066145c2c48c32895f1d8c18d443b9ac210ea1b7cd1106dd11864658d8488bb12bc48b4441895e35e221fc8ad122d10ee4568d788817340c68b43e39a02240a1eac88111c5002e00588e287a3002c47043cf9b7224c21ddcdb908750e6e6dc85de864f36ec49843219b7610ea18dcdbb0bbd0b4e3f083210fc50b163368838818704ac06142c382aa187214ac3410a050986622896684bb09744b5420588ea29d20d6c1030359068664489668337102c4b741718d1e144a00cc239003104ee09d896e82c3153c34d414f8ba60f3a0a3c48f0aa505163398968824b084443a411f841a02ba080c9550c4a0dca02ac44f11f900d601285b50b6d003e007803512d1003e007896b12d204044b18055001e25ac4b4810112c60c9c251405580aa05c2080c23503ae2c82061c153018503be2e08100801f25a408f8b210b82051c243800f028e121c5908969023e04942fc81450491003e69f87510eaa03bc00781450bf1051e4b48963023e2c841248145807234bc11989c8824b24ec0078970823f19b428e8585023e25a4563880b0a960fd461985af0aee16b42c1857d024a19b428e858508d21fe462a8144824b053c2a5803512d6051c4b7812512c62da402d8620828f19b405d85c10492208400a814713de29c414680cf0e8610e40cd414f92e2053c2e7848d1319051614e898c824b25bc2c5812506ce11ac0a28160833f24645d5414f92e2173c11f411f8cda14742c288b113f224ec49c8ac70a96209c1fa8c330b5e15dc2d6857d12d2053c23487f906c6315416283770bae256c0cf836702c2047c3d8414f806a25ac05d896f029e1704124876713de10e414680cf033629c20cfc9631022308a0cdc6c70fe229ea0a7c97112de049c591814e82e320440b8400f8336003a0cac44b0f0d05c64b1848718e505960f38564827f137c27a413387ee1ff438f40f9867e0e6c16183b88127118423d81f080ab024c02a40ef930a1dd205ecd7f1b022a7418c8cca817724d41f1408795e234ca036cbef099e2fb202bc12b025a306a00ec15302aa306a00dc01b003a030202acb21001f02f402a800f02de172433681a080ab003c05e85c900aa26dc4b74055801e0c9c4b480bd16461c0411983d3049100ee3188bd9196a2f846718bc30fa9003e05e800f12d205c4306866d0a3a22c4413400f810e2bc44368b0712c20eec0b283b50102220447080bd040a120401d8c8d112625a44b1813300aa015c4b58ce1089e003c036813312de24ac13088371b7627746ad8d8f12de01f46b68c8d19ea0652043c66d0a3a22c4413406d92f2347202bc05512d204cc05e83670b9203bc1e8405592d225844b18039017a178411983d3049100ee4b4836715e221b45838961077605941da80811102238405e8205090218c45ec896315c6363c113803b006a067c09f8953044a33845bc8d5b1a3a2f0c43a887b10f2338c18e844f1392300c4488c97063610fc3368961006a25ac160896300760d9c09f84e1044e02f42e480370e86283c20b814715a6021c12383470486075402b805509ca02ec14d899f052a01b406f80f905a60f5221fc96f1ada01f441b8dbb150e1cd21f1c7fb0ce10ace21f84290f1509061da8241040907060e081930e350666316844082e718a434c414f8b16253a05ac5050d9202d2077c6cb0fe607040c980ef033e1c6a05ec0bd006a25a2077c19f0e521ae205ec0bd0cda22c428e8826817b02f44b0813301de25a41b3896b07fe053a05ec96906ce04cc077896b12c2053c4b480ef017a25bc4b5850f0f6604cc2b683670b022584326832b066608cc1598811090e25bc2cb85930b1a1664234840109220dfc22e8b6f06c6315436a893502e62754331819906e617c42fd8546829f258c2358333029e1aca077c0ef0cda22c428e882684c31704222862d04c103be05e896f12c2330c4b180ef04910f462cb85930b3228f400a432987420e2a05ec0bd006a25a2179c73b0d6902f605e851d0cda22c441341578f8a1edc59940bd8266055c17980bd12c20f44077824885e704cc1a1860682af22cc5cf40bd92d602f40ab812712d624f42e089610c6a258c07782f30d16164c311858d0be6198a179c0bd0b8219b428e81a682af170447c893b132d02f64b4813306c225ac194896100be02f4093858b16d22e7c1598962817b25ac2f5851d12d225ac09980bd078609e42dd8b2305e60f8c0ab8104817b25ac06483a5073e25a449e83610b8225842dd89b5067a0d24119863512c62cbc300815902b6055c32f80bc8567053c15945eb865224f42e0896116d224ec415882d12c60a7407785eb0d1619822f5c82d10560a742e0893b0bd625044a3465f92ee021a31ac5c10b26290a2f5c44b16da17c45bb45b9841a18d2194c3290cda22c428e882686531dbc4b4429395ce))) (q (ReplayFast.packedGroup 6 0x1dec4aa81390de20dcc0648c010a4a2a5a07bc0f712c102964b280a512ce25844ce8139021608ec37a86f30e0225bc4b08a0d12be142a085c96112ca02940858963133a259c0b8813908ea11e4472818d0ff2257c285418d92de0d7c0ac833282e3258401087fd0955042e4b08965014a259c4ce8139021608ec37a86f30e0232444db896e8217258401087fd08de12aa052c96512c2008423d866f19ce155450682bc811b0dc45d8402192ca2584010808d12c6042c4b0896b08f62594337808d12c6008411a8273133a02945f187f5000e04e413e81c706da20dc4b740a592c225944ce808d12c6008411a896b04e6070c0b887f5000e13ec09c827d056a02920b8c96b004225844b282730a6e25bc234847b0cde1ff462185cd00561fe42a8898507da11dc5fe88c30cb608542c789550bce16542bc859f06e60e0436a8a9682172b6c4ce40a5894a06d2051c35906720cd2046c965011a25844ce876f12de0b5c52285d102150236010817112ce08d44b5827312c22594637899d03861fd409c892f094a063415782c9055a028c052808d020e14dc4b789c1136a1fe440887ed03ea1d542b6823504e62dbc29c8d0f06f20ef4393418d92f60b640dd417192d609cc010896112ca14dc4b7847b02e210f43fc8b6f0aa231540c641c3871e0e841c241b5838606d44bd41bb856a06ec61d436d95e609ac16c432992c213544ed426b871e0ca2010c965004225842e3899d0ede29144b740f787e628dc4d48610813f25bc3df8b6506d21ae2010c96512c20edc67a896b18de356c4b2863115de21b45ec83d5046a09cc6708c8d12c2363c3b7896f1986328c4b18b070772259c6028c830272027c27d81c7092607145e184a504fa26cc15a83b50c2a2f340e98c1119ee25ec4498c950ad20e3c2278cab06da0e1407b8d0914de11941358d2319fa33a45fa802119810ede33d8a9a8043224401083b6877319bc23d84690bae339c2ab8550875b258421586b68727073c6ad437b918233b21b8ccdb08150db667a83e286a7169c28c854b0f990d4611d830b8e0225a2165c369149902764b3809d14b909f6165827c85cf1d4c49283fa821720443a989ae8207042c08184790f710a863208809065509b63fe875304da00ac25a4285850a0d8a13ec2af055909ee11a827d04f626c2142c6d7033508461fb854d042109b62ed845284d32e2c1344021963a2c6c01084ed199909ae4b78d6d06e109a65bc8801130d08664b18373099a110c23885210da5085e0a4832a8423152408a4203904a1da20ffc27704f219020f0cd630881074621f891f00fa35ba0e7c6e904d907262258b76838b21b420641af8c5a08641e0419592e224940ca4183904a060a0cac73f1035060e47d85c712461b8a0b9c2cf075902a63d58173015105fe1cd845e82c719ec1344121889204820afc925032904f61c883b88243120c4ca40ab902202aa08dc429078104460b18210808f0784023800f0aee330a087c23d161903ae42e864e818f1d4432c408384160962031c85506261b62023c0630e7615f40f0881112d225bc0078967089a020c4c481d503920b9c5cf84a309ca08ec45987f30fd2122c0d7867f008e15f4041896f173e031c5ee82e4818f020c4b78063001e259c2be89890392073c27281e110221cec4b484a305ce08ec3f98aff173e22cc226836d12522fc44ac83fb0b0214c41068c9106060aec18980451665011e4848927140a1b2c21a804706e6264c6a6892d02be2212041c00f0286259a031c96b0afa0784408800f12ce1134041827904ee04f44c481c900c60f6424584c5127a164c4944063801e259c2be896b010609e413b813d0eae07844b4896f06da031c5cf84e518560484082893d0d4608341818aeb01d6018c1bd80f3005a1a02079c1bd06a2044408740c7801e259c2be896b010609e413b813d131207243ab81e1089a25a44b7836d127a24a43518531041a0c0c5cf8c7705be0412041c1e1089a25ac2be8811001e259c2c28989039224f4494808307b2122c2c984c4810715f400789670b0a26240e4896b12de18c45ec81cf160a205c1ea8c0509ca32342498d8f0236356c0e281d10b0634746708cf516f2031c1da80811822224c22780830ea61f4c5e1838f07262f341358cf7192a15a41f1890d030633a46608ca31955020e0f0844d023625bc2be83c3001e259c2728585173e22cc4b5893d0a3a0c2c4c481c9125214c44b482e7046608ec0e281d1039e07542c1881106da0fec351820d06062d5407980eb15ca05fc28e8531116625ac33f81bd17222a04263821706a201cc1508c5106a6020c0ff829a82ff1a0424584c50fd2177425885c5050a3534360871102fe15aa0ffc20303fd143e3b5855286171b1c3728849063e1e2208dc00f12ce15f42c28989038a07440e481e1089a25ac408896912de0db41ca8949127a1f4c1cf89290ea6171c55485310a1e0834001830302360c2c5724585801e050c4b3458392d225bc251800f0286259a2bec96912de003c4b3817502ee15f4615458183aa11345f889590a1e2a4452886ba89d314a45b7429995aa1f9a08dc96b12de0e5456886a307f6083414c84e9023515f6007814312cd15de4b3816f1341154e19081f88a270fe438c44c7898e297c2b2450f92962f7a1b8cc6b00fa0dc21dfcad5077d) (q (ReplayFast.packedGroup 6 0x25c447d85c7032900864b889250b8e00820d0c1f3013d033611380cc82e3089c5804013802625a20b2c97111f2251c29f4159840625ba009c961002623da0a8c18d13e5040e09c8c2a807b11e41f44013807a259c4b0847b12ca19bc00985c904c100f601e8965133a258201ec9f1007a004c0b7817502ee20244b28961141a1ff409c896b0b92041c380860d0d6625bc1b487f9125614bc1bf818d041a040c4b2896f0ff22584506837512be142a081c4e106b61b3c3898d0f06c6095c482852d07e60aa438d86970d0e1cb417640f792ba142a052c34315e500f64b080a512e2259400985c911f229544ce803d01ee05ac0b6814d020625ba0a6c971104a11fa081c13906be1aca07bc0130b9225944b88961133a23e43fe8a0d124a14fc0c6882d1056251c66c802b01ed02964b8896511f2004c2e480a512de2094490853e814b0d7c4b08965046a26d44ce402192e2029440f40138042004c4b0885f12e100f64b888f90b9e24ec3fe8753020600f4377881b0f0a0812099c37b087503f61968a6e81c70d7c4da401380262592052ca2b1035027e1388b66802725a400940998a7a0a12009c961133a004c1a1896702720122009c961133a00844b88099104a25bc07e875312d2259c09c832506be0cac11d823305ee258c4728c670026053204cc96912c226744b3802112e204e407e88f901c602644b0899d01fa038c010897111f202944b18b4b1022027c4b0899d12ce04e4192409f92de1d2c3fc89210a7e2c5460e8401043102660998963039626cc04d88e50cfe05344b787f91242027c29f8b150ba2026433a414d86be0ccc0a886b2826725c43a989610ffa23e45a582d70bb20bdc57f8933126e08ec37981710056307409c85150a7e2134490891112de0d7c35c899b06121bf41b984d7094d03f6010897112c226743fe88f9141a171c492818d0a7e20b44a3802b08f225a407bc96107da259c09c85c7020e28dc561896d06e5038e4b3847108de292a04fc9610ffa10c404f88c31839032e4b888f9061d02ce5c48b3706f5029656d81a10a9e038a044c5c10c56149c1254021804225844b280890cde0d4a010c965011200844fc80a512de11a407e409992c21ff41f9809901ed02964b4896512c217dc01080891276032449681270b8206344ce89f90ffa19bc2f0823b01ee0dcc36389d6813f2584095815309510226010896512c2070c46488db11ae022404f896112ce04e405289dd12d102964b3812d0a362134155813912d2041c0da409f87ee027c28b896107ee19ec4b4804911660a4434c408992ca25844ce8967027202244ee89688113022401089670272070c46888d711b225944b080b3014a25a2059cbb512d2032c4b0896905ee2d2c11d817106e6178405940cb92c623940ac8048814b02240108adb12c625844b281c311a2235c3b780b309de1ff440887df169626ec19484bb0431022601081c312c2022446d896c813f153c5f3408992c2022401089650386235c27c8a0d005502661d6802a811325a44b2809912c202242a780e28113070c0108937126625944b08a0d0ffa02641fb867b0112234446b88db11b223244b3804911662e6c479871d051a1b3c0fa8395013e11e43e5865d03aa28ec3118b190a1619e455580a506e614c44b782bb0a3e1cc455f81e509321e4441180730d5608e43d184e1052d027e10a8a3706e50266044896713e225a2044c0890042070c46b88db119225944b080990196027c4b440cb8cf60fdc458851d1a62159414187d903c62d7a04cc0210386235c46d88c912ca258406589690042070c464808912c2236c4b3813911ca19fc3e4896511ae1ff45068933126e02641f980f708f2041c0994099820e0262065c67b07ee22c428e8d310aca0a0c0f388f2813f23244b088db12ce04e4472867f0f9208ec46888d70e021ff45068933126e1f644b7802b0a5e145404f884d07e6032a099c71f0e3a0a343608d288113258c4b28021038604cc4b088d901121f6c136413392c200840e188d912c60bdc46888db119225944b4813312ca258c3b78cc312dd04ce33d83f7116214740a6828302ca04ca0a6c14d05de07620fac9610cf625ac21b849f0836106455f821d079102664b983730d8e02620e1c1c312c225944ce41c38386259c09c88e512d2056402441c392ca25842fb81f5024e25bc4b1881112c211bc50681c3043610044af41f592c225942fb8963102211bc5a5893d0d2a086c05384010a4614a40e3cb6f0d41070e4b789631022258423787fd0d2a086c4958669016615fc65b8328837725ac1d484ad0f0100860108968836b09440d3418d888a18b45bb4115871e0e7c1c5410b925614bc345829e81631a3460e40a587ee045410880b0804325940108961100a10dc39d8bbb0d96242421989d3141a11c423d8967133a04e444685bd0a2a146c01581071665009e66189628043042c05289610042259452a899d02722ed4013417192c21ff40a784d30056129c28a87030dfa2eb2013c7fd004e23e43a981030f6a30743808a3112dd042e4b080a5004225944ce810b12ce04e45da896b024e1ff4255896112ca1bd44b787f9141a257c285410b92d602940108965024e25bc234896108f619bc4ce87fd0e6e0af43fc823b0dea17342158755075a1e2c2138c8109421be43f386f70f06) (ReplayFast.packedGroup 6 0x3c651863119862c1c5ec896913e20fdc4b18ae316f220045c5899d15e2222c6718a9f055e1d9430a8bf718ba002c47488931ada33d40e788b10a3a347460d881304e20bbc5d884b9122a0a1422f831b053e2ecc1ee86311162323468e87f30d961e741f28b8919fa084464c8891180a11a45c7855087bb33841ee8cfd01662e2464c8d091a1622443d385e5180910d623485d7035a1542056c96315c62c1c60280ac81ab093406a41ff9986258c495852f0256054c0c6844502161724628835503fe26221e8c7f30d961cec1a2841b07ea16ac10183d0886725ac2ae87f30d9629241f2804d0aa110c65c5800b11d20754345885b180a0fdc608845b07910e2e4af850a807732345c5863117b2002c20e808111d21d945238bf71126156c5bc899d19e62bc401d88030ad20c840fcca6f19fa2ec45c484b908ba2ecc0fc42df8b36022c0e5816f14ba15d42a78aae828327c44b4412392de0d7c0b7839507520e2c0ae82790c820a840a0804905be048a215cb1f043102c6107873b0fe62bfc058820f0e761fcc57f8aed0d1a2d32058c5d3016110a64b8816f1852032413c827703161bfa213c4470d2a204439d892b1396031c524894288371fcc37986bf1a4910666618963125614bc222818d06aa287a205c6870dd90f2644983c887bb24ac6068057003a033c1ea86530e790f56646800f17162de46618b0719e620045ec8c05076a2f0c3ea438191662e6c2898ac284a309444098380878f18ac5448b1085ef258c4088c87088603442b187a1043a1ea437584970b4614ac56a41f78996042a041c1490c82202400081f701062d3216bc2f705ae00aa1dacb1f064106260e5818b0312258c2818aea85fb14bc2e386950fca204435483ff07a90b6e1ca84e115610b362e386950fca20444a183d4857f12641e38988851f330c4b1862d088a06341ee8d4885030f2c11e83b50c2a20a46708c8d19de328c62e424d92e2052c0a484e1051e205206ac08b12e227c41ca80f90932012411c823311660ce439183d309c2262403380c905f2074c1aa8643073e0bf45978451059a0afc41180d50a3e093433c8bcb05b60fe414087188577171c49b8933144e258c34a844d102229fc23386a309620a343ec87c115aa0aec53d44078b8e24dc4998a2712c6113440884670d4612c414687c10d75058e6028631001e2f641fb845b17162de46798ae310023384646804911662f0c3ea889106420dc45d88c6b053e09f422f825f1b061b341bd8c99040a007460d8af1155630c40b143f78eca2e2c5bc880119e632a21f9cb8b16f233cc400863117b222445e187d487e32ec40bfc90d02fd0fb64b58747179200ac3eb41438116122c259896281fb25c447c8b63090a120c023c23f0ba22b5a007c969001e050c07e804712e2258c3a98925028a20ac4168ad512c6029c2c985f887c722c408c8aa315ad0f664b8875300410d9e3a38cbc82870d9c0a189a106560f1e0b5816d10110d861b08970821f2de41e582ef153e2004087436191f2053207ec0fd008e032a099c133053d03f60a180fd12de0d8434d414592e224940e140fd9162011c4b8851d07661d4c0a1800f124a171c01083c7151610e449b867f0d5e19e414683f507de033c0b286c708961c943db85be811b31740a28a9f04c20234486801b00ae03f40bf43d5924a184c4a543d1949215aa0d3c51d158e22c41fa81a6811b09b44868c0d011a05fa1e7c9710ba61d6c41743c98ab615a41c043c18642138c1dc42d999460b621dec88300890eee4b28961133a004c5ae896885b32a7c16c43b986e20ede13682b885b309b4606837105710b2e22e82d884f714dc1af827a85570a14165845e82ff31ac21f829f055605fa1d6ca710d0e2c621cdcbb119fa2e2425c82828013246c00442839766247c141845f07360a7c15683930d990e3e6c1839308c10e1667e840b176212e45c4845d17660a9a1c0ca6f05710de608883d086eb0abc1e8436d883a0f421b5c88707a104460888886855f0abc443435383d207b21a1c687108d0bbe53783710f3a0bba196c21106e233f425b4329901e1a420d4c21313c9026e4b38177013606a2114c22909c22532193c2230e4506d60da89628643138c307430f8c7a223c2a342a98e0a278c20a41ef98d6247c142845506360a7c1568d81153a07bc366413f866a2d3c6a1813e854f0a7c15482a683f30a7c15481f885df338460642ed819e0dcc291862685732ec425c8915050a0ae422f42d9853e0aa426f42cb86361b3415642bd92c61a5422687d3127a1d5c0538523096109b667a826c857331ac15ac29f0635073615c8749192e101a0b9c36b039a05ca088c86d02220712157c765102e172a156cd891aa90aae6c383ba8553361c190429f9b0e355214bcd631ae50a4664b88a2850b363c19342839b1e0f3a13ecd8f0eb109c669b83e284db22f41f14261889e0f8a12bcd3711e9094645e88f4849732d430242198c92231a10ac64919d508466608cea840b22544b4420393e225a2085c5c10215026604c896e811324ac04441f586be0b2a0d7c1af12c902ae0558962824b1d144b18b0715c604920d6c10d0359079e1e185bc81fb03f45d840859ade358c6b98d89010a143a0f2c67b0fee25ac21b841307e213ca0f1cc1d0a19070e4b885c71a4106d6200821a832b)))) (q (q (ReplayFast.packedGroup 6 0x2b5c2258b770f26203453840358fe6141400c8420803725ac2ae8a250fe61b2c29940198fe610bc3bb40139162147401a843d006a356c0078b8b0c622f640058801191a347401d812b173a0a1c0128ce1087235bc00d897112de18b422286950026194c0c68199075624f4298843b12d1004e551897112de04ac458851d005a004c34a896f0c5a11144b885c903320eac298843b12d1004e49e80a7031a14c42948c9116de000436086a312d2083416e835f0606212c2618315078631e418c82790032190427086810092041400981b901e5006e4b18b0701161d94157861511d2006c646800f171618c45ec82af0eca18544b7828719c204ac4008d1d19ea10dc081401b927a063467a85c118ae07fc3878c11178632745bc899d07ee224c00d8af108b6156c69981cd015a15a44868321065a22fc1bd8c6b118a0744042403b806a25c40078b8b0c622f6400588b10a3a323468e8c1b0076258c583808b0eca0abc30a88e9057a04bc1fa85ab058a30141ee824f18220c741f98c8d0bda16ac1fa8d5b12e222c428e807d1ad625a467083d10ad235b416c43f392de0f444b442bd801e2e2c3188bd900762c1c15787650c2a00d46ad837308820dcc3638025161632340078b8b0c622f64005803b160e0abc3b2861511d2258c60d80351ab622c428e8d1d1ad614bc495840f0daa099c6048ce100be0dfc2788d6d06d20d3c45d8969194623bc15e8765102e25c4646817702ea0844120824f0d66301462e8569078204e41f942bd8fa633d43ab82bd086210cc07744419ade1104458851d12121fcc39d85050dca2b843e286bc8883338467a8b07004a2c2c6468b8b001623a460d8d1d08821d945e18a4688832fdc449855b057229bc6778ca318b910f64b5855d12121fcc3658d6b0e760d144b78d25083625a41fa85ab047629242f0856a82072e2c00588e912e21d9440b82411126156c4868bc302ea05dc6b7896f180a093c0ff8569193a29bc00d8bb118d60744142845f06360ab43668b8919fa30341908a9f112232843ea810311bd10ee0ba817712de30ac09d8590887311140a9812b198614bc3fc892b0216258c1aa818d0116216c2e48c910aea262a21bc97102ee05d40d18c2b12d110ce4068982807725c4458851d198625bc01d808b086604bc1fa85ab058a0f741e88968886700d46618811089a33d44b8896f1ade2a8c6ad88b10a3a0dcc58580250d8e0a2c67082bd0ca60e0449e817702ea068c615896887bb22c428e870f158e15ac2a782f887a30d7c0bb81750d66040c2a7856a8703290c27484ca842305dc0ba8210857b306c0078b8b0c622f640058c8d1a3a30142498bc3083a020460888930ab60ae45378cef19463172145c9090e7628fc424403b92e2003c661896f089a1a5440880351ab618c45ec8c8d1a3a2e2c5828765055e185401d8ce119ea0a2c3dd87c1096202ac49e8969161600940bb817506be08440ff428b801e00d467a803b19c22e2c58282af0eca1854661896f089a1a544088d5b0c622f64458851d191a34741ee83731616009436381ff086613c457088490fa228fa108c1a30d6507fe5c5800b11d21d946b78971180a00b460883c903f3116c127870f07ed00ee2268695102222c428e89090fe61b2c39d83dd19ba212201ac8b10a3a0a2c0ff8d6f12de33d468e803502562e740128287007601944b4403b960e003c67081cf10022f0c4b489f1007500d60ff8d6f12de33d40e7800f171618c45ec800b116214744008c8d1a3a306c1018b79133a0f2c578840d0222005c30a8ca911d22fdc4498035191a003c5c5863117b2002c101899d15e204445bc83cb081a18544748801002e32a45fb8893183607fc6b7896f19ea073c458851d1a3a2044226821119c207e415e87f10ff61eec21c865712721794089843b09950af60e78801057a10dc4b442bd9836323468e8c0508b62f0c2f685690faa09c444884e306420bbc67e8bb109722454142845f06360a7c5d980b3194632620fcc811089a08446708971040626745788b79072a33d40e78631086630140fc87c1057a25a40bb8175049a30aa0fccb8b02220f2c206861510022f6400b8ca917ee323422d85ed001623a44498c1b0ad209c42268695102222c41ee8025191a347422d856903f2306c6468c0d19462a7a01ac963160e2b8c4458ce30bda001467084390ad2191c49a86571272044c13885d5006a29bc5d884b9122a0a1422f831b053e2ecc5c480e919f90a2e4b5855d12120f42032c971072a0d7c126832b066608e411982eb0e4613841e98065104614c4053428792121fcc365879a81d330346518a9e800b25c41ca88b10fe625a41af824d06560ccc11d82390466281439184e107a60dcc145828701d2001427f838088772464375443981163384007880116f20f2c2068bd9195225c43188c8d180a116c5e185ed0ad21f54138889109c60c841778cfd176212e448a828508be0c6c14f8bb3171225a4012835f049a0fd42d5832b0aca08e411983d305f110de4b8839506be0934195823b047208cc02987570e4510ce408897113f20af44b4817702ea068c61543dd87ea0ffc5288c4f0e3d084645887f30d961cec4b4835f049a0cac199823b0d3e281460341ff91621fe42198cc312c624ac2978971072a07fc1018211086a03544b44211991a) (q (ReplayFast.packedGroup 6 0xe1c1ee82f900ce0e941cf83f90b7a2b945978b50811b356c4b18bc315c62c1c6028a9d00da32340078b8b16f2267412d8af1112202b40e68219042a0ee2042c96b19be157448487f30d961cec3ce813107ca251404685230c561dfc3be8d4b0c3e07542f48084811b03dc41a8d5b19ea0f22042c201080501fe0dc81390e1e0c0452740338a46029c34a844d02f224f2009c00f1002323468e8b8b0026021449d8c05006604ac143802519c203846b7815301e6022c0e5842d011a2f0c5bc899d083a0f2c578840d12ea304408188f911621474551814f15ae251c2e885490b622e8c29f85310cfe15d4496807f02da190409d8968820733d408140f3810a147447c8153006603cc4b141538026021401980e1050e33840958025144e2e7449d8c05001e20046468d1d1716055c04581cb085a02345e18b79133a10741b683cb15e2124c206801712ea0d4c608831d0ad201540a98749160e2a8c0a789470289055e00980850066038451388f91356258c551814f128e0514091896882a735bc646832106e22ec425c8283171233d467e40e191f224ec41289210ff22d0401a89630116072c216808d0aea0d8456383ef1839023628e88db02de15d45d14035829e2d32019c085127624dc49980130066038401a808c82030d7c35940358b560fd4097803b137e05ac0c08185020210b442d8034820322c428e8ac70ad619fc2a7807f092a04ec4b4408d810a00cc47c8a27116214741b986c71a621b9442488cf105a21cc1f78ad708960232070c8f91162147441289210ff22c4c4288b4107ea16ac1ee808b0916258c4088b4d0822335a050c55d07d900ce04288f9126e24cc51388b1040600cc042893b0026080c458851d01420fd42d58ac70ad619fc2a7807f0116122c4b1881107fe086a050c00f002602140708101144e02846708cf5191a24ec6028b8b04062674578880116f20f2c2068111002e092c6088d6f1a3a0dcc0128105020500ce4b5855d0f32106c51287f30d9629243ca850503820f1401985410dd60fd4398839c820b24942654103980a0de424988930ab6258c583812515c607b45e185690e9229bc190839a8203048c4b440a192de080c458851d0fe61b2c1f2896902460d7c00c83f50b5627dc2b5823b169d006636588f90a3a0dcc2828019128e028418982f50eba0d8c61b8a490d5a16c2070c8f9127622c428e882512421fe40808b4107ea16ac1ee89690116122c4f889630ad620445a6854f089226240ea8acc810b004c68e80850256054c070808502a604ac009828712d625c40b7812712de042c21440e19ab60a1c4b58ce119ea25c40b7812712de00940858c0512e205bc093896f00fa35b40078801191a2e2c064818b131204e45bc899d07962bc45e1840d0222005c202897506a607a441483c881572dbc1598550810b021400940a987ea2fca046c5bf02ae1e22042c97102de00ec097808512e205bc01d86c711621474093896f0a5e24ac4b4808d12e205bc093896f12560e0c1ca838d085227c43ab827704f20324328802913f21794320818b031e0c1c26580490366034c19c80df1501023636a8c0904ce0dfc4e0890101920d3c45d875704ee09e40c584cb0c82258c4c48ad9086615ba042c96b121200f63f9866a807722c41b98aab07ea0b141ee808b006b122c4b186950155004e00985c7006a24940c64035802624ec08c85c711f224dc4998a271162006c49280350076356c01e8013116200d401d8d5b0b560fd460d88d71aca21440428ce1191a003c5c5863117b2002c49d8c050926171c47c8937126622c428e8d1d00fa330c4b4887d12c62c1c04588170eca0f74120824f07a2224c2f685691ada328c67a8a9f05de09c46068bb108ca33f421f8c6b053e09f422f825f1b061b340548b88810b25bc45885ab07ea249408c893b0a3a0aec04583dd07a225a201ec0cb028a25bc415803d07ea04642e388f90a3a0f8c4088695089a0b5c1ff8b430906119c61e80ab01c217c40458ac7037204e44c7893f0ffe056c198403d92d222c40428ce1191a003c5c5863117b2002c6028493160e0abc3b286151822224c4b18145019625bc2d583f50a3a20041af803d141a112c5788b770c1632a422d8cf5011a08ec4da8b4f0ad5023614680cb1ade323468e872110663604651808c807b022c2d583f5116214740158363149200f41f48ab50ae215ac3e086770272216c38f83df0092074c1d88349067a056c69340f3829e0f8a042c7f3140a1f64072802a807716ac1fa89250b8e24dc4998a2711621474101856b0a9a00ec45885ab0a3a0fd4101856b0a9a153c563867f023224ec042854f0b560fd4492893b198625bc15d896907a22392042c9630116239418080850a5e16cc2a8408592de0f444b4403b828a059441f844b16ee0a341e6871a806b004c4588a2711f2046449285c7126e24cc28e83730d8e00ec1b986c7002622c451388f9001e046460d8c8d171618c45ec800b12763014249851d100234741018b79133a0f2c578840d0222005c30a8ca91822116c44985ed006a0dcc3638925023222c446b885510e60bd418f83ef0eba29a43c44035819605146b7882b006a289c49284ca806b258c5838ae31a66138c409826d006a33841908371176212e4141837b1946326201dc6e5109221cc44b831f07de) (ReplayFast.packedGroup 6 0x2e2c3188bd90016124c016811f12e225bc5e1841d01023044449824d06be33d43748d6f002634745bc899d10020f2c578823d002e09a41a988910bda138c10c826d093201941998239046602b419c83d3042a03243408385074a12ba052c0a50e561c3a08fc96912e204cc0b7811f027226240c580c8823f047c099807d1ab634746b58ce116f2003c5c5899d15e2005c1e58801047a30140938bc306a5049e0078b8b191a2de4400899d15e230141bc8493079608f4088801704963044449805b1ada15a467a82610792049c6848d0b17061eb466682ef19462a7a0abccf5079105562458b6112c504ce6468c05001e2e2c3188bd90016124c08f8cc3160e0abc3b286151822224c4b1808b125614bc03e8d5b12e2347407085ed0266106401c885b027201fc3878c1b08460d540ba8177046604045d28d6d06fe328c3bf8a9f19ea342c1284133980a003c5c5811f19862c1c15787650c2a3044646897117b218c44b1808b01c217b4005849311262b8c03e8d5b002634745bc899d100235ac5788d3319c2138c10c832104da0dc44868bb1087e0a1422a831b015a04ca08fc96912de016c007802d1ade25bc6028971002632340aa80331786055c08f870e82ab33d44b789710c622f64007802d1ade30140098c8d1a3a2e2c4b18b070eca0abc0708615182217b40aa8039084608cc2f04155980a003c5c5863117b2002c2498b07055e1d9430a8c111126258c5e18ae31ab62de44ce880115e2021c05681cd043208541368cfd06e224345d8815482af2e2c3188bd90016124c20e80811822224c67a8d1d16f226740ab88b10a3a204422689090d960a1c39d84470516212c1b98aab135a09fc623415790020f2c5788ce1047a005c13483530bda22446ad84e3043209b448683b5078233f41b88d7f176207ba0aac2b903de35fa0a9c8b1154615341f78963156a28520a1cc1d167d05064fd8372826f1b3413e8136827728bc54484c8826f360c12f8454820725a439d86cb0fe6242409c81b912e22b644b1881115fe04dc4b886cb0272041c3808a3308da040a09bc96f0ff2343c0838968803725ac36587f31212349400d823b16ea1454604861b12d104b64b587f318721b2c484801b105a266a093c96f1ada01f415c411f8e56178208dc523145e0f1c34a8c24804f34ac03f808b004e00b2084c811021206d41c041038272017c2f0802d047208cc0d5401594fa0052070c765180a07e2043cbd917162de44ce808680b322c44b589090fe61b2c02c40c186e6033c08d40858b56277c1fe8a008027004c4b4406782aa04dc096869505d9004e009808501c21d2c6b78d5b127630140338a9d0732003c4008c8d1a3a2e2c0608013010a038447c8a2700ce04dc09688b11546040c5518013010a03843a58067119e251c12c820d015e2294022410385262b7407a81450e96234408f82588183258c583872f15c6022c0468765055e03042168bc30b3a2de44ce897519e62bc460883530e9e1d2444985ed09c610ac136817f176233d417740e181c225a2079c8b101e603d207fc8b1128e03ce52483ef045d03860098067010a03844b78a271276169c1cc88b113e218e44ce80ff010a019c00980e101e6289c551814512de0d7c467894706ee096410680af05c2012419a82330c8103fe4b1808b039613fc15f854f045e06fc1fc876c81eb078c1b140f391ae236c046850d12c62a8c4b4896f075223e4458812303ea25ac2ae86cb06c600ac4cc86d908b1038647c8a270b4e04dc09688b10a3a209429289210ff225542a380f30b4e147409b812d12aa14942a3863b11f222c44128855061e1fe410789371266289c46d808d12c620444b48b4d15aa27c42248b4309b203442f88323158e03844be40f3905e0f3c60e85e314920fbc16140e18e122e12042c06700262a744588d1d12e205bc0428d5b011a258c58280e10026169c65b40e192de049c4b587f3014e191c6a082f302720d42053c97102de25bc093896b0f3a337c6b7800f17160dd4157876510023234602802d092610b45bc8cf30496304467a83c917860d4a046cad905bd0216033897102de004c54e8399001e20046468d1d17160e3467a806d12de35bc1d48537024e0e1c3ab896b19be17dc5e1839105ca1fcc3ce814115e210742b08b790b360b7c0e280170496050c6028b05080a0d4c60889c5112615a42ad8a6f176212e448a828508be0c6c14f8bb3171233f4190874901fe03d41ae820712d101b609b812d11621494042897102de003c2d38c29019209dc13c864112d22774024859b05d626240ea818710462b2c1508809092a0da41ee806d0d5102164b5855d0fe61b2c3b983e512bd01b61fc884280cf004c458862b0a46019c49d88f90b8e2a244928a3d014e187c0ea89630896216c0458b110cca153c0a5822f07de251c2858a3902c9019e00780130b4e32dc6b78045171601b45ec800b153a22c44008c8d1a3a25c46958c05005a124c03f8b79133a0f2c578840d0222005c30a8ca91052116c042800f002625c469585a7196e00b403f8b79079610344008b8b133a2bc4088861517b2005c6548829191a3014036845b0bda002c24988931ade3474019808d0026169c65b896f1a5600b4022884112d225c41ca80f90a3a01944f8835f049a258c4ce832b066608e4119833907a6))) (q (q (ReplayFast.packedGroup 6 0xf942854003802600144b58195010e05bc009800512d625a44b7835f004e23ec39d8003011a258c5b183671546122c241823b0de62d3c23980f5183a03ec46981890cc9000e0438013000a25ac4b48027014225bc1d4816f06be1fcc0dd800307ea16ac02b872f16c6122c1ee4087800a25ac01388fb12d21cec2e38925010e04e45ba811b020e04b2043c013000a009c2e3896912de0d7c050807480b30fd42d58a5b0151009e013896f000a25ac39d80a70b9201641d48087070e024a02cc0a7002600144b5800f17162de41e58801047a221c39d87f317b218542e285c300561fac056802b12d61cec3f98909144a2a9c02c8779008a20d407b40ad802600144b5873b135a2c1c01586310f3a337c6468d1d001e356c02c8a9d19ea07fa013c00512d625a439d813916ea157414381070036040c01340a792de3014002896b0e76029c0b783a9070e021c04940a7802600144b5896912de0d7c0078b8b03ba35bc03a8b790796200411e88870c2a30443188bd9191a0dac249896b0e761e743f98cdf1a3a356c4ce89090d9614744588af11096212400b8ca908b600746928a9d02ad024e0b7800512d60ea427e87f300261b2c45882e50ac2023e3048d25011a258a043c00512d61cec0b7896f075213f45ad87f31a3a356c5128797005a2aac1ee83f5161605f40468b05014d01d64b581dd0e761fcc48486cb0f3222c41f2807512d61b2c3f9890902621e5c458851d0aba1cec11d86f3169e142c0548835008a26e203acd250fd628f40228899101e0d0a00ec96b0d961fcc48481310f2a1e5c458851d0e762514143855d047600ac5a7826300c202a433b85f1137227bc34b8074800b001400e85cf124a004c33681f1091e12343a98a72803b001400e80130b8e2912031c5c7101a0eb429a4057823a284200ec00500c6004c02b801d16c6122c216406380ae00744b1808b0859015e00e8013000a25bc02b8aa3010e2d8c241875311f214744588947047e03f41d78c1d0eba1b043708062810f00140098057003a25bc1d48087024625a2043cb6309062a8c40883b30ea623e428e88b1128e11f456b83090ba215242868a7301520dcc4b48065888624742e8854901ae14744b78b470d5a083444d878f0dce19dc2d4868912fd015e4b7801d12c6015c00983d880af072c045800507661d4c009816f08d6023429d8a1514ba15d42a7814b0c820b6c2708001078614744588153037e2ad40548c1d15d22e8c0d38373105a1b1c0b388490fce2274616401d80ae080c00285c7124a1d4c009801d16c62a8c2418a72803b301402b800f17162de41e58801047a221c30a8c11191a18c45ec8b0707ee116c2f6896315c6002c2498893000a1d4c00988f9010e2e5c2718219003a09b400780130c622c1c1fb845b191a138c4ce8af112c62b8c4008b7912de1ba46b78d1d1716328c64c8cf5042a0cb467e82ef097202cc48a8bb3053e09f422a825f1b060a5c5e1808e80af00144b78753002623e41ec8b97105620b409389630116015c09c870f02ea05dc080896880af003c00983d917b200143a988f9172e20b4415812712c6022c31889250b8e2c1c0708c8d180a2e2c15787650c2a30442f6800b0926224c6ad818d12de35bc68e80a50766138c10c826d121a015c2a78a4900ca22c428e808b0b8e153c5038a4903d61d342af82f907a225a2032c11f089613dc3f382d316ee25a4651880f14e2136c48a816280af22c428e85c7124a06346b780a91616245467a8d1d0ea623e45cb801d09c622c428e85c7124a06340548b0b1946019200ec82b0b8e24940c68057003a306c06781c901fd01961778c99176208546358cfd053e02cc09b4005800a016c4b8809300ca004c234802315b2258c551884e80471fe4234829d017606b42a5866d11622dbc62a80ab0226008c3f3898d00c230b42b985068127001402d896e804706b4089866d18aa15ec333400580ca004c0028023040601940028434804724ac2e0873d0a5e0ca42eb868b1a561fe405d8469130a00ac2a8829d19ce12ac1f485f30bde1fc408580ef0d8e229c60440058046080c318800f10022e2c5bc83cb047a2f6403280130a9619b41ed85c1012632a4345898d08f62bc44b18ae3160e222c6718c8d110e18545fb85ed001623a4449896f004633d46958971015a1ba46b78d1d05120fd4012810f04ae0014670828101d20e1206ac81305de0eda011c0650d16170400980d50046263208fc23b061503564b88d6f001e2e2c3188bd9001601946958013191a2de44ce82891002152c33683cb15e20fd411e83db022218544b18b07024a23a45718bf71116338c0878cf5191a17b444980251ab634745858c1b01aa0942087c96f0d161704222862d147627bc1d5893d0a6210ec4b440d599462a7a056c96900ae00741cb8c1b019e0c42032c11f0852047c1018065023e330c4b1892b0a5e02b406a8968815b35b4007897100ca330c5838bd90c62258c04580e1191a3014400811f17862e2c5bc8cf30faa224427182af0eca185460885ed0016124c449842b04da33d457180131a3a073c4ce83bd15e2328c21c80ad18360854196808f021e118c67e84b90d8624540f082a680cb25bc02d8064824f204414c406580ca25a2052c80112c62c1c571808680cb047c4b78971005a02946468c05001e) (ReplayFast.packedGroup 6 0xa44677805512d6268c6b7879d19be34745e183d7039a30346208bb102fe36041d184db0071008e28e896b11621fcc36580a90689001e0f08297123e0ab413e845f071e097a002c00500761a3c243802912e2000c003805b0b8225a4013835f042234ac22680c9127a04241d54007800625c40028029007625a4113804b02de00fc5ae84870d1e152c408851d0cda001c16080c9074e0e8401182fb180220f41a3833b022e065c02081130afe09bc50d849b016d008e01d800f000a152c4b7868f0552000c4b48b5d090e147401189350079008e011896e807f012c01f401592de12442a5868f128619b42e080890fca1134085801507b618a431786d5117624d43cf897c809700ec661896e8077000c014800512c600ec4b4802792e2088c04582c1044e0d7c013854b082e1c044d88d4301920d1c19d866d0a3a065c0378041074a0e7c59780be8077258c01d803f92de0014007846912e2000c56c851d011a1fe405d8023053a192c01ec4690cda152c4588289035a30cc38b80a9007a1c1c38a870d16de00dc4aa80530daa1bc43d28c2c807b06b405540158a9625bc2e0868b077a0052008c04f002100ee001896f000a00fc21a402992d60014001854b0cda25a439d802906d2069401d84171162045c2098852807725a4001802906d2089c45a896b1ad625ba014c96b0e7600144b480030cda152c0148417019a22c408b841310a500a600780050a9600ec4b7800312d200145ae80290c96008a014c96b12de35ac4b5873b000625a41138971007a05bc002804b071a31340148bb68077258c347803b001e00142a5896f082a25ac4848032802b25bc2978014806f0dcc555850080530d941ac819d001e152c0148b2f006e04ac09789430b561fbc06985a307fa114403c852b10e217fa01bc00f0a961054282803701a2186402b4037833a003c2a5802901a6114403c88710ab2190416a8001081200dc0a3858680af12f4354403d800a00f4336896b12121474061854b0006015c0038d2b0e7625a411388b10e02044c0ef8041032e02d45554057800a00f421a896e80970b1c1a6813c807f2d744b4403d80062d744b4403b8b5608da01cc833108d00ce01e896a805b036c016402f884a0272016c03f04ca012a015c67b0ec2255a00ec96b0e760792009c87f108a21f44234005800a004c4b4800312d6089c00e805b12de1fe44b881530a3a2d744b8816f019222c402d896f077a32440c589890a9e052c0a4804d00b213841b189c105fe030200ec971185209dc13c8641176d004e00289690056000c4b48227000a25ac1a0801312de14bc17d801d176d00ae001822712d60b044b8802d1162000c4b58971005e088c02f82e3005500be6ad8c051ada01f400187c70c622f6400788011a3a2e2c5ae8b79133a0f2c578840d0222005c30a88311952304422d831d19ea330c65180a519f232cc06a402d92de00b4066822306be29843808633133a26c410b83470486091c19d859109c201bc5f480c905361c640db80e70c8500ae1de80030872330c01d8963004f0f4c2c8802e803b25ac4b881fb02960524270875f07120d6c496805c800b25c400e816f000a1b2c48487f3000635ac28e88b112de2e641d4805b07d6289454789d9063e2aac01683dd07f225a41138701082e153c12281bf14ed00763188bd9000a1b2c4848d5b0fe625c46028003001e2e2c4008d6b0a3a22c44b7896906be03340b08b79133a01641e58af1081a044400b8615106232a4608845b063a007420b802d048a091c39d8811050e11341458aab06e606fc0198cce803b003c001896f019a30144b18b07014a0a44571800f000625bc066899d15e22de43e38d6f0c622f646028d1d17161e741438b0b19ea09445e181cc800b1cec001834112d2089c63d87f30a862d74002896f0d9622c41de80590689004e1268336800b089c4b881fb0682150c0248c4d12de052c0a483690a5e24ac270881504160dfa001c003003a0014009868b0b9e2634246848f12d633ea00ec003000a25ac00e823b0de625a42ae890900562614234896f0bc21cec4d58a250cda1e5c030401d92e20074002896b0d9624243f9801311621cec047401d800600144b585c1004e02ec2ae89090d9600e411d86f3005626144b48baf08d214544b7835f0ac21784459801d109100e6002896b004e000c3f989090cda036428e88b101860fd45708d2b06e5009e002896b0e76000c34585c1000a004c0138b750de6166c2a5866d131a0a7428885d512d619b43f98d0d0d8a0d12013c0030b8200140098969004e25bc1af89f100e9009e0018013000a25ac3f987e30caa014c007868b0b8214bc69586dd101a203c3bd86030d8a042c53e88bb03ba03ba005c96b0fe6157448486cb11620ef420d83e50715000e002896b00260654002896b0016000c0098182801700144b5873b0026002c0138ad902aa10b2013c00b000600144b58d6b0e761fe42ae89090a3a22c4512806d149202a4282400b800600144b589690e76330c4b1808b001604e401c841900fe108c1198cd10035002e0028cdf12d61e746468c05001e2e2c3188bd90016124c0018cc3160e0abc3b286151822224c4b1808b01c215a402a83d500ae001401340579ada01f4002896b0f3a004c68e8cf50709009e4b587f30ff2017c2ae86cb1162)) (q (ReplayFast.packedGroup 6 0x8243678afd015e2e640258946800f22c428e88f90c82001c1bb804e801b02bc5738b98801305cc11a809702de09cc53089c5022a34f456f400792c6000415b80970a9e052c32084e706ee01bc034894701ea02e42288d3109ba125a002c8f900060ddc2e986411459000e47c804680030014000866d0b9e24ec47c81f100060464247882b0061000e33685cf127620640f84001804e000c00380170a3a25a411380050ea600fc49080090b8e14bc0c68825077a29144998937001a00040f9815d0446082c483819b10ae0dcc55588bb03fa20f443f80630ad6057c1f38c0e801b001400485c7007e003c0018007004e25a400b820f1986258c490818d003e291449983bd104a23e4008808b0a5e1d4c28e822707a600b41bb800d08a21b7c0cf83550d0e026c33285750a9e2e4439c88a90a6a1bec2b18c27181d00b61e9800f0c8233444c482f9180219e45b581d503261aa200fc0110a5e248411381fb05622d4c5db814909c2007c105837e803f0d0463d8c6506ee02640428b648013001401f89210ea6009c0018007002e14744b48227001e05bc47c88250012022c008846b14ba28542a781490c8219fc0de84e103e6088c4a8820b04d6280c6348883003e20443c38213097e00da00fc057066a0a5438a81168013001400f88f9002e00fc4908027041e1d4c00180070a3a25a41138963102200b44598295103a002400f8005004e00fc412800712d2005c4b1802d116634c400188f909ea20440b78921001e083c3a9851d06ee024400684510ac603443c380eb15aa29241b1886310c2125c01784010b42087455e400980aa000c4b4803f003e258c3208227000a209460080090069015e1ac836504aa094c62c40558d9e00040ae820b04b206a452483630b5605a41df404182421302017c9630012204441288f91242083c3a9894305ee321c0ac867d1266110c36b8679159e050a016c963000a24840018227005e00144b18377005900be01781f302ba082c12c802c805f190400288250006089c1978369001200d200fc01702de001401f89210ea6000c4b48227000e07ec07c8c4d176e0d641b2814b0292138450b801f002e001c0018969044e2edc0a5814909c2001401f8921005e02c43af402f8296052427080830009007e4b1808b08d6072c0178b2f0452082c12a801e807f00143a980270006001c00b851d12d2089c160896f05620d7c5308701044618cc10b88b3068e0cec2a7864107a623e4270849500de003408a84510b8e0464492803f001a11440c487bd0b7e0bc4332403f831a00ec01f80b90cf6133c415813e807f037c06e80c5165e190c31f403b8b8e24940c689630d2a20446a786da802f005c065402d8ff22d3200bc969004e001c6028055007e000c4b4805515c6003c002896f0562009c08c851d11f2356c1af8d6f044e1f1c5c58b790796200411e8887000e0b0460281351a3a1d4c5a78145178620ac01d8975116200ac6088af1002e0d4c18e8057160e1cbc3a48291005a0c5c0208ca3196500fe0078b8b16f20f2c400823d110e02046088bd901162b8c002800312de0ac408c86310a3a356c1af8d6f0f8e0b0409a8d1d0ea605144158161116200fc45880050ea6046428e88f900ad00fe58383f708b60c742678af1005a34cc01f829100822f0c0e6402d811600b202bc9250b8e1a5456a844d10220b9c08281af05da2aac1ff856b03b6134202ac96912de009c4b18695000a000c08c85c70a3a0d7c11388b1169e1d4c2268145124a20440338d4f10562b54350405392c6171c492881102ca12140da402d805a0a8c594404f82522b5a025c14f15cd010667a881305de09b41f8403f862e327403885ab0ad606fc3b8403d80e612743b840358c8a1b0438588f90a3a00d40d886450766213433a8aab0e2a104424440278272000c1a5804912d1001e0018969000e001401e896f056225ac5518026805323ec2e389fa803b147447d84470d2a046401484c11556043420081690b4a0072013cbc9004d00f6003896b0162001201dc825082e25ba01cc5c7019e119a014c74706121b9446986a2803b0efc1b94007800625a4002800702e20074002854d0a92009e28e896b11f61574275401d92d61d1c2ae80231aca004e41580fe800f004c4b18007039625ac00189690116001447d82b113e225bc0a685d3040220944b587470ff203cc011401392c6001c0e589690a3a25ac00182270116001447d822b14ba05bc2a78575003a004c6b5896a803b25bc53088b303be104c0194013800600144b18007011608ac52e854f12d625a41138747056231344b7882503ea008a003c51d001e20044b5879d000625a411387c717162c1c157896315c600143a388fb19be301409a8bd9010218c42e389251822009c002800f12d623ec6028b8b160e0abc0408c110c622f64400879d000625a411387c712c6022c5718cdf026a347411580e116f20c74003892512d61d1c47d85c7044e2094518852f126624dc00e8341189a2d4c63d8bff0816004a00ecd6b12d5001e4b78d6f05621c045308d5b0a9e22cc00e8af11a660a446778055121a33d45378bb117862de43188bd9100225ac3ce8cdf039a303467e8b89000e231445f8ca30409009e4d181c302e206544b78b7907ee24cc49b82b106be2d3c6a1845b1ab6007418e8af11a66) (ReplayFast.packedGroup 6 0x96500020eec12440018492000400183bc8003000c495852f000225a411a8097000a25c400381d712d61cec00481b902721dbc56c830115ea24243658445045a1fcc342877f06fe0da435c801a801325a40008007000a25c411a81d712d61cec001892b001e002c39987f3001a00242e0868b0a96063453e8c9a801300044b48235000a25c400381d712d61e7466f8cf50012002c5db8c8d001e2de41e5840d1716221c0c8836b11d218c4001800d19862c1c0118bf71126156c6798bd9094635b4400892b180a007c1478bc30ad2306c3ea8a6f11220c8467e8d23097200441b788bf19463262006c00512e2001c004800112d2002c024833f046a0cac1b2800f00061ccc05182d1012e075c4b5873b125614bc0b7817b071a1a2c2a58b2f14fa01440fb807a801725a40028971000e000c000823503ae25ac39d814b029208940054009800225a411a81d712d635ac0014007801e000c4b180090002025c0028971001e000c4b186d1000e330c4b4827b12560054353818b19150026213896a800f003c4b186950006153c026894312c61a544958811018e2b540da81c6800b25a4003800513e204e4000809703720c044b48003104a1d4c2e3852f046a051456c81d713de25ac3f981070bfa17d44f6400592d2000400380970ea6000c2978235041e001400687330026075c4b588fb0fe600242a5854d14ba026434e85b306ee112c072842f03aa0c04110853b13120254367850907a60d6c3e785448027000c065400d800e00144b48001046a153c0a58149001a00264b588fb001e000c107852f000225a411a87f30c2e016445b88ab107a102c0428a7d01321a5c349825c800f003c0018963198600044b48753046a001c007800319861d4c2a782cc800f1ccc17e40038006148c315800112d208d44b7835f042e0024001800112d208d44b7835f042e025c2e38753124a001c4b1801301c60cac0a580450b360034189896b11f6005c046813b0b220df43d74017905e20d2009c00112d225bc19289690002000c00389630ea608d44b7835f042e04e40a5800d12d61fcc6b289d9085e004a004c97114c21c043b786330a1222cc2a780090826011433e867701da258c0eb896b0e761fcc48486cb113e22644ec88470bd21a5c51e4007924a171c2268066800700044b4823512de0d7c10b8003000e000c002896e800f25c453087010ede18cc28481d71166153c004896b0e761fcc02c8033119a27a43588150800b25a4000823506be085c071832b0a9e052c2398059001a185c3f9896a800700044b4823512de0d7c10b8963000a038c195854f029611cc02c801d12d225bc1af8001046a0014195854f01c6150c239805912c61a543a9801912d6000c09181050071000e49289690ea6171c4b1844d0d2a25bc4b580171022000c003401d92e20934284896b0a0a1cec01986b107f5006628282e6800f087c36d400592de25a4000832512c61a540008969046a25bc1af82170a9e04e40a5851d000e29844598005121225c42848963089a204439d8d4f0a0a0fec3c788d50dca0502002c00f17162c141578765027220045bc8cf304960dac318800112de25a411a835f042e052c003800917b232a45fb848112e2298445985090a3a153c6ad8963089a1a5467a809712d6338415b88111786353c3ea802519c60c742ad8005191a26742b48af114de119400c8c050346065c3368289007a079a00ccb0519e61f546ad89631ade25bc448832119fa348c0088c6b06de247c45f8285083e117c05e82b4800b00044b48097046a0d7c10b814b12e2142456f82cf0592298445981390a3a153c1118005064e1644320868309e203c40378d5300562a0402184570ace01ac2ba400992e205bc03b4007800e003c2a781390a3a00244b48001046a25bc53088b312c600a400e400791f2249400089690ea604e428e854f12c61a544b7835f046a35c4003802112d602a401c8505005900264b48001046a25bc53088b312c611344b580190076002400140218b8e24940c6800112d21d4c1af8235004235c44b18695004e1f6c203400792d204e44b18007000225a44b7896b002e009c001402d8dca0762013c1a10c820ddc029401197660042011cb8b16f233cc1e58801047a2f0c0f4401f97162de46798c050796200411e8bc306a5006600082b709f60c1200bc017000208d41af8217001a18dc192401792e22bdc4b140118596247c1c982aa801b139c3c640078a9e2a8c4b7835f000208d43a38007066a0b84006896f0a9e22c402c8287000208d41af82170e8e0adc091823100321904557822f00de0f82006c0af0aba008c10680130eba03ca003c8b10a3a2f24020400586760d5c19a40038002025c21683b312d61d4c11a896f06be085c4b188111546000c11a896f06be085c0b9896b012e03e411882a1066a09d40b6806f00d22b7c4e28b1708a20b241868aad054a16e4057400391f21474458832b0a9e001c02c87c30fbe1f74241800315ae251c1d485d10a1a23b4426806513e9000e000823512de12644588aa3000208d44b7835f042e25ac15b854f02960164273800304620a8419a806f05d1000e458851d11f21d4c11a896f000a000c04f8209029e1b3c0064007916226744b18aa3000220442a78059000e147447c896f013e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x420088060000080a0000000000004000804004000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x420088060000080a0000000000004000804004000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x420088060000080a0000000000004000804004000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 98, 107, 122, 173, 175, 183, 205, 206, 215, 219, 229, 234] 0x420088060000080a0000000000004000804004000000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

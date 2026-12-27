import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1b42682d) (leaf 0x141852))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd55a3246)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x109e0c264)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb5d64234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12263d272)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xe25bd24e)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3945a8a5)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11462126a)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x72064)) (.fork (leaf 0x10f18d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfe5f525e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc658523e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13e84c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c54869)) (.fork (leaf 0xf61d439833) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b627c4d893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10e615428)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023fc7d8df)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12d82a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x129e4c276)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xf21dc39867) (leaf 0x14685c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe75c7250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1be36c6b8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11a62d26e)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x1a228448889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xcdd94242)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xda19426845)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10c611266)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x102a03) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf25dd256)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb9d6c236)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x125e44274)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21d439855) (leaf 0x14585a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc5d8b3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12223c46889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x130830)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1346614c0)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1e61ec39863) (leaf 0x145683286))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xdf5b724c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c4d897) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11161b268)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7)) (.fork (leaf 0x11e23445883) (leaf 0x14c868))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfadee25c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xc2d7e23c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12de54278)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1021e43a839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea5cd252)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb1d5c2b6)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11e635270)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215422815) (leaf 0x106605262)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13a66d280)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ae0e264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf61cc2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb7d68236)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13a8c4)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e638c59873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe35bf37c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11562326a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214427811) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13365f4bc)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3946686d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x143856))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdd5b324a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xde1ac33863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x110619268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023e478881)) (.fork (leaf 0x19224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf85e925a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xc0d7a2f2)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12be50278)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23d4728b5)) (.fork (leaf 0xee1cc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x129822)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11c63126e)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16625c49883) (leaf 0x151872))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1318b2)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122814)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1386694d0)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c437851) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12589a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722844c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10d613424)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10ea1b)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf45e1258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbcd722e2)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b8c6)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ea1d439865) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11862926c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x18620c21803)) (.fork (leaf 0x14224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xcbd9031e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13666527e)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0xe618c29833) (leaf 0x146685286))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe05b9370)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c4f897)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13583a)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x5a034)) (.fork (leaf 0x19626c45883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfbdf03de)) (leaf 0x3943a8670cc1963084504a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc4581300)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12fe5827a)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x148860))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12a8a4)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x11a804)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x139842)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae2644b893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1328b4)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13b66f280)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21bc35867) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb6d66234)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x101163) (leaf 0x12363f272)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe2dbe37a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de39c578a7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e2226a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x79072)) (.fork (leaf 0x15e2444788b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfedf63ea)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc758723e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x132e5e27c)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e23b4728cd)) (.fork (leaf 0xea1cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdcdb224a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xda1ac32863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1348b8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf75e725a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbfd782ee)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13c848)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1dc39867) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11b62f26e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xba1340e80d)) (.fork (leaf 0x12e25449883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x103e003fe)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x137e684ce)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xde19c27847)) (.fork (leaf 0x1722644a889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10ce12422)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x12c8a8)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbbd702de)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126e46274)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1d439855) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da394668c5)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11762744c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x16224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x101dfc260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xcad8e240)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x134e624c2)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1e61ec39853) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb824c)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x2bf))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x111e1c268)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x4e01c)) (.fork (leaf 0x15623445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfb5ef3dc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc357f2fc)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13d8ca)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e434839) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeb5cf252)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb2d5e2ba)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11f637270)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152874))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x107607262)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd259d338)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13ae6e280)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x20230440841)) (.fork (leaf 0x110197) (leaf 0x15587a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x133836)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb8d6a236)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125643274)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13683c)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x640a813024043084)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xffdf83ee)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x120810)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x133e604be)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1e61dc39853) (leaf 0x144e82286))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12689c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x5)) (.fork (leaf 0x19226444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf95eb25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11e80c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12ce52278)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe95cb252)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb0d5a2b2)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1388c0)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xba1540e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x105e04262)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd0d9a244)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1408d0)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021c434831) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b22e44c889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10de14426)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023f4768dd)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf55e3258)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbdd742e6)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128e4a276)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1d432855) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13783e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x1a224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x102dfe3fa)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x121892)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x136e664ca)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61cc31833) (leaf 0x144858))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12781e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c4f89b)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x113e2026a)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x6604c)) (.fork (leaf 0x19a2444688b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfcdf225c)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11f80e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x130e5a27a)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xed5d3254)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb4d62234)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12163b272)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x153876))) (.fork (.fork (leaf 0xea15422815) (leaf 0x10960b264)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd45a1246)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13be70280)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1da1b42682d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd5da4246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x109e0c416)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb6565234)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x122e3e272)) (leaf 0x1f637c6d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148689510))) (.fork (.fork (leaf 0x109145) (leaf 0xe2dbe24e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17e2dc578a7)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114621440)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7506a)) (.fork (leaf 0x13e2444788b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfedf625e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc6d8623e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13e8cc)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b1360)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x134838)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x18628c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12d8aa)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12a64d276)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21dc39837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe75c738c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11ae2e26e)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x103e00260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xce595242)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x137e6827e)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c728c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x142854))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644b889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10ce12266)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12c828)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xba56d236)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1d439865) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba354668c5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11762726c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x11620c05803)) (.fork (leaf 0x14224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1308b0)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xca58d240)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x134e6227c)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023c4778e9)) (.fork (leaf 0xf61cc29833) (leaf 0x145683504))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdf5b736c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023fc4087f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11161b434)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x87)) (.fork (leaf 0x13623445883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xc357f23c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13d84a)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021e434859) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xeadce252)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb255d2b8)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ee36270)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x106e06262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd1d9c336)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13a66d4d8)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1bc35867) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1722dc1c837)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ae0e41a)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023e47b8e9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb8569236)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x124e42274)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe3dc024e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x115623444)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2402803004003004)) (.fork (leaf 0x15e27c4780f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc8589310)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x133e6027c)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23bc738af)) (.fork (leaf 0xee1cc31833) (leaf 0x144681286))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdd5b3364)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61cc35863)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x110619430)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c460881)) (.fork (leaf 0x15226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf8dea25a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc157b2f4)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c651278)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee3cc738e3)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x138840)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x105603262)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x122894)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x140850)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021c434851) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b22844c889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10de14266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x110a1f)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf4de2258)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbd5732e4)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128649276)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf21d432855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe65c5388)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c668cb)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x118e2a26c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x12222408809)) (.fork (leaf 0x16224446889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x102dfe260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x121812)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x136e6627e)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1e61cc31853) (leaf 0x146685508))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe0dba24c)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c5b897)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11361f26a)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x5b036)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfc5f13e0)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc4d82302)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13065927a)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1398c2)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xda19416825)) (.fork (leaf 0x16e27c4c897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x108e0a264)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x123896)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13b66f4dc)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 6 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10a60d418)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf61cc3583b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11b806)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13a844)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e638c69873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe35bf24e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec578ab)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2102202402803004)) (.fork (leaf 0x15e27c4888f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xff5f725e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc758730c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13365f27c)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61d439853) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdcdb2362)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1cc32863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10fe18268)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023fc60881)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf7de825a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13c8c8)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11be3026e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xda1341680d)) (.fork (leaf 0x1a625449883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x131832)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13866927e)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c437869) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa611421803) (leaf 0x12581a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644a889) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10d613266)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf3de0258)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbc5712e0)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b846)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xea1cc32855) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x10aa13) (leaf 0x117e2826c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x14620c11803)) (.fork (leaf 0x1a224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xcb58f240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x13f8ce)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1e61ec39833) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe05b924c)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e27c4b81f) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x111e1c436)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x4f01e)) (.fork (leaf 0x19623c45883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfbdf025c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc3d802fe)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12f65727a)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021e42c839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb355f2bc)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11fe38270)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e2644b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x132834)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13ae6e4da)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23a4738e5)) (.fork (leaf 0xde1ac3382f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba15426845)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1338b6)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb956b236)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x125643484)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21d439865) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17e2ec5b8b3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1368bc)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11018f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1005f93f0)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x120890)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13466127c)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de39c5786f)) (.fork (leaf 0xf61cc31833) (leaf 0x144e82502))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdedb624c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x85)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12e8ac)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x11e88c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12d653278)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb155b2b4)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11de34270)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x105e04406)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd159b244)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x139e6c280)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c64869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xea1cc2a853)) (.fork (leaf 0x17627c4d893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10e615266)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf5de4258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12964b276)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ea1d432855) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe6dc638a)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1378be)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x150870))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xcd593242)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13766727e)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61cc29833) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12789e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f636c5d89b)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2043e)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x6a054)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12f82e)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11f88e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13165b27a)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xeddd4254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb5563234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121e3c272)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10960b414)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd4da2246)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13be704de)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ab45c24f039d5a2e0a780cead17013bfe7568b7e9dfb3ab45be4ebb9d762a7a77dcebb15393be675d8a9a9def3aec54c4ef59d762a5a757ceaf15213bce7578a8e9de33abc5464eef9d5e2a2a776ceaf15113a867508a749dd73a845394ee99d4229c2773cea114dd3b967508a6c9dc73aac5094ee19d56284276fceab141d3b767558a0c9db73adc4f84eb19d62278276cceb113bd3ace75989d29d4f3acc4e84ebd93863af475389b49daf3af44d84ed5915e1a52769c8b30a153b4645984cc9d9f22bc25f4ecd915a0902765c8ad02293b2611e869311813b1e13283e49d8b10542ae85a69d87152c2a688d09d831a2440986b29d473a0c278870109d93a7606c88b69d3f2e5c34e8b989d5b2de47438b7a9d53184c30a86170c3239fc37486ed11a13a9603580669ab322f41448d5905213a865348e8514d53abe5428569150d3aee5498e8d15293ad651e80c9147d3afe75f8a4f147a28fc75a8ebf1d723aac5278ebb1406284c5128ebf14a228b451b4eb5942e23dc50c4ebb947e28f44fc88f113f53afe75f8ebb1d56285475c8a071d6a27dc75889e71d5e3a847528ea91d5a3a7c74e8d351a6625da74ece9d13093a7e74f89929d5b3ab44ce4ea99d5226aa752cea513753a8675089ca9d5f3abc4ec4ebb9d563ae475b8eb11d6628a45158a171432284c5018a0513f227ec4f989e113a63aec7538ea3136626d44d789a31be2268275dc9c3137a26fc0688eba9d7f28b451d4ebd9d7a267c74089a09d7b3a8c4d14ebb8a6622da755ca091d16282a75cceb71d6a27d275bceb71d723aac7538ea3138a271c4df89b3136a26bc4d18def13413ae675989d49d6f3ac44f14eb59d6a3acc75789d69d6b3ac44f24eb3939a3a244e74eb193b63a0c4ee4eaf9d423aac4e44ea19d4a3a844dc4ea59d523a944d44ea99d5a3aa44cd4ead9d5a3abc6998d3112e93abe74e89829d5b3a7c4c84eab9d423a9c4db4ea19d4a3a844d34ea59d523a944cc4ea99d523aac6988d2f12e53aae74e89809d533a7c4c74ea79d423a8c4d24ea19d4a3a844cb4ea59d4a3a9c6978d2d12e13a9e74e897e9d4b3a7c4c64ea39d4226547518ea51a5634a44b64ea59d3a25ea751ce9f13113a867508ea31a5a34ac4b74ea39d3a25f2750c98b1d3f22c44c34e9d915a25e274dc0091266002a74cc0091262002a74bc009125e002a74ac009125a002a749c0091246002a748c009121a002a747c00511c2001a746c00511be001a745c00511ba001a744c00511b6001a743c00111b2000a742c00111ae000a741c00111aa000a740c00111a6000a73fc8b3115e233273ec8b1115a232a73dc8af1166232273cc8ad1162231a73bc00b1156002273ac00b11520022739c00b114e0022738c8a3001539be450800a9cdb22740054e6b911a002a734c88b0015399e41d800a9ccb20e40054e63906e002a730c8350015397e419800a9cbb20c40054e5b8f76002a72cc7b90015395e35880069cab1abc0034e538d5a001a728c6ab000d393e35480069c9b1a9c0034e4b8d4a001a724c6a3000d391e35080069c8b1a7c0034e438cfa000a720c67b000538fe33c80029c7b19dc0014e3b8cea002a71cc673001538de338800a9c6b15e40034e338aee001a718c575000d38be2b980069c5b15c40034e2b8ade001a714c56d000d389e2b580069c4b15440014e238a3a001a710c51b000d387e28c80069c3b145c0034e1b8a2a001a70cc513000d385e28880069c2b143c0034e1389d6000a708c4e90005383e27380029c1b13940014e0b89c6001a704c4e1000d381e26f80069c0b13740034e0389b6001a700c4d9000d37fe26b80069bfb13540034dfb89a6001a6fcc4d1000d37de25c80029beb12dc0014df3896a000a6f8c4b3000537be25880029bdb001c25780049bd7001c25680049bd3001c25580049bcf001c25480049bcb001c25380049bc7001c25280049bc3000c25180009bbf000c25080009bbb000c24f80009bb7000c24e80009bb3000c24d80009baf000c24c80009bab12540044dd388ee00226e8c4750011373e23980089b9b11c40044dcb88de00226e4c41d0011371e20d80089b8b10640044dc3882e00226e0c35b001136fe1ac80089b7b097c0024dbb84ba00126dcc25b000936de12c80049b6b095c0024db384aa00126d8c253000936be12880049b5b093c0024dab844200026d4c21f0001369e10e80009b4b086c0004da3843200026d0c2170001367e10980089b3b08440044d9b841e00226ccc20d0011365e10580089b2b04ec0024d93827200126c8c1370009363e09a80049b1b04cc0024d8b826200126c4c12f0009361e09680049b0b04ac0024d83820e00026c0c105000135fe08180009afb04040004d7b811200126bcc087000935de04280049aeb020c0024d73810200126b8c07f000935be03e80049adb01ec0024d6b80f200126b4c0650001359e03180009acb01840004d6380be00026b0c05d0001357e02c80049abb015c0024d5b80aa00126acc0530009355e02880049aab013c0024d53804e00026a8c0250001353e0028023000d35360028021000d352e002801f000d3526002801d000d351e002801b000d35160028019000d350e0008017000535060008015000534fe0008013000534f60008011000534ee000800f000534e6000800d0005) (ReplayFast.packedGroup 6 0x1d43d888b69c7b1e4471e8fe8a0eb22f41448db3051541ce7f782730f2141c62db81951cfe41be7478e7ca0db2d7c3368b5ca0d72cc45998b23164a2c5c4858b0ea0d3181445d5067851a22f2832c8b5017623cc05c50638cd21922830c5270c91417e7f7878ea0bb22f482dc29120b323941465057847222fa82ac1270cca22ea829c85b10b22342828c8c110c2219445f8239072d413e1f1891907b541363ab875311a13cf679e88c4a09713d4824c8b50186239405f5047918208e422b8396a08b104c0a183e6a08706940d18e789d6b141429e4eab8ace167a75cc8bd1c02382436b4eb786321d6c45f4ebf91820d9c1f783969dc33a0425d4ee3917217ec4a085f69d4322e442f85550be53abe38086fd1cf53aee5f582cd17d93af63c9895f0f1d40fe81f8ebd1d763abc7758a831d423b8c7708ebf1d6e3ae47558a6514a6299c50b8a2d1d6a285c52989e9015622d275ac9f1140a3ad450c8a1714aa294c4fc89fb018e14c445b4eb5942628045088a27146e3ad45254ee19dc228845168a349dc728b47718a37149a3afc5334ebda05e2ab281fcaaf15793ace8178aaa9dd73bac7598eb1149a40fc7718a389d67298c7588a47147a28fc5308a5511f2294a758d03f145a28d2820cedf143940fe76f8ee114453b7e76f903f20823ac4759903d1d79410681889eea07f40a44ff503da07a22dc4df84cb137940f64de804d137d40ee5b58e9116d940e65d28e8f174d40de5d98fef1769405663787b318d940d681a9015118233344148ccaa06b22f46658403199940566658fdf19993df67be8cf7200e33d27bec8c11efa33dc80a8cf49efb3df44624edb9a2e3a6468c50339a3e3a6c6904ee39dc2289c77190291d72280a770cee1206640c476d5033a0522802818c9e9117227ac7a888b4a05f2a84551814f118540b60dd88baa05722ec2b386650c1940a64fc8f5713f53d7645d85670cca3d72813ce8b1cf940962fc88b8a04732c41dd8cb2a04322e443085f49c17168c7138e0b1cfd407e39188bea03b17c445c501b832e233a713c59f1c4e168a80ccb23164a18cc45c5017838622ea763c8c3081a3b1a80ac459200e2302809c4471189404645b8527201f19a429e500d9e0e39f40208f58a017052c1fb8170a013011c154500790e222e26acc8bd05223564460839f072e36ec6c88e7ca00b196c45a80370179400e46183f7028e0f72800c12703753ffe46083f106d20e5a7fec3ad075e39f27fdc097013639e27fcc37f06fa39e27fbc3eb07ea233a7fac2af056623ac3db88b69fe71b9c3788e7e9fe322fc34687a10dfe21747f44fef84f2230a7f6c8bf0e52255c3954e15916e14fc70a853c9fd73c1c1454fe98e4a22fa7f3c45706ce11327f2c7e311813da63a78f690e893f8e658881719653f863cb893f0f31396671d8e5911a13f7e1f988c29fbb04447b64fdb84f20f827ecc8c307c6246c1ee4fd791820ebc088839c9e2f3c5c1ee4fd59646074c5924f5b8e2e3d6a7e9c6b51cf53f4638a86b50f213df667a8cf71efa218c45f4fcf8c4218744684fcd8ed61d9473f4fcb95ae2bb27e4c74f12721d227e3c0dd116d3f164618373081a3eca7e1c72d117d3f062808e0f1e8d3efe4178fb49f7b230c1b98fbb881e3eca7dcc3c1119d3ede18e88ce9f6b230c1ed892507bd3b162098ec49f670f6c4614fb199be3a546704faf905a1a6446887630e9d3da670c8f689f5b0d9c2254fab996232cc40f88211cfd3ea610280de9f4f037c45b4fa59cfe1a1c3964fa38f623d1a7d0c8b711de03627cfc84f12a221527abcf570a0e22da7cecc0f18493e6e63c8e9318f53e366808f8c9f331a344604f97916e080c06c4f95923e11227c9c60f11753e461b384429f1f104c1564f799ef2342a7c6cf791a113e067c088be9f17204440788d09f13150449a85429f0f08fc34888c09f0b200c4b588069f0717042a94f75910a3dd27c0c30b12260c327b5ce1d1ed53dfe65883b119653df667a845f19ed3dee3b388d09ef3341474b8d069eef175c2ea8e7a9eeb159c3024f738e221c3c73d4f719c4239fa7b7c87510f623427b6c39b12260e727b5ce4f1cfd3da672b8e7e9ecf2c8c0e48b249ecb04a4207817c9ec71a3442e87e29e633cc445f4f618cd219327afc6810db93d7645d85d110fe18127adc7151cf53d66158891505593d5e03b850911753d5622288c49ea7099c1308e789ea301bc27a88be9e5b09b47964e498e8a39243a54f4f917622043024f4d90c221327a5c5630b3d3d2634d87449e8f1d344ac874a9e8b218443283069e8723144298965109d3d063e687cf1cf5390e7218e7b0fa21f3c3e188c51182115c2214f3f86e63cf623484409e771eb43d788d09e7311b444488ba9e5f1d547974f378f461e744684f3585b20b6c73c4f3390ee1a6440d88029e633c4c3948f2f8eb239fa796c2691cf13cae45d846900ea06ea794c5630f9e154a793c5a9128a168a792c46908d6182a78ec367070223044378f1c9e4713d445a80c31e43038c0728e7c9e3f21cc43084489e3b1a2c40987e49e371bd437c8e7a9e3322ec0e188fd037d3c5e1b687cb11813c5603a888111753c4e45f87251c9e1ca2788c2d3059e39e2787c8b5067e3c3603580ba9e170b5c16a8e789e130d3c1aa86f30f293c1e15b82bd1cf93c166938d369d5b)) (q (ReplayFast.packedGroup 6 0x3bb68178eed15893a967418d3f1e163a92817cef5205e2ad2838c5af031a41c28d6c57f0cd2148c3244f838afa1f0c74285630aaa3e0a8d5c89b0a193df644d84ce9db7226432f503586ae090a814c491022d3bae7758a43205240d452d4ef59dd63bd476d8a449f633ec47be51799f6245e280ad01522f146a66578cbea34f32b465f51a5995e32f28d1ccad197946866478ca0a33f323c64f519d98ba3a9a8cdcc3b189d466661c8c4ea32f30ec6265195987231328c9cc0f184d46466088c24a31f2f9c5fe518d97d22ff28c5cbe917fd46267738bd29d5b2d24756518796963ab28c2cb211669460e58f8b34a3032c8459b517f95ea2c2281fd03f15c93b7e81f8ae29dd73bac76f8a1e9dd7286c5194f059a1e3c12774cd0d1e093bce6878d129df73434689517da2fa2b32759d17d159540fe8be903f159d3bde77b8ab6a2fb45f47598efb1de63ba47758a80a2fb3bdc55d517b9dee2ae2782cd111e093de66818f789efb33cc7be517999e23df2844ccef211145de67690889f6333247d85015998e3ec281eccc520793b5e6618ed69d4f31ac7534ed998d23b627cdcc671f3640546394f9b9f3631fa8bacc2b22e7305c8b8cc0522df2fbc836cbd91d3f40dc5e24ee7972a3b9a777cb931ddd3bc65c88ef0a0732e3477c50379dfa40dc81c8b8b1d3e2e6a81cd039175140de81b8bb69d5b2d6c7564f0396b23c0a780cb571e0140ee5a98efe9dfb45b477e903b16a241b45b0503ba0762dba8b6cb3b22d72c9c8b4cb1122cf2bec8b2caeb22c72b54772cac11ddb40bc5584ef594b240a2817d035205e3bd47768a7b14ae3b92817d02f154940d65208edb943628ba76ec9af1db940ce4d68edc9e0b3c148198edb1a3940ce8198d249e0b3c1481a8edb1a3540d68198d229f633ec466e903519a53ec67d88ce6a07b40f466d903519a140f67d88ce49daf3b5c66c9035199d3b5e7d88ce29d4f3a9c80a8c769d4f3e6c6414ed99db2405463a4ed99f363202818d031202a31c2818cf9b18f93b9e77390311d3e2e8a818d03917613b9e81b8bbe9ddf3bbc7738e9f17413b9e81c8bae9ddf40dc5de4ef19de23bbc74f8b9e9ddf40e45d64ef1a06e2eea77ccef91de23a7c5ce4ef1a0722eaa77cd03717713ab67568ef920da2da277cd03b16ed3c0e7818ef920da2d9a77cd03b16e93c067808ef920da2d9277cd03b16e53bfe77f8ef920da2d8a77cd03b16e13bde77b8ef91dd229fc7784ef7a05e2aa2814d0291dee3bbc7738a7ca05340bc5534edd9dba40a48188ed91d4e3b5c81e51618ab222e28afc36d0f8a23028aeccd5082a335a8adc7c90aaa172486b515998c631848ac8c610682318a8acc7a5117d455e3db8355116d3ebe4158faea2ab3a140a881250211454e3349060a0af217c460886510c2415c1cf51519d0a0d940878108a29f3a0c046807500cd453644a9060a0a3217c8284fad918a115c7d6514b815206640ff848b02ae07927eec8c1075e3f728a4ce87045a0d8c1114ec19d1e3b02794ce851e513cfe79f88c4a28f16bc0c68a5514a6152483880f71169413e82788c2a28b102474a83b30586107a8a1c52b0b863a8a8a0c791127a1e6289fc8b90bf624dc2fc4fa19f423f1a7b6cf6d118144f6745808aa277112446251398882231289bc44b118944d630688baa267182445d51318bee22e2897c5f5117144b62fd88b8a257182c45d51298c0e22ea893c307117d4496743867ea2473a5441e51218fca230274bce97111d447e74786b29d333a64249511d817e22d288dc72b117d446639388be9da73d5c76951179d0e088a88ac729117d444e74987bca2231b7c45e510f8dba22f2886c3971181442e7428108a2130c1445f5107861222fa882c30b117d440e18788bea2033a4c1ae50ff9d1a15ea87ece8300cd43ee05c88b4a1f3030c45a50f7817622d287ac0bd116943ce06088b4a1e30a2445e50ef9d0200a2876c287117943ae1cf88c0a1d30e5446050e787362302872c3991181438e1ce88c0a1c33a2402d50df87c6230a86ec3dd1185436e1f088c2a1b30f7c46150d79d0a154a86ac1bd1175434e0df88baa1a33a4410a50cf838222ea866c2911179432e14788bca1930a2c45e50c787ca230a862c7e71181430e3f488c0a1831b5c45e50bf8fd6230285ec6d9117942ee74c889ea1731b6c45e50b7909e231285ac85311893a6e74d88a4a167212c46250b18be622e2857c7e1118142b642a88c4a157214446250a9909a2312853c0d7116d429606a88b6a147110c46250a18a8222da84fce8309d942762a288b6a13714f445b50878a7e22da820ce9b092d3ac61d983b5119d3ba67748eb114ba297c52a8a53145a22d407588b7147a290c5189041142e14a450c4eb19d6228f484388b5145a28c48208a17012a286284cc1ff03c9425e61e8fcd187d425632589470c9d424e13882771cf1424605380a31cf1423e3c7895b0f29417e46183e307c2225c48e905e9ec73d8c4604f6586d639e26afcd5f1aaa3d92846c0db116d422e46183e3123a0f8281ed03d13813ac67588a469efb3df467d50899efa33e2843ceb1149140c681889eca05340a44fe5085917a00d46af828aa10722fc34687ab0e49420645c84f31172185c2fb507f97d60afc5f6507d9646186c592507b987a1d6c61f50798cda1ecc29d80d6a0ef) (ReplayFast.packedGroup 6 0x355e0b78d5702e94c1e45f8e7b25ee1a047f4530582ae056473c5303a1b6240c8635301a0d62bdc58052ff8c6218b473f52fd83d2052c0b752fba1e6238c88e52f9a232254c88a52f78e061c1473d52a390ba4a8a97ac8b701264232979c8c3082605547d94f519ea222e2978c8c50ba2220485952ef89fe1d22976cfe319714bae1fb814b21ba24a486c52e985720aec46752e78d6e4b963d08790a5c7230c1fb814321b54b865eb8bf917f64b7e83f8bdf17822f2a96ed27b22b2324c4608bd7179a2f7c5fd8c0d184230d46248c591db2323464d903f192e322c7cd8c55188a30c460e8c0b25b72fd45fb907f178246c281fd15d19564a6c8d49179207a3de48bb8f8d25b13ace894894920d13b7e93f8edf1d664a4c55f4eb39d6640fa93dc8c3190a457c643527f94ee49fc53b811314f149fe460916114f145768ae88c2a4bf40cc45a5279a4f222fc92f927f1179456645a915924f622f296ccd151e0948fe91f88bea5af02440a492c2a5ab052c20683e6a5a7156c2d785a6a5a3052495f52cf86760d0c46752cd8a4a132477052cb94aa03ac52952ada55a202272ac8c1117a1a248888e55215d4b2619a832ea58f23042ab86831fc94b1629085251cf5391e7298e470e8d492692488baa587011c95f4e459c9e39143a752c19ca6391c3a752bf805643ba95ed1d1066a1e5a95dcdf11bde426a95cd0a11bf6426a861c8c1117a39fc86186891caa444295bc8b90c2a155c8124fdf90523f7c46052b5845e4ace1259116a56300bc87752af9b7a0c7c73e52ad9c962002955c44f08994aa6461814b254f0fc486e52a59b2639f2951c7bf216d4a862828610a53f0b1473e529d995646a4928929b997232ec7bf8ca3194d3bae5168eea9dbb217c45c5033a06600e476e529997ea4a5e5e58bdea52b32c44118cb2a5272b440c38ad29c6715744048e330b4d4a4664b8ca6a51f3bec77452739d56159c939528d95a216dc569528b95f22c02944c8bb0ab6169c7188f929c3722ec2ad91351c62169a810c4f12041388e7118e1b222938767e18e1d1fd14a1e8268fc2a50b09d41378e78a50701cc89e4e359c5238d47c2528195a216bc569527f970e3e1c5c4527d9e4243ca93dcc6123ae318a93ccb871d922e2270cc74f1c321d1293bcb230c5a2c9293acf2121e949ce6fe85a6a4d3184c93452718aae2054857522191761854910526f94aa294c07b80fb1cf949b686b8e7aa4d722dc10190a4a4d3186446852679842499661a8c48a4c701a487e4e0b9bce378c6ff8e0aa4c3230c1399230a4bf2e1c9138b88a4bb1034863525b809247c292cc24d222d370e6e188cea4af326c92acca91971494e75b8e7ca4a3405481e8f7922ee3bec7c68ee8a49f185c73f524d96022c5a8fad1f511853dc645b85050e9639247b890a0a49713cc39752498c2e13fc89552479d0e39ea717cfe51c5e42fa922c4bd1dc1490e45d855b0c2a44d2715ce351c5644d284ed09d1272421a920c68d1c0b42f470291109f4b22fc7988f2f09e63e9291fcf2f1cfe1a1c88d523d9186052c91dc8c307e23f6291cc3f1208948de45f868d10de3fa2918d231118548d6280909ea467131c2d18e07210d48c60a984131f6548be45d85670a0a2214834500790e6401c45f522d917e13cc902522b918247e48615083917e21bc84152298132027473c52279d9208ec45f5225917a0fdc01b90f0a44739ec90a8ee0a443157c89a521f916a00c407d90f4a43b105486c51f788ae47da7ddc1431f75486e8af9212a43303fc07e88cea42f16040a58648a42b15fc2be8e7aa427160486e5211828e39e2907ce15210e38248fc520da1922444865520b917e13c44379204a41315a42b290d4a40f2304437868d2241481645f868d2391430e46090bf21861a242ab8e7ea4071e7c3d38f8aa4031f043e18e7aa3ff1a0c89251fda00e115c85551fb9aae356c87951f99026205473f51f7a00e42a28edc26b013a476a8fad0dd1202431a7b2c3691ec947ce1159116a3e300ac04e814121dd47be32d88b501323c3a8f6c1a1033e39e28f5c8bd005e477a8f4c22f222d479e0f481f30c9d4796092910aa3c70dec1bc8e78a3c305fc0c18e7ca3bf22f411c83ff21e147760fe81e9027e0792803d00708be230278bc7bf1e2e0fbc46051db805a055487751d98a3e427a8ebc3450f5622fa8eac27b04fa39e28e9c7c70f9239ea8e8d1d10f4a0d0445f51d18f5222f28e7c7a50f4222f445a83f7006e43228e6ce3f1c822002764cec90d1e22f28e5c22f0462472645f87a11fd1471e2bf852d0c913b1e1f788c306be3b1a8e2c6e7057e22f28e1c8b521f223b487a51c187de099486d51bf992a3292818cc8918ca40c28decc4118a546ee8b78c32a373306461951b7983230b28dacbf1180d46ce81b8bdaa3632f1c5ed5039978e2f8281dd03b207146be5948b3ca2cb2ca45a1516da2c62c4a77fcafd16253bf657e8b189dcb3b94576502fa05e2b2277ccab3159145ae8178ac2a2e32acc5615175a2e645d46215173a2de45cc617516fa2de45c460d516fa0da45bc604506d9d3e41b45f94e9fa06e3a7c5ee5037a06e45ac77c8efd171d40de81b8bc8a2d745ac77f916d16a945ae8b4916b167d45a68b391691655459e8b191671629458e8b1916515fd458e772916315dd3b967768ee515b1))) (q (q (ReplayFast.packedGroup 6 0x21f49ae53399102215a82cc415081a21f440553558a5a3a142958e7b116a489c9b786850d0223049aa810d117a23041f782651e0e41646ac4edd916a3b7474293391eb6225c45c85c510fa215a913d2271f0e22f29b7c8bf220623b48834edda6ca121c44b8423086210dc21a88451dba218445c533b9b764cea76ec8bf1dba23b488388b910be230411b8d8a9dbb22fc88188b910be230411b8d8b9182051c1f8810f1eda442c6c58e7d1aae4d8c84a5339a6ca12142438897084610c421b843526722114421883f1dba4ce443088b89dbb22fc76e83f726de043c995536f828e442c2b4936704ca202420a90da9dbb22f435b879123a2440c45c885f1182043c11b814707e2442c7b68d8b1cfa355c9b19094a6db22fc9b682391dba2302995d32b11714ce644b88b90b8a1c2499c536d917e0cfc8814ec98cce41a29b3d055238d4ce643e88569f1f012c7c75335a3a21e429aec80b128a20129b2d3650b8a22e29b2c8b526ca4d7499a8485267222fc37f8e85112e108c218936725ce39ec45f87a10dfe22e4430920b09e23fa476488c0a6cf121c44b933526ca4d9c45e536b882a10343a18f84a69f22fc3d086ff10c24d3a9b4c0411f414d9e0a3935f26c642529b2d339112e043c46088bf10ba1bfc3df887d10ad4d8e32d88b8a0b71e8445a935f11793d467a888b4a6c322fc9b081470dfe3a1443090950cb622d49af88bd25ce39ec9a7d20b09e223047f48ec987e23b24886535f87ee4d7a9b0c1470f4222d445e803707ee05bc45c865b0b8a42529adc5c510c2215a9aed339117e225c218843726ba4d6c9b08d811afe4d3a9b0c6b51fde22fc42e86851bb6377c8e986ff26c21ad445e8fef117e217434286ff07ee042c82d5361a2164d1c45d811b117a22fc42e86ff07ee416a9a3c5d110fe215a82dc8bd117e1d6c7e188b523a2416c9a3535b8d0a376c6ef91d30dfe1a6c892535f806e05ba9aed339117e108c9ae87cd11824ce445f86ff084610c49af86b51c7e22f41f7810f1d7e438c6da934f1b1615a46c08e7d26963a2420a83a1100e200440f8821107e39fc3b68fc326b622d29afd339117e1bfc34d9124a6bb23040879354a6b747449acc0331fd54d3e2188437028e442a9a3d3471fd722f41328feaa66b4ce445f852d0a563d0444b933511714d563408ec91d7e22f29a5c6b5238222f299ace850b8a2184990534180823f1a9a4d1d11fd14d4643090b0a67f3a2473f4e299c52169282dcdb51b72416a99cce85112e108c2188437086a4ce499f9351082a0f541e99349264a14b429588b51cf64d042968e850a5639ec99293351afa1ad49a586b50d3645729a5d10d1f0e3d049a95335a66a442a9a0c8bd067e4d049a588bca6834d5c8e99341081a21f48e6856926a94d0634d9124a6934d441ea933f090e225c2118431086e4d2445c90950cb64d049a75357917a230411c8d58a6ab4cd488553538d36449293ec85f10ad4d262e288b8a6a34cfc99c8487112e108c218843726a20f649a4532d8f8e47fa86ac8bb219e23bc86a5349a69214bc29388b5116e22e499a910b265a4d0488690e311c60bac6da8d8b24f94d2699a88b90b8a442c9a49094a6a3051c86d534fa66a442a9a6c8bd067e48929a5d2271ab2489c3429126a3ff1ad48ff53419b0235f49a053499b0235f445c865b2683355c0ba8d8726814cfe44b933ea68f00cc73e5345a3a21e8489353439cf63d0434d86b522494d066be8e7d1b6a36f499690e4a67f0fc4460932d11714cd645c85c526694cf60f7930aa65b217c2e2870910fa1efc42b5339912e4ce499683f1118222e442f87bf10fa1c2442b533b855e0acc7fa88eb211e149c45b5339912e108c218932d05e222e499a910d10be1efc43e870910ad4cde33291c6a66b043c460885f0e124cce3df933190fa215a997c8b50cb600c487a532d8b8a22e2995c85f11814ca632d81709adb3a746b690a4a64f044c8b088c0a64b14b47ad5323812a14a445b532190fa3dcc42b4e53a22238147298e7ea63f148491a4d73a1ee35cc87a531d95a22b4c0c681951cf93d1642f8f450472230298dc8bd04720fbc878531982de36340b8531781ce03a446753159b7a39f27c8c8c508ae3e4277aceeb1dea4b2c51e50318cda19948674ee5917a43b448c90ca9ec3149c7b0529d8ca224fc329515da3a647fa928d25122ba4a72928c8c122ba32ac8d492ed24a140ce93f8abf116a40cc5168aaf1dc946768ae9250a2b345648ce527ba4f645648184ed7a2ba3b5a7cdd1591f3545ee93f917aa07749e481d5037a4fe49e492f903717c13bc693c8ef0a2d349fc92f916916853bbe93c8eeea31349e48c44ef7a4fe3bda817d25f24fe40ba8bed27f22f945be92f927924fe45bc6164e9fa4fe49e492f8e9ea367497c93f9279236545b693f925f22d9459e93f925f22cd45ce92f927924fe45ca836d25f24fe49e48368c06a2d7497c93f916aa627497c93f916916794c4693f925f1dc93bb693f925f1dd93bd693f925f1de93bae93f925f1dd5458e93f925f22c62c628bfcedf22fd46ee93f927924be46ea80ad15d20293ec68ae8fb0a2f345748bc503da2ba40f28d0d27b2341467e93d919e9db3456476c4ea7a2b2317c753530fa4f6322a986d27b19193e1e7648f87117d4c2e45a80e5006243e2984c1272215) (ReplayFast.packedGroup 6 0x3bc6991864aa61b2fac5f6907f0dde22f28acd15926193a9e753930ca33f3a9c8cf4f019e023bc28d0d17d15c14c3698691a09dcf4c3464e4eef9dde49e47738bd4a7df3bbc5e8530f9dde2f3a7cdcf9b261d3b6662d8ed8a7db07cc45a53c39bca4f0a8f1cd4123c53e164a88f84a507353494150f3916a039499590f2a2bb377c8ae531f8de613c498f53db8dfe4f6a9b6d00726d94b0e04792c2a5d74bac46152b586c64ad27ddcfbb118547662e184f123b147068e088c29d4b34e475253cd84e24f329d6c04527594de61bc9378a7d71c2c98f532d8e2a4cb299fc3c5267d4be697c88bea5a3026c9685303a606230a9f4c5c309ee13bc8ec520da41a22f2763cec711853b569138ed49df345ec77c53b78b7a4eda759ceb3117542b643e90aca7cf22dc7e388f5214d4f9643090aaa7c7220485553e186ea0ddc73c53df8b8a42a29eec8c51ff2428a9edc89526b54f667fc9116a7af1a349eac86f0e5d4f4e34688bca547231437b887d25454f464618f2d279f0fbc86e53cd86ea4aca9e5cc591db14f0e9e188c0a793012487753c788023a628f1d1e325654f168f48e78a78747e42ab9120a78322ec0fe8125202d4efe409869910094ef69568e7ea777381c6fd85a8a7730dbc1b88e78a76f13c49bd53b5869e0cba9d9c0a1014a39e2991d32311694ec645b908d11d23f1a9d7d159233d4eb60478141257d4eae9cb9399119d4ea677693111f964a4c55f53a787ee4ba4990539ba73641ec45f4d8b8e1a39e46d087b11b1643c29d2c8b7211a23ac7d34ecda44e3b329d1cc4527434c3c62a8f9aa73b4e74324539f84ca4e148394f97916e012c7cb539d8b9e173473d539b987a0c7c61f52ed9a9a352c93788b4a5b323046488c97195646a480a8f7925b23e348bb92ed20794e665f582cb17d94e5e5f682c717d546f68de927aa72b1c343c7539191860fdc9c853938c9a192c336894f21a53f4e35b8fd2a723160486d538f994e324c64b538da256250c8995007a00e22e29c5c145029239e297dd2fb116936e66dc8e7ca71322ec586907d270f2c5c5964ef5916a28b477a5257a61a495a9c2c7a111794e0e460885f217d4e067ea8f67119d4a0e79092829eeb3dd445d537f9176140c2e98f4ea6fb1c1c3858e7aa6f71c2c281909ea6f30b549bbc22b04c24aca9a7c1591a7209b4016934ea6d7225473d8f770a5619229b1c52726c141ae599906b161a2c5a7e8c7a10dfe4b9c7e88e7aa6c31c243d8908e9f133e2445b505ba2ae1c2484752e58dfe4b929a7ce791ff643ba7dcccb11966408c7dc4e6996464bfc592516183d205c2990c8bd20ce243c86453319e824cc29bac8bd07de3faa9aac18f0326233a995c08d011e39e29b2d3651182043c2188487116a4cac9b2889726aa14ac296937511820fbc82388bf1e824c8443088b8a67f0f0c73e881f267d4dd62e288b89dbb0cf44675355a6aa171445c5355a6aa043c4605355a12a4d5445c536d90c24db29b2c4350846225c9b28edd116a4dd49955085a0ea42129bac96726ea1c2443e88570b8a22e2842d0851cf9362e8e887949f33312465c8d8798b232a476c9325a61a326a990ce8526414d5632d814726bd4cae45a8edd26ca12142438897084610d445e932b26aa4c946c38f991b16458408788b910be3f9473188270e1222e442f908f10ae39a49a74d8b821e23026c3c8bd1b0e4d542188423090a121c44b932b1dba10dc6c588bd0e12416a6c5c8c107e2438c1e18d8b26c222e29a7d0950cae3cea85dc659104e42ea82dd3252656416c42f88b8a0b7225c43e8856a64b1efc21b84310846121c44b932b26aa361c9928e850d6e39ec82d88c107e244348718db71172362c9a7505b8f7e043c4605325a6aa121444b88470f221e8499288bf26aa10d42188423090e225c9b288b526563b7421b87d326e2362a992c7bf1181361e9aa84350862108c2428487112e4d9445a932b086e1c5435a8fd10f4222fc9b792271b0e1f1c46093711b154d562958e850a5a39ec35a84350862108c9b29355264a1f346c3c69b22494cae2e288b89f0b3f443c886b71eed41561a59100a6eb21749b64edd916a3b749ba8435086e10c42118487090a225c9b28edd20aa3e1445e8849108e051c885932b212a22e4847856907e2196c6ab81751b0e39f49b8905b25ce1e447a08fef26c64dac86d53758f7e23029b9c52d0a5639ea9b8c8bf046e4dba995c52d0a563d0282cd0a511e6429a7c2c10f0f7e23026c0c8c122c242ba7ccd22726de043c7cc4f878e6e1cba82acedd20aa043c3df88c0a0ab121c24290550a5a3b744248847112e108c2188437266e46b445d88b704ca3e1c2b48d8126ce046c78387bf11823afc11a83ef0472470473e88bf082a00cc02092e71f0a3fac34e91d120b13e1e0a3910aa0b33c241585055828e3b742438897084610c421b8f41221615a44248847108214ac82a82650f7e230475f83ef0472489c86d88bf082a3e149b18e0d0e7244629b1d1431171415688590550c9e4d8c9af4edd886a4d947428edd264a14b42958e7b0862108c9aa869b224a41647f786b5117a3e1c6bf83f721b53e1e76e852d1d0a14ac73d84350862108c9b29355264a22d434d91250d6a22f47c38435086e10c42119365112e4cac2e8888110ae4db49ad88b8a65722ec0a393089f0f)) (q (ReplayFast.packedGroup 6 0x3cdc7e154d39182204c85f5211829a4842a68d1b1299f46bc81d5375917a39f40199374a99b230411c845721d5532ea5b931d25da4ea2a64cb23039a2c92a63c1d115ee2c945809386a98b22d4036833f25f5530e0ff814b03d2024424381e4a9831a649ae8e571f9152fea5b88b7147e4b2c77654bd8e9225843a354bba8c24362892ce7b26fa4492a5ccfef24613bd677a94b7942e4c8c50c54b596062c5ca3454b38f423abc8a054b1a61e2f8aa57c45706ce3e444839136a95b249c80954ab8b82170c73d501f917e407c4af9118a953230c24394a0a94f230c1b384872479529645f87a11f85528e3b9939ea943052ca4fc3f721b1527698b9219210d526e79787350e764ae2a4cc80712b22022a4bc14d028e3cd2917c8bb0cde48baa4ac039006e443aa3fc8b501ca51faa49cd5d28fd52462e29094a91f3c045968b40a91b4e8464b4f03821e4432881d1271aee440a8a8c12722a13e6e8be8f9b24fe49e492f917518ad3c068be8f009d5b45f48c28b1d1d5a2cc48c48b45231e3c0c7ce930f232a2f8c9d78bf923463034a04919ca07745f481d548ba2fa3c0a8c3d17d230d52268be8eac9d3f45f474f51b3a2fa46ca836d17d20d949d645a931924e9521e45f88611fd152167a8909f0b9622e2a41cca31dce32a492891a9192e46746498fe31971520622a8e98a8ff22d401891c2a2b715848ad547d8afa454aa3dc8c306e6436a99cc709267151e6461835f28ef0fc486d5475918a218437b90b6a4af104c7da519197962f94a39918b181a46446109195186a4ebc62491a32796495c8ce547397ca4b827a6c8c50dfe3d32935c8b7009649aaa38c8c5112a1c24859546f806e4bf2945cb3120d641f4945515fa2be230a79ccf3908d2200a97fd2ff117151b62ae85ab0b4d386e46183f702964372a32d46512ce518a944c8bb251224ec70d546ba4ee22e2a34cb2f15ee3bfaa33c8c307ee484aa32c71d0e3642baa31c71d0e363f92a30c3f91fbe22f2a2fc80112ce200aa2ec3a31945516e3d8945aa51f45f46518efd165a2d047808bcb17be2fd46058c1d186231149d08ee7195246a477f91af207646c48da91b7237a3264653928e9b4b19bc78fc5670c214a3e65d903d1f623de49478f8d21123b5c8dfccb5196e3f8c64991be9b5732c46598821285d369e5f58bed1d764a7a7f8c85d266540867438d431a7a3cd43869021117a0b5445f87a11f0a22547f8885d26653fc67438d431a7a3cd43869021117a0b5445f87a11f0a22547f888c3084e10d46d08da71b5623047ff83f1264e484c45c84f11e524dcc7e8525d9186497447f8fc49fe30b5445f8d431a7a3cd481088bd0f42230c2168427087e10d43868da11b4e36ac7438ff111823ffc1f89327242622e444a8f851e3e44547949373211e36947e84f859f0a17549b9545ba58a39ec35b8796a8b34c9c88654579bce37ac91f54559ea244baa29d1d10f424892810c8b510fa4084216843f086a350c69e8f350e1a0b5445f8da11b4e36ac74388b91e3e230c45f83f7218e0a8444a93db20ba1f3c9b98fd125ca13c436191c89b4b1cdc84f5021884e0b5445f8da120423692a28c0b3016a43c2a27c40d075551362798f30a8973cbc9fb84ff1e8d362e4608ebf07de510a810c8c310fa40843df93db1171408646081111d7d510e6c890ea9b4b36946d394431e0e0abc158902122ae230c6a18d3d1e6a1c3416a8da11b4e3a1c6c583c9116a22fc82e88951eee423c295933110c222e26c5c8c3086a369c6d583f721b95126280909aa7a322547bb9332a043230c21a8da71b5640848ab88c31a8634f479a870d05aa36846d383c927a222d2810c3f721b94f4645f905d0f421adc7f054439186109c16a88bf1b42510c4608ebf27a2218445c53d1886a36ac46183ef1a82350c9e884351b56369c8639213085a10fc6a18d3d1e6a1c3416a88bf1b423a1c45a9021086a36aca225021912a408429692e720ba0a7ca2388bb2892350c69e8f350e1a0b5445f92e71b4e350401b8d8aa89322dc0718073214e19b432485c51171511e2e89420a04322547bb933122a6377429588b726d6508433688bb00e6434c45c81d1264e4082a22c8c307ee052c7ec5443a886171445c54438e1a0b5445f885d112a4ccaa20c895268d4d8e44a9362a87f01cc9d2543d856623ac157543b8cae198c328543997d63fcc5f65437868e3b72a1ac56521ad50ce8038457216945f65a793ed169946868d0917d28622b1a8bed17d15bd50c65688ad3120a2afaa17ccb1267e32caa16d1d324d950ae85789671fc950a62a4854f1cfd509e19a9334a84b141495c5423865e0ce419888cea84319942c086489e1b22d473c92291e19507e1239116a83b22f41f7822d21e1506e35b9244a4bb0dcc92e54198ca21e0c3295417829a4b0aa0ac8b5067e00dc8325413a6563a92a08c5c71171503e28f85231cf550360c28181119d502e3a2895d0e8d50266108cb9186a32a462493cb2649501e5578ef915b62b749498abf22e1501645f87a52229500e3408eaf224950069918f5b0f1d4ffe3878f48a7fb4e849fdd07b18893dee3af8f7aa7f3132c02688b6a7ef3cbc73f86990e9d4fd638487b10f1d4986461848b24c146064348e96a30b46148c08b23164a2c6c587890b16194fce460885f1fc94fc63d086ff0f35) (q (ReplayFast.packedGroup 6 0x2f0c833959717ae2cb48c78b471f3a522c8ca930f275e2f8c8d18bf9233a44c4a045169a2d23c02ae5c4571e16540aa03cef5280e541455794b5165a52dc9c08a5501e2294aa9cd53928ad54865918b2520325482ae4d3cb24ab328c4608c911fc64952ae3ce7f1e5e1a1c39755c59f963bf2ae1cde92a65570657b9312ab7f13242cf5089a07a4222adec5011f1156ee34c868b223d56e645d88850a0a19bcadbc5671d65499e8989267279556d63fe87f91d6556ce0ba88e302e556c6a039504aa132fdca8455af8f4a43c2ac2d5a1165946be81d9313235e56149c055ad9e0e0a4aa63cfcb1d1e531c98e4f8d94aa03b452951479f96451c569533594aa294c99a926ea1133ec476b8f7921123bcc7c68f04a1db22f401b8347080243b2872c8c121d623ec87255aba00e115c7f455a787fa114cad355a984060792ad3c33903e23a626e1c8c101ce03a46e18f20ab4b01b473e554b94a603bcaa555a39d1a369aad0d07d161d451e5579146ab1f563c81d5027996232cc7d583c50786409aacfce8f285156765918b25039a546aa70c13d29c1566e10290a4ab333d5c8a15589961e2cb4a3495891cd1565e5918b2503a2073478355958bd617b488a50618cce4182ac9cee7195156460f381e4ab1f558c8d7558daaa6459a873d0e7124e43a2ac5cbc3117a2f5c83f9536ab134a347e54dc38222370a99fc821267d561e5ef9576ab0b295407f8a52ab074c8c0f18648a9cf4c3ca7351479f9652dc8a38ad0ab030624467557f968a522aabecee725b155ee56d9504a1db43b48785579a0e22b4aabbcbf52a11458601b9160aaeb0b0488053359d1a50a2876c29721d93b0e76191f8aa5f54bc99a90f0aae745c47e55571a2ae0c947f051418f424502ab7d30f1e02539aab6c039006e42f276ec8bd25d23b726d4cda907053b7676e9548aa8f551c6595565a7963114ab2556b8abe20542ab861521fd55a69d793cb24a93e668ca9131275e30848d18c351f31559e7e58b02aacb4e84a4155639f963bfaab0cbeb17da4c3437588d0aabf42247c654d1a9a246d2aaec2851781556e5e68bdeaab32fd4a848c1caaaf2fac1628beca5b74b6ca84551590ba5452aaac4c70b414ef693993bcaaa72b44569931d1d1654427cccf99233955465a08f00aa9f3f2c5818b16aa9b22f401a82bd20cd552e07888ceaa93552445e5299a5325422aa4d0cd11ce432a9dece33277949568d1932524aa4672aa3c3c3078a39f2a70c19f29c155167439372aa874c8c2938fa1116e3c84a289318aa83450c278873725f1506e262941a9dc7195c771553fa51a459aa9ece7b23b314048ec50638cd2418c4a5864ca36746cc83691b52a7741fc5e05539926e3e92a9bd1b1236954d63409352aa67378c79784fd1f4554c63ac92f8aa5f22f419b90f0a0b3416445b53df918a21849ef552d8cda167aa95cf211f4154a646282d1295d549e59194e31649548e34c95229d3719ac74d55258ac2435aa91c81f1005548631488d0a5df1d64977551f90ee2342a8ec2e305f6540a94ccbd7117a2f0c83f9298aa37538c73e4ff18dee3fc2a8ccaaf296d4b6e5eb8bcd17be4b6aa8bc7b51d3553be08d94eeaa2b1a347f45513898e39faa88c5af0b6e39fa714ce311c51543e3d8879aaa1b2c8c5964dfb9bf6381c2d14e2390c222e2789cf131c4639faa85c4c71e954aae23192aaa2eb206440e88d0a7cf4fe49f3527fa4b239e292fc81f1cfd49e69398e7ea4f718042fe8800a37f328c65391bea2ef45dc7c653a988224ba28c8c8c5089e118c89d54e9889e114c46754cba00e21bc88654dfa9be532aa73d4e729d24642a41d4e929054a3ea7494e7251d52dea6f94b727513e6ea7394df296e3e6a8bed4e7296e537c8be927b24f2497c93f917518a53ab6a7394e91d594b66a7492d8a4a353a4928503fa9d240fa96ed4e929ce4b72819d4b729be40ca8ced4e9233946d6a7391b4a06f537ca5b917d206d45a6a5b94df22d1464ea7391929f3b539c7ce502fa96e40ba8b7d4e7296e537c8be916e9d3f52dca6f8e9ea36752dca6f91b2a2db52dca6f916ca2cf52dca6f9166a2e7539ca6f94b722fa45ca8b5d4b722d54c4ea5b94df26254c46a5b94df26213bb6a5b8eec9dd752dc7754fcba9be3f2a8b1d4df296e458a8bfd4df22fd3b7ea6f8edf15ea2c2a8ddd4e729be52dc8be91ba9ef353a47bc4f8da9d23e32a84d4e71815541ea6f8af2aa0b537c5785131a9ce3032771cee32261540e4629137120e428aa80c2a11f4153fe2ae8815293153f6a08819d2129493e30a924ea8b3043c8855131a26244fc80394589b97046c8854dc3a1ce370c8868dcb21cd53ee45e8337244941b6a6f94e7296e2f5c83653fda9d232448dc8c4b27964c949fe92d8a9f33a4446753f38aaa4fcaa7bc4c3248953d677f9165a2ca3c026aec0371ab936e6462885f27bd357608783ff02dd35e66bc8d5d1b7153ce34694a4a9e30474a77c10b221553b645e83ff21d953ae46286ff27c953a667e888719fd539e600870d1805539658e906aa3ef115c462900723ee25ac85554e38c36074445d54e1821e4792a6fcae728222ba2a6ec8c307ee47d2980c8bb161e2c6c98054db918a12141688f90a38b2fac8e28beca95b2314a569138a9b3475c45e548d988a5232a6bc0351fd553569928ca89e6f) (ReplayFast.packedGroup 6 0x2c6c82e8dc5244a0cf49c08b312afe4c3c5eb8be317f2541c76f91851de6463c7ce8413157e2b1c649907b0f62465c45b8a3f275e4b2c77591712a0a40cca5a8eff2aa2533cafe4dc39b8622e42e288971fe157d67f88f850d6a1a6c8ae4dc39186121444b8dc30f4222e4afa87910f2a4b9c35a8f831cf613c48a1873727ad57d6296852b24023e0c9b986b52a694b4e5e095f8a9a33124af68c349b8733ac6e188b51186121c59c9603155e3bdc6ea847907a60f1c82e8dc5117622f4912833d27024d346098037090a514c6608c5107aa225c209829f05420adc55f9543158e1e545168ef522e2541445e907f17ae2f0c5578ef723422c1c980957f261e2f8c5fc9507161e3b7c8c18ef3231e3e747f18ca320f61ec48cb88b7147e4b2ca5b94b52aa22f2c5ef9577183a30dc62493cb22b2468c80a8f791e0a45dc81e8cb919523b9c9d08c45185230c26e1c40d1185580e4618487090a10541e988972c06174471188b9116a514c20694410f9e1f349b987910ace4cdcb025083a1f243d48e18f51210558262959373242a456a791c7bf2881580e4618413112e230c2428487117216ec1e988b528a6580c20a8567266e3c8c6ea88c307a60f541e383cf08f23304b019609116a149c45b8dc328a6105420392c32bca33ac4428487167222d42428527116e4b2c51f9033155e28b477a8ef9157e45c4a8288b915ee2c0477e95852aa214ac99185670cca16ec4608ca318a211e444b8c2929a24fb40f7929d242a1a0435a869b0f32200c97792d32c0243941e0933f119e01b4afa52d3992641ec77b91a1160a3bd477c91712a0a2c0458e906b2afe4fbc76f9185230e2f5c5f1918b25c244c48ca93af20fa304ca5292dd0eaa1cdca67861122ce4a3492754d1890e2ce45578ef723422bdc5828a2d1dea3be455f91712a0a2c0458e906b2afe22d42428527116e4b2c51f903311723bf4ac2955127de3b7c8c2918717ae2f8c8c592e1226241ec991907d192623046288479112e30a48ca93af29a212146288c9320f6121c59c8aaf1dee468457b8b05145a3bd477c8abf22e254145808b1d20d655fc45a8527116e4b2c51f903311723bf4ac2955127de3b7c8c2918717ae2f8c8c592e1226230a48ca93af0a564c8c83e85bb1182225c01b8d5d26be05c499392d30c72485489f8e870d02185473c8f0f1826529496e8f2f2a7e533a969c8850ace199445c85bb253a49cc2d392d30cae19642dc8f2f28963cec77186191d2e2074a668fa4a9a32f045e58bdf2aae57b461a8c4927964c9481f8ca9192e46a49d09015188a3de46188f05183a307c8bb8c13207a580465c90e519662084a68947f204d3c8eae987910afa5812afac33b25f55796af288c0a9a32afc6f1928d2872459ca685557957e2abcabb95f9238a555cafa4dc3917222f401b905d0a4e22dc991829f05420adc6e195431f8e3d5cadb56099186121c44b88b90b76121499b96031f06159c1e988b528a61054b048f23090e225c2dd93371f0614ac9b992010d6a54d2791d6050f2158264618897090a121c45c85bb266e580c7c1856707a622d4a298415078e0f5482e934d053e0a84b0488bd116a417415b80371f0619942dd886f2646149c9b99543116e1a147f48f2328a23f1c7ab8f74ac1358143c85607a1fe39fab02c885276e473473d4f23a6323c8ab01c40d1185580645a82fb0606114498b92faabff30dc62455fd98524b72afdcad103222b4aafcd0392a122f5c8d855f79d0a4dcaafad55322ce533a771c7af0f5a22e493485bb10d624dc7718f3aa98f0684a6354a58f425294af9c937223557c60399058a8d3062486854c7917608147955589961e22ecac494c728d155e6abc8ad0a0332c8c59290190c523ceaaf7cad12a222b4a8c9c55721fd3bbe7fd88b4a69f4a0498e928d1d1656eaa09cd3f1a82504aa01c6b51bc2500a69ecd3d1a764d3a8c3d1871ddd5226a448eeea313461c8c44ef3a91246227bccf791de53bee7bc8efaa26344c48c955eda262308aa83d131184146868d09506a9172d1ca45550595ba54129e8c70927a1572eae588c4aa2b545445f4da9a2be36a2a61c19d298552bea5788c4a943528446154579bda515aa32d46511814f0e6f493c2a3c734f48f1505b869e416a941cd4b250545766ed915cabd74fb432e55e99fde1ae2a70c37129c1569e23d95a69d974c9c7654ed1a7f23b4281dc03101ca060c01f90e0ab83570481d55e7877a0efc7905565983a30dc62491b92ac93da67b48cb0a1cf439c4604f6999661fb44108f68abcb039c07493171b8653a41de90e4aa5722ec2e785030cca3dd2ab7cb0f260252d45a28b41291655ba9b4c8b701ca4da289bc66328d94a1645b834f012623140d0819f120e3cd49428e79226e1e8488b90071f4a0a941228e8d2a55578e45b834f012606840cf92851cf2445c15282451b863e82af0c4c7210d49162629244ab3f2954529959f24dd577e0fc93a4a2eb45d46594ec99176141476455dd910a159495055db848a445aaecd3ed03d2192a989d3132075551eaa38cb0abaf206465955d596725542adbc8bb110a1994adb50cf8cca16ec32a4d6fa05a35bc8674e9b91063a6aae9c6650b761922ae8cb2d22c95616ac294b4ab9f30a461855bb9e5e47e4add8e7eab9b3ddc7f84f019bde167aa04c8bd20fe))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc3d084152c62457ca7f96231f4958c6437922d24161a34a5287a12c62155c2aa8fa51fa6587cb138e7b11fe484cb07941aac5f21bc3d0868d2c4e58bc2aa8fd2ac671e848ec87b11fa63f82b11cf831fa6587cb079622ac631e8491b920b0d1a5294437962f11fe484c7c18fd32c3e3f84b078e7b0e6649147d2855d0e6a517ab17cfd924765184a3253f1a2ae4fc2b16d3ef17c5499e5fc92669d733ae4af055a3ab4650e2afac7a1112a57d2b15c1a1229d512e20688c29d57230c20a88b91d5610344614eab917616ec3328eab248654aca25562983e25202921c8bb0ab6185492156279fb248eca3083f724e2394a925c759249549b690a926c9f2724ec7c95625a40247fc73d5091a1224ed2b11d215283639ea791c85d1e4558862b392730b4e501c73f561f8f8254d2a97cf2f0e721ceca9755c9a75e5722b0ecbd7179a57e45ef8bc120fe55dab0dce7b240215547f25619a08607a40f256179dfa5612b0acf5120c950269f681e91b89537645e88c304ca5372a97c55d28bd537646188b529f622e420684131f0622f41fb94dd28a63f8401b84151b8641ec3d8960f2a5e2254755934d182622f483f8bd7155e3bdc8d08edf157e2b1c51f8eeb22e254145839185178622dca618b391de6463c7ce92cb29f63144660903316062c74835957f15ee4c3c77e8be32b0a2fe4aa8950717965022b09d3191cf950268cb960a9d5722ecadb88850ace1d0ca2f560f8a5a14ac9b992012a871a149a954fb917a09aca7d544b910a19942b3944b28be49ccb08c69b24293ba62b392aca9bb537445c85c5112a3fc277dcefb1dd153765578ef723423b7c77a8ef91186104c55f91712a0a2c1c8c294dd125222e47c18fef2c2222f41fb88b520ba0a8414f83d1006e0adcaa1934d182653ec6288ceb1fc60d9c6488ca319822f0c20a8dc320f6583c2b38eab0afe5812b07cb0f26024624b078b1718525022b08c8b9118653744948f831176159c20a952b110a473490a84131d55583e57b8b00aa7f4fe495f54dd917253742e288951fe1582644a96092ba553766e188c3117a3fbc70d88b929ba54fc7c1907b16722f0c5578ef723423b7c57b8b05230a3bcc55f8ac707ee484c6608415116a53ec9a68ef518a2304c8b8950516022c74835957f261e3aac5878b172b1255445e58be528e6462c8989507232e582ab06c55d1005582e6758bd720fe2f7cabb8c1d186e31249e58ea729064e846228c2918613aae3328567110a3aac8e68df526e658126e2c5bb0cca194aa9fc40d1185514634c945ea5bb225429387b10f2a514c45a550d912a217499c5589ab12543281fc1ef2385490e7c9893b248546369c49550a8532954a148a52a80f16ac2d688d09bab2f04a9b55a983d204fcad450199dd645c2961cbf92a0d580e61491b6abfb295490c8a529dc73b647534dc3955e230c24383c71b860f3c7718a2d1dea3be44608423221a043c872945d117217147118435112e1214afe88b50f423bdc8d08edf15ee2c148c28c932c062c3c59c8cc118a20f541e9907b26c62f5c45b8a3f297e103420992cb2586541455f9033260221f4a5a957f10ae55448c387cf0f9a4fbc9b98be30f221e54a488fd123164b843d786570cb23a0c2789143226247f473c87371852445c3979195048a1b0c34393af1782554c5e593132bf246c4af691b5186a307c6248c312796311499293a11952325c8d48ca7253640f47d88f791e0a557c76b8cb5237e32cc8de8819203245ba771c8c3090a57f43d088971dc62abc77b88c308262afc563840d1946101c6758487079e0f1c6e195fd116a468476f8af7160a4614b018b0f11762ce4660847907aa0f4c6ea95e5280e2abc77b91a111860f3c1e38dc315ee2c14b018413157e2b1c44b8485090e22d45168527297e54149808edf230a2ce4abf9187161e4b2c51f94b7296a55449f788bb1baa11e420395e5264654045f5918d1dfe0f4c2068ca319d6324c6608c5120f62f5c81f8c93006e0a4c19f833d18264e047ce94cf179a51cc5f29507232e4ebc61492dca07f2f8c5e092e1179644c45ef95772bda465c9d78c29207d501e77a91712a0a4c04abf918715ee2abc77b8ac7090e225c24292e711721e843c886b5145a3bd48b8950516022c5ca5590950cb2195c9f68bd70f2a4b2c59c8c5108f241ec3d887af147e501caa893ef17c6462c970913123fa30a49708af7155e28b4a5b8eff17ae324c8ca93af28a200dca9f833f067a304c9c08dc4aa7f4c6487d82931e0e565c036953ea8a32f045e58bdf2aee57b481f4ee3916e149c3d88794a3fb1e844608bed261a558435e904d10d621dca52872f23fa178c872881d1d2d54fea678c1325b940fe55794b71dfe324c4608c3518924f2c992903f1952325c8d493a1202a31147bc8c311e0a307460f9177182646d481e8457236232e487294cf262632cc5918b25251a207c97f5501853e54026e2d4cf25b957f646183cf078e370c46096031176121423c83d507a6375444b88b528a657f46758423086a4394886810f20ba36ec6e288bd006e0a7c150829b2a86445c3ca87b1116e57949958fa0abfb230c2438b392c062c3c1e38dc31baa11e41e988b520ba22ec45e8037090a514c6608c5107aa225c14f82a1056e550c3ca934d182622f483f8bc3155e3bdc8d08af7160a) (ReplayFast.packedGroup 6 0xfc457b8b05157e2b1c72d92812af62c0458e906b1bd237947d58dc3081a330465195c720f61e8476f91851172324c5eb891b1fb2529c9098b392afe461ca118aaf1dee4684a2588c106ce0fc457b8b05157e2b1c72d92812af62c0458e906b1dbe46146e1840d294e2ce4abf9187082a246c909913717ae37a46f28fab0aba22e493b8cc11946571c83d8c930a4e19a48ec90632b7e3b1444a8893112216b47188ceb295e413460994a50d0252ac73d8ef52bba45c45878fcb162e3bfcac29165299e4fbcb0e8bcd17c63074a39918b2262541c8cb8c371892467c8d1919d197232a49928ed9188a30a46185423916e28fca118eeb18a245c47e58efd2b0a55449f78be323164b8489894f7112a21f49ed92870f9e1f3435b936b1fa64dcc3368e8322863c24af254f799d652bc6099507232e4ebc8d1919d197232a499293cb189230a461a4e5b916a370ca25840d118210541b383f11172571ca9794a71672246c9098bd7198241ec3d08aaf1dee2afc56391a11dbe2bdc58291851926396c62894f7116e28fc9658eeb22e254145808b1d20d655fc8c3931f0b7617145878c29295e2c5c6098fa52a62562494694392aa2463c9f78f9d17c646545fc93af2a0e37545169312a63f2abc77b91a1289623041b383f115ee2c1455f8ac71b86105445c95c72a5e103448d92131cb653dc51f8eeb22e254145808b1d20d63b7c8c294a7167255fc8c388b7259631445eb8cc120f61e84649931f289623041b383f115ee2abc77b8abf158e370c20a88b92b8e54bc206891b2426396ca7b8a3f1dd645c4a828b01116e4b2c62894a716723f646608c9322ae1ebcab286b70efe1e04ae990950c9228b48198b0f0cb2195c3368efd2b0a47f4aa89541295e4cc474195e52285550677b91a1160a2afc5638eeb22e254145808b1d20d63b7c8c2957f230e2f5c8c793ef17c62fe4898907b0f42304c7d29507251a465c98993af1baa5504998556591820d9ca97921329ee28fc62887a1250e52bc77b91a1160a2afc5638eeb22e254145808b1d20d63b7c8c28b392afe461c9098bd720f61e846498c131f4a54c494694391f96463c77e95851f3a55449f78be317f2541c8cb93af1baa55943328b0f145a4c4aab2d28d16722afc9398b0f2ac94c7e7f086b72bc652bc6098fa52a624c7c55f87a11f4a4a3459c841525ea19945878a2d26254c7e94694391f96463c77e95851f3a55449f78bcd28e6541c8cb93af1ba9578e44a93310a561e5297ad28d157e49cc5878a2d262557969088f57222e0a9482c5565945a4c4a6ead61d179a2f5c675960b1baa5592943c89510fa4f6c3c887cf0f9a4dcaa7bc7a12c664d8c33494af1e96131c7d24e5b91820d9c1f888b92b8e54bc48d9213294e3f643d08e5b0b82252c2e185c51fa652bc7d294230a4e19a47b084c729ee3c9c4498891295616c42da8681250d396e460836707e2105445c95c72a5e246c90994a71fb21e8472d88c12b4e246c208840707e20d9c8ab87870f0a1ec490b88b70cda024caf292f51f4201d415291172421396e72d80931c0a0d3c96483371f4a578c8a9878d0f42149c98f8669098e53dc7058f271e96380c7af8e7a9cb722dc2938669229a52bc9198fa4a84722dcaf1c34f11820fc41b395a70822101caf28093029a246caf18fa125560a94a11911703f2484403a92f4ab8f230445c88bb0b76221481595c70bca396aae3c8c106ce0fc445c88bb0b764aec3328885205656dc27f87a1082a246c72d92130bc649ccae34e67833e454272dc5bb0cca0fc41b3891b294e484c328893f1b8954be80388612a054aee45d86650b76490aaa5d54b14a9587e4379530ab434594ad09168ac1f522c8c354498cd215f490a940f2891537690890dcaa6313cca9856319c3a394c7e14eab988a3b62ad4c0912b51512e46184131172512c6e188c3116a3aacb1894dd082a246cb07833505a2381445b86690a4e3e0c43787a10d1a492c3d891d91fa6587c3cd92151cf62254449889128364b3426495bf2a5247e495d8e27210e3c9ca9795bb1cfe396c71d8e6727ae1b3436794d31caa23443fb85e72301583e46188b92896370c45a8eab2c6253743d092371ea23e0c9058fd310de48b434694a512361054b0f960f242a39ec740941b1f4a47e4a7f855d22be1efcb178147292e56fc45b92852272453c93f8f389c0b024c9da55bf8cd256fab18c8b91d5622d4a6e88c3123658c47028f832c6a58cc45b4e05ac62370c46194dd116a3aaca2588b915ee246c2088407157e38140a681471e1657d47c196332a06547422a88b708a24c5c17b83032c024cac88b829b054a0a8c1229101119e07bc0fc906520b200c40af80732c4e39f2702cbd70d1a1e84437924b20f62abc77b91a11dbe2c148c28c5119822b1c91d8fd9192251841fb9271178250e4afa8f832c6633aca8e88b7147e530c7758b3922e23bcca82918f16022c74835957f261e2f8c5fc91311c0a1d54af78fcb1dfa56146149551232a2f2c9d78bdf24aa55dca6893ca9c0b3e0cb1988b70d1a21bc93887a124964f5c7a884f11fa6587c7f0960f1c0a55b48888791242a39fc8fc906511221b9472a93ed0bce1774a0c86632c463ceab1ac37f06fa505c9958ff9034201d47525627838a4342b11c877230158c66e188c329ba512c45c920b1236)) (q (ReplayFast.packedGroup 6 0x4652b1bc3e905764172b11c6231cfd394669f8d431ca1534619b8f351c093dc695c8f709ca30dfc7285627828647840be5601a82e39e2a8ec6f32bc958d637987b12a6149fe37988670eae53ca8a7c46706a64102aa1c7c12a854e167f78265270a3f82a91d5230e91490692088bca50b02c407052ef910a4bba7a6c8c50b8a22547a6562f918a171472ac8612899534e8438e151d854f8e46285d127c54f9646285c527c93d7e0a194789c071bcc9254e0b838e4ba2aa0c1c525d147f69148337065d3fc62e28ff0aacb149ca9e8e411d794c7e29593b6a8ef050ca3b55e58f62149c84754af9fa6394aaf9cfa51e5e57caa9ecf1b2a79515e45d820528ad57c645b82992be23c1aa11c6610ca144060749100a267330481e5129a25244cc4a788baa85f14147978699110a1d426eaccc124a948fe6d68db3055d542e28087449d87203c4088ec2a93f050ca4f553390de586a78fc2ff05ce428aa2bc8bb08d204a481655318f423f4c3cb556f9b5a36cc7fa563396024e1caa8504587ee41127ccc6671d694bd67a09352a5531e847e99570a87f22dc071943eab5f36b46d982aaaa1b17448e9950c9ca3104c9798e511f65575eaeb8cb09ca3054473c51db8092476aa7bc367218d585e57b8b012c2e22e2a26d0ab12d642a2778c1e31de1439e596948a9dbb4854ae95267a64a2f8c93350ed806e0cdc87a54dfa2ca522ca7355c79186104cae354eb918a2254a75519d882a230aa80c8b5145a52fa96ecbf922614ab6a67907d117142f645c916d20fa533a9e9d3d32179385e1b3923aab8f1bccae350699176159c9399069226a385c9565409916a19949f69409127e1942a23cda71d1650e2756cb0127113c1678288c2a04f14143a54e2b9e5e16d482655c79176230cae388c5112a17444408e2321554ab640492ad1c5639fab05cbdf2ab13c161358e1aa28f22dc51e91469ef33de4782528f8826571aaa6d0432b51396e7a09440aa473d5c82c55c7916a512c64995c7028e0534a918f3518a241ec6148f0b1826396c5e18aaf1dee468476f88c106ce0fc457b8b05230a052c59c8ef317ae22f483f918f1f3a46549d7840d19460f5caa6928f1b86484c6608abf158e22e420a905d2b2e0adcb058b39155e3bdc55f8ac723422c1476f86650b7649cc77a902722e254145808ead19d6388c44a944728824cdc2958f40ac172c3c58d8b312afe4c3c5f18bf92a0e30d462493cb264a32a48d4960b084e408496e8d8b242222dc7908d692a01582e675960b233a2f2c65c9551204e2cb49468b172af62c02947d5c7028e0534a918f0b182630a479a8c511cb62f0c5578ef723423b7ca2588c107e22bdc582918502962ce47798dc307ae41ec66088bd157e2b1c45c8c9311762c3483e8b1b1dea2cc48b8957f2a0a4c3c58093892aa22f2ca398be52a0e462c61a8f9d233631249d793cb116a28b482e8bd7081a41fc15b928f2b723f2c51f94deaa4722d472d8bc3155e3bdc8d08edf289623041b383f115ee2c148c295c702962ce47798bd7117a41fc8c7840d1946104420395231b860f5c909907b19822afc56388b9082a324ca7d9225269a41748768c510f4a304c14d95971f3a445c9088e8303424aac76e95fb2af62c0458e906b2afe4c3c5f18bf92a0e465c9d78c29186a31249e590e72a5e41ec33285bb24e65134a7b8895266e4cc2873cb0f251e3f2c77a9170a89b32c46598fab10425132a91d5c71b860f5ca2588c106ce0fc49098e5b117a22e420a88bb2576199420695b724e622142b384ff1e5e39fc34c95231006439487394cd1ca2401c0b195af1f85571ea2588c106ce0fc46e18fd89cb72abc77b8abf158e468476f944b11820d9c1f88af7160a461445c8c931b8641ec72d95c71bca37a49408fab2af62c0458e906b255223041b383f1064e525c86e52a998a22f5c206891b1946484c66090dd255205340a392f516723c2c675957f182630a48c38f9918262ce420a840d226e328c6288ef7157e2b1c940957b20f61e8429396330f6219a483185c11fc23b1444988910b5a38c482695dd1dea52948b886c31f9655ba7ccca3f1dd645c47e58efd2b0a55449f78be323164b847ce8f98ab8f396c6e1944b2b8e23041b383f115ee22e420a8c93081a246c66090dd255205340a3949716723c2c97a88b519d630a46098c512426328c5eb907b0f422abc77b8abf158e468476f8b05230a54c449b94cb28ae056c568957b16022c74835957f230e3c7c3d095332a1648fa78fc8b7147e4b2c77591711f963bf4ac2955127de2f8c8c592e11f3a541c8ca8c35275e31249e59325290632a49d091a9188a30c460e961d1e3e378c6ea4f1f9cfe39a4a678eff161e19942dd861709fe3c7aa98cc1318a2328c5eb907b0f423bdc55f8ac723423b7c58291851f4a54c4946950b287255ec45b8a3f16024b2c7758b1d20d645c4abf8fcb230e3bf48c795851f3a55448ca93ef275e2f8c9709507186a31249e59325195246a46ea556f978255ba78fc8851e3d4bd6a4b87a1204221f49ed928724221f3c7418fd29bab4a3455f8eeb22e23f2c77b8ac72af62c0477e95852aa22f5c8d08b05163a41acabf93ef17c64b84a83943919d6375497a8665161e3bfca67919d16462c9465c81d1285d542eb1986692a15396e45a8aaf1dee4684a2588c106ce) (q (ReplayFast.packedGroup 6 0x3c5403a8745117638fc9b985610cca3d3a943d413117e2184998530b91820fc42428435084610dc23c84811256225c9858527116e22d4a099287117d35ae86a81cd11754d562428527116e22d421184371256225c7f783cd04ca3f8445e9355090a3fbc13b83cd0a4e22dc295852d1d4610d42118479090224ac44b930b1cf24d946b58073117654347815355a6aa14ac29685c51d0a4dcc781915d0e8259829aad09328264a1c45f4f039e062302985c527116e22d429593230a5a17140388f151ac24a1c45f936f224e0cecb3090e5221a36f46e78d911cfa00c4985804126aa07bc4678dc71e424382b30c85f23a6215ab35c8c1021e3afab2dcf1528254ace03592faacd33c5487e503f916a023c01588cf262e40fa6acd1031ab13a8e21a8423085210dc24384790902121449588971d4622e4b3485c51a863a1c6a0909325664964aed965b2cda3ffc87293271b2259ac2969660acd739f474485c52cda43944608709117e59ac8589361269a22d2858c8b7116a4dbc9a6908f0d6e1ebc3d68791284e1e9c8938f511e42010485888411fe2206499f90530cae189c89650b18f5a1ebc43e912f216238dc8e390791eae52f43b48fcd11a220ac71a566ba63a21f438485c5117e314484a88b5145a4fb4557936f269a579484788b7147e52fc8ab8fcb2cd6458ca958abf040a4784209804b1f1e589c82c8dc1023e06b47ab8e7d1e424344a5e82c91f6d458e5578ef7234228b477a95b1160e2c0c58e906b1dbe461459c957f230e22d496585c5212a195c32c8c2917ae30548b195852aa24fbc5f1918b25c23e74a838c35233652143328cc10f5e1eb48ba8ca31852305451688b5259622ec58795c12c3a30746188c4b27963a9c8d1936f27da21f43848bd7117e36fc9c78f57282a427ca5e8bc10bde178c3b4951b15ee2c94ab08c9322fa45bc9928c47237d52162e290950cb21ebc32b87ad22ea22d4965936f155e4fb4516887d0e12328c6148bd7182a22fc59c8649242a3304a958fc9161e36fcae08f572c3a521484f94bd183a50542f785e30ed230c45e0951b15ee2c94ab08c4b192645f48b793cb275e4c9462391a3237d48262099476acdb217ca8d566b8b8a39ec7a093310bda49b28dfcca9274246fa7e4c5030ace4dec6e9c5e30c2136fe3d787ad22ea22d4965936f27da28b43848ca317ae305445f8b0f2b82587460e8c3118964f2c75391a31b7e374c9c79127282a0cec5e091b11f9246d48db8c4727423b9c65491bf237a30fc3b488d11d2a4e0457b917c9b7f4b2c587936f1946305459190d303f236fc6518c15117e0cecb358b2315ee46cab35d1b7188e4e847738ca9237e46f461f831d0ed259ac4674dbfa24e521457b8737236630fc6df4fc99b4e07149d5538f8e12328ca428af70e6e30fc62293a11dce32a465c91bf207a46f47d891b71ef246ccaaf8b251dae179465a951b271d36fe8db8c45237a4e84ac991beacd73a54468565b9a82350c84992b310fa1c2492c85c5117e596c8818d6b23a259ac18d8dbf063e1d3c7e487490f5e1eb445b88b5269a59b438485c51d0e140c904852d26e63d04998885f2111482643e87090b8a1e44a4386b71fa63d0499892091002201472f9052acdb22ec86981f90cda3fdc46791c7080e59843c892171fb559862e28e8726e614ac3e79660acd74dbc45a566991723a8c45f8897045e230442f85c52a35599e94181c7039e233aa8dc709266559967ef90daa90f195c330864e9fe321f49ae4f85a42a454a751c8b91d463e1411688c1112e3fc2731c6630cd64132a31cfe91f8617aca318e6322413cde8268f36abc7171484a93ed26313e1645e84850dfe225c7438ea3244e57d4460822f0dfe1e847c295e3117221f43d086ff26b64a1ca4387cf0f025992af1d08f0a5a578c43088b8a76f104ca3b4ea384e221f424286ff1d0e10d42118429086e24ac44b8ea3125610d488b88971d0e4edc7f888b8a76f0fdc43e84850dfe108c243892b112e362c45c88b50b8a4d6ca2980370f9e4a1c9b987950f624edc14e829b2722192433686652be222ea9dbd0672cca1b0c149833f290d3a8e45e87a11f0a57d4af288b911823ffc45b886126b64a1caed811111f64c9c3e786b7116a4dcc7e895e31e4213c475193b7225e3d5c94790db242e19b483c90d30082546ab32c4f11fa1598e20792e2acc33e0c844d26d264e3ffa936c56324d946fe6518c99194e46fc65d9088ac7b58f4462565f912e2254a814ea9a7da5052a71d4e32505386e46184871c3558feb1f86e31d51597645a806d067603d487d5107916a0cfc6b9528b96024c0458e928a9ad735ac6b89106acb735ec6ba9106acb34fb4a0881d50c95595e77a917b158e55ec58191632b0a22e2b2ac3351c09594e2e1909eaca316047d9564f87d64362933d30f24ce32a2887cfef221d56868b395a0ac9b2c3c9895175a2ea32c2acdc8b700ea566ab25c23723c1592645b8a3f259645aab23c8c306be103c86f56458556246c158520b917e1c0490550278f62409aa38c8c510fa51c2b21c87f09f6184296ac3f725a9590690883f707cd396e4308e5aac7f49a43728ea8ac7b11a47aa529f859a4a7aa87c6f32a1d58ee1db83bd262d510ea21910ca86b3d04a1a4daf9b5e0aa2877c08f21dd3dc63d88f709e471bfc79156399f3a) (ReplayFast.packedGroup 6 0x30fc9cd9252a01f22dc2648523201d355e6ab92a4a1d70bc417a90eaa62b0e34088838b26de440c98a4e4f917e0cd40359126a83f089ca0f4e479c8e393c85c532187ee4c82b05d60b2abd500679081cb262d4d26326894b0c914bc684d80eb0a8d45861fb9160a7c7231444a870927c625a497851c58b8a42de42f90b6a7b34f6473c561d80d658aa76bc24b22913bc644b90c6aabf30dc8cd93af234640547bc9177207a32e46549325279646a6ae78c4aa687050c86c54739186518486e5151a00e217ca814dcfa1263f126bec7610ed22342a2dcddb1bae3764a2d53658d064d4a7a1c8c50b7e21fc7a15115881a092c1544f4fa0f63052794c5d51e51578e112941ea097595caa8527d8b8a49f2835c205287d559646082391b154dae3d88f48a6a34d4445c5525aa4a4cdc332936aa6ab4d5445c54d7917a0fdc6a28d4729ad35b69859152a20b01b48824ea380da4bea9aad355244e121c2e28ea3086a108c2148437167212146288479090224ac44b88b51ada2afc5168ef522f646845638edf1852559445b8a3f2c924b2ca829519160e2c0c8c28b1d20d655fc8c3904b117e3054af185691e9e3a8c035806d22293d3e7a785c52cd93d3e4608c9307e208e411b88bd17824c3c7a792112c023a149b28d7d273621f48718dcf22a201cc65194730e12171499b8665036650fc99190951f924d0aa39cb0f296a55445e5947317ca541c8c58c351f3a466c62493af27964c9465491a92abe19b44a3943f21a63bc46bd93ed220a02bc0b7555f8e1228b42e28b3918a2471c5578d890a56425484786590cae1eb43d78cc117ae45d45ef8cb9207a3ec47bc955f1dae32d46538c97274231146188c1d2aee58748e293489b9f22dc07188bd244e171445d93370cca56cc759913526fe37247ab861b1fa644f41758dcf06264bec4679323280207bc6cb8191212a416c3d687af02de429c32c963f00724fe493490b91cba1682af1d04b117e225c4958485090e4d54ab288b7116a17147518435086e578c908960128b259b44605349aaa657026c4c70926853d3ea09962b1eae22ec3328f4eabc701aca09962b1eae3d72825c897090a121c9aa9565116a3a8c214843710c21c2491385c510fa59b49ed88c10f9e1f349b9904b07e222dc91385c5006e08e411a95e32422485ca10808d0cda22ec03a93a5205a434c6c48f20a09722f43d08fd11f0f423c8a184f11f0d578e2e2909527da21846ae95e326563c84825934924e955962e293630f6251f48d688bd10fa59b44608239117e55949ed5115a6ca58026b6cd6d116a4d542438ea3084610dc2428479090224ac44b87090826050c91385c52cda23041f891150e12149c82f5115916e44542e2966d11820fc420981431d0a4b8c384908f1fb614b429592f526e54b8e45e826525c544569959115082609949715115917a3f6c7f091d10f4222fc11b9115290e580288ad32b00961714b3688c110fa1c242098143222a4ec442b8f571d3a4d2c9a953b1a6564ec407485c52cda23041f8887d222a3c849ed8111117e438ca0983b9077e40faa43c06b2826032c97d503fa07e39e26b6c413028622d49aa9227090e171475184371256225c8ab87090f6222dc02595af10fa59b446083f11ada225c24385c52cda23041f887b10f5e1eb43849157028622d49aa9227086a108c23c848112563a149b294e1021e22eca4387cd24124dcc9cf9073117e4744036910506260c6ca0695b2a90f21f445b804b0e12104c2e2944127b622fc0368fdb26a64dcca43942720a6441474a8d7106260c6ca5190589adb4cac88a93db10ae22fc7ed93531d3a3d5ca099601a126580274ec8b70b8a3a7433682051d6644ac45d85650bca4dcc3274e9d916e3a746b68f5d1e42047cb135115916e012c38488412412424c741959b26624cdc45d54a383f6233a6c8c41304ca4b8a9aac485112e4d546c888bf294622d26c8c48526aa474475184350846225c45a94a3224e440c0359365212639e4384934d282e579445b54a38dfe514ca519384a6ab1c2444b93550b8a59b2985c58121b54d56242889726aa1e5498588971256121c24293550f2241cc46088b5084643941f8910d1b223c0c3ca85c51d4610d421b84790902445421b84351d4624ac21188c107e23c0c99594171cf2498c74190e5221a364424385c508f2120444b8f1520ee358445d87af0f5a521c720885727b6414c45f936f224e3a5419d8dbd1b9e39f499e88cea22b505c9958e791d06504c87e9115117e3d444308e3d1f0944569318e8322ae1714a0990fd117e3d444309115251e48141f88e4121b622ec90b93690cda39f4b1d93a4a40b1cd442b530b8f6222da720ce411db9498e0389262a6ab3a8c211892b0a4e22d445b9355282e4c2c73c9669116a149c45b9355282e3a8c9858e7926ca3a2c7429373242214ac29685c5112e474cb3092051d421a1442f83f107ee518445e9383258e3f4c8ae8e4b2cb53a86495928f21b5481624288bf269a3f4c8ae87411fc159a646083f11e05596e9208e7ea6174d5429388b7116a14ac991852d0b8a10d42148437112e4c2c42f96612cb63c54b3488bf24c63d447f492050d0a22f49b983f70aaa3a8482e912f0c723c1ca1685690bfe35aa985c527116e22d4295852d0b8a10dc44b930b250e1e0429388b71eae)))) (q (q (ReplayFast.packedGroup 6 0x423c32186451122224c9f5946d1d8a38b471885ad155e0fd4b5894651e8d3ce677a917b23423b7c2098abf2b622c1c8c2840d0f8620542ae88b70cd237a46f695ef194610442038ceb118a46743d88a3d18a251ac94a9695117e30547ca888708c63ce46148e430c861914448889328da3b14adf8e310b5a2abc9be920107ea45c428095fd1f961d2c3088d7d161e4c0461e916d296a4624a6f4e43916e1ec4af293950e16390c39e900ead633bd48bd91a11dbe56c4583918522e23f2c58194e5231233ac46288bf182a3e5444384630e961844afe8c291afa2c3c61e916d296a537ab57d363288a22f2a85c70b2a154a8633392a0ad5b23142348f94abb7089caed56ab9f664674a7f504188224102b4fd69f11714e3e73d8fd3271d5aa661e8315187d5a9e2ce8597293141062339040a1970adc86556a597ae369c8c756a38e7a4d72b4fd69f118542fe85f894121895a863c989610f215a7eb4f85c5118a0dfc1be8ffb11695a7e45a809b012e230cb4ecff92d37457ca38569995ee5682b4bd46107ee48ac45e509da13a22da777cd7d187d5a4eb4988c306d20dac7774e69a992567a837d4c920de39a2b4ac7a10de63f82b49c1e324795a4607b806d21f55a3e45e833f006e477ab46c8bf08b60c6c884568b9e8242b2b44c2292bb545a6a5b8af71dfe3bd4ad89617117245948b495271cd23a3c98e53cfa79e230a6e5c10d1b955a1e8ce963aad0b0994a33507195a62b445918b252a4e18c48384e099c2a421c7048e7ead0722d49f6803721ed4d5eb3c94cea637230498d88bd07de00b40369356acf3549cb3c50cb8466432ab40cc1d2b4655da7eecfdd254a59fe6a68ea2a73b19949ce567d9a9a353c1328f0704921034a1e52b1829a09b495854ad910e21f4a56567ba44e53eaa7bc8c307de53dab3cd07d1cd222ec74494c91cf959de34c875d0e9d5836410960c9ac31bb42da8d60aceb230c8499230ace750440ce922eace302b40559126acdf230c8498fb2a6d71414442936a9cbf22dc28287b10cce149c85050898e1242b2af3d5e7262d46fe0ce8ead91722bdc7564e9983da3a62a62c8b501c653128b7d0971d12494a9a1d0bf28c24d0a6dcd1d31b7145f6a308fd8aa37221c4408f94a71f4df4854528991763dd427f88850ace4a249398e7f23f21a644064dbf9e8251c2834c8bb110a41a2a7ac8bb161a41f4a7a5485866a3a8a952cfdd25494b8613e93ac9abf060c01f80e50062357c870558586fe3cd27dbce791eca51627ffc8c1045e3ffa868c8bd07ee00dc83a4dc1917a1e849e94eb7846e3adc8845163918609cc92e4e35918a115c1b0963ca16744647a890f6ab93324461b919b235257229abcf6526ad42b643e90ad129a42ca7a2c33f1e8941e69d09603ac06311a71bd15f0f7e48f4460533fa47623027f8c485216309cca164dc78b8a22e271fd34911714a1e3c787992646474475152a5918239f47fe92a4a5e7230c13b92f29ad7230c207837321bd50b61689654a25f0814025817c9d4722d47908ea31cf947ae45e826d23d54fc6088817f2b654f4627784f7213d57360cf81a121255016a02922721e1392e6f58de9259650a445b55f586ce2304afa82730dee392c35a95cd06ce230442e93d0ab9b1bdc13986b71c970d9c460868d22be392c44a93532b99392e21d843d06fe0df49148e4b06ce23049aa915f27e2475c19a95151ea243f442e8895288214b445d90770f35392e1bf837d245210ec9aa86f727e20dfc1be8e791d020d9c46091d7066a54548af88b91f0613c4a9a8e7aa7e30cbc9f88527069e22da9f8d2e5065e22549f852f59cf61324911555fa65622d26eccdd92abd595e8d08aaf1ded3b3e45a80391d9d3cde79b88bea8c7518c45f55a1ab4222e2936cdd924d9534613194d0abe30a74af855f3abe622faafac6ff2be9586eb0d88c0a2d345a4988d3112cad50d66ec9434a0974c4482553b7a76e230a6efcddf25e95126a2488b6a8072314168848522714b9644a92e4acc7598c461506ba0d622da904d209118542a63e093649ebf103c7af5477a8ee230a728ce51118558de1329636a70b09cc9c250eda1da22d27cccf99116d527ea4f88c2a08b09948225629868658a2938d2711181587eb0f88be9d3720b474d55358dea54d2a79d4f3117d3e564628f95227142d646290b512c642a29c6d38d11753e7e7cf88c4ac3b0b5cb0e4ed784c23b5a794c57d1e51498e04692629b2336444614f9391763e4c89a527fa4fe22fa92dc27524b5505e13b9416ab07225cac151d98df247626edcddb2805494e9298c3ca15b42b4462515d890a230a963cd491a8a4c729c1cd4f1a964c72750d3e91cf5387642f88b8a94b529445f4d57a1c6355c0ba4fd79d1a3f747eb8e7f200e3872829d053215535561598d5505514d2e45e8035269558ee4618fb311fe431a902d411200e2114851533d91821efc42f922a9c833b646228c4720f630548db4d619056448aa26d44d11893c568039126a9471efc856503f905641329a5c2bd24193a767469096a7634ae473f5305a60a3ecaa43d44d11894b8e43e874ea0bf3fbca39527582863fbc2098fb29cbb22f41fb8037067e3fac1329319269a429e11592109b2f4e846228c31183a55dcaab8fd52755557e2b1926d0fb6202291cc36724714a9611b90e4a4a7) (ReplayFast.packedGroup 6 0x3e0c45f8e791d02489c757920f24164d4c73d520fa42222fc73c9157117a3cb41fb90d9241e1e9419b8fe0a41f22f41fb802b053e4322a14ca3d116e20544099429145a52da7d6cfad1b06368c45c95b115ee2c049c48e7929ea10bc46194612422424c90751bfaafe522c8df8b38a41f230c01590d9054e43bc5578413157e45c45169146a70f2c8c9c34fad9b4622e4ad88af716024e24a7a9227085610e421e842f22be230c7d690bf085610bc21c843d1f5a23046c18aaf2c02204c40a88b7147a50a451694b69c1328fc81950bfa17e23029c4c1a503424e24aea54f591722bdcb0b955129ea067459c50c584d2445a9aed15f06e64d729e0d19d2c75426e3df9470a16722fc7e187a5216535e66bc8f211b66442270ac87d0dee215a8f2c1f50402233aa15d42b118152868ce94a0ad2b1604a3c54b9917e1bcc7e14f59a2ae1ec47ac80d1116d5abe58d8b30ad273bd4ad85675918a0674b564eb5916e19bc75a526195a22b4c2d985b911a148c67fc9230a95352a4461527da4fa230aa54c265295149f62098265293d534ea6988b6abc33e5445f4ec3916e47e476195e0a04b3d5c807569f83c607840ef969f204a22ec93e92610142230cb3a8413024a59ba930d27d2d3e498493e88c32d3e078c0f096930826413a9fac89527e95a4e0f1969f24fa230cb49891b24615a4e45a88c303c25a7c0f190df2646076cb4996af24fa075c0ef9025117622dc45e94b926c61ec4b4a88bf012e59bc09291e50cd238549fc816702f9385645b87b11c2a426c28088bb23ca4c9c0928e8528c223147ca846708c6221c45e88b70f62230484d909d1eae4f046c790c5118238249078e4d258242bc38690a2a18b4314a3088bd11823a3c34490b9222200e48e883f507d6059c90c817d21f6010cad250c59cfe380485c868325e9428e80390a2a4fb5a7c0f19445116a027c04888b70f6249f446288c3204a22ecb57969f2d26078c0f081df2646431479f96ad0e1a38b445f50c5957e33044618c911182328c7ec88b9117a22dc7c190c51f063f8c45e9657145a3bd4ad88b07260222dc3348a3d18a222d467588c5161e22ec7ca888708c6119ca5a88c511763e54614846708c6595c76f8ef52b622c1c8c293011782462445e8ceb161e1c3438587070de64df48519215182a2bdca0d845516022abc84b8b1707d645c4ac495fd29cd52d6af294b50c8a3884b1291550d363a82862c8bf241658d2710c6b7259952d645b8669296a22dc3d88e1509fa37bc7c4937d1c423d1aa5ac8b518523f8cb2b8edf145a3bd4ad88b07230a2f048c488bd147a3144af2864522aa375ca0d9635155e425c60a83f507d645c4afe9147296a539ea45916929cd455645b87b12c4a1a6434d8e7f1cf6140495c56258f62542cb12527d912a5a4c46087bf10fa1c2493e88b8ad2f010c0c1817ca15b42b44624d7d987a30fc18a94f91af9409681280911169409681288bf0de65abc99188b70cce14143d892b91e5e3e8a716c8c3270a3f129cac56903723b2293cd19d0826200c34c921524f1409681288b7012222d2812d025272a48ba70fc8b70a0a199c70f4f71916e199c2828f70a2cb230c1398fc4ab9314143d88e48a04b40949ca969311822254b3688b8a04b077c0f1969f2a365a4c46093232d5a409434c88b5012222dc3d8950b1f32159c9df84c9240140960ef81e32d3e546c9ca96af2646409404888b4a04b22dc33385050f624ae445c8567293b39fc92784ff0c2159d67ec88c32cea104c8858167225d4ec63d88f989c3f397c3d88e1f27614e562dd88b8ad5f5abc95d88b8ad5f5a7cb4981e303c2077c0ed932303ae22d404f8091012e2f5cb5788b70f62230c6608fd91f66413cb3794611fde22f45e08e8526c64e5445b9363118a1ec47f79695117e3e54614846708c65ab46758c151dea45ec8d08edf147a314445a946b1d1a324446086430c762244449949d0e1a428c803845511722bdc95b8557160a2c3c8129185163618943158b312ac246248c783eb1f3a57f4ad88b01162e2cb4a45930f17c62fe4a8395c9186a30748cd9577275e2f7c92a8bcb279645946248eff187a30fc9cd925320660c6402181252c4d527644988910c7618fc3228643118222dc9b187b11fde5a5445f88151f2a221c6288de91bca32448548fe1293a38b4280950b27d6426c3f887ff0b1222e42ab96970bd243fa716c79f118220547428fef28c222dc3d88e7b1c5a230440a8fef28c237b46f29155024a4c9c2ce8f9921363b847ab86d1202e431497f87f30b1a43fa716c55d10564bd426485a90da238b42d590af11a221a445c549d916a22dc3d888bf1fde4af44628f9508ce118c7428ded1bca527446288bf1f2a119c23196ad194622dc3d88a3d145a22d4a3592951bda37a428093eb21423d44af7855d07ea0fac90c90fb02d62abc8f28abf226e169c71885ad2d61527673d96ab22aa049499384c91f32426c7708f5700720fd41f59017293a4bfc89690faa72b5794b5093950e161c1c8519007117249c436892f4a25b3d4489656ab8aba56fab57c8b5012222dc04f87b1147a3144516946b2d26230494a8ded1bd25a7c64881e303c2077c991919d2d5e230c6608fd90826103448d84070822518455f8ca32d565114af786690aba1f0c45e8bc11e721adc7e9937d0a02)) (q (ReplayFast.packedGroup 6 0x3eb40ce88b51fde51cc7e94fad886e10f4a2288bca4670674a9554739176158474288c3086e10fc21e81a5117238dca53925d2c76052c8ce947310fe20049f9922724b2580433288b70a0a3aca719c8b71c6648cc73f53c19fde58ec90a93c1081a159c8e6542989e24ec2851d6852ba543be45b87b11d69383e77a95b0a38b21f48e24fcd9f9a3a249574fbb9186050c6b552d99922325c96c889724a149e618b83112819495e0a192569caf3d9491d55bdab7a22daa75c8c51e9a25aca7556a38e7e5a8a8d6c88710fa3e52830cefb091e3de2704c3a9074a048c783943c9f8b4c8cb4f8648a97f3d5c83b8f5ca7cb231437b93e49abf230c132925c9aa70dccb56526f97ae462c8c7953b261d41be96d8c1caa2f19a444988832a2d593e203964eaa2f20b4a8b5001917611a480053b1917e4ec4947567ba4122302a8ac8bf2a2a2174b3d53b1a44e3fa2b3dd67b1fd141d645e803707ee0cdc1359074a2a7484486c55d582ce44ba6a4d28b2afd451e24288970f293d56809892b1ea953d6461927d1256364279ed1ed1e7956460fb9590a44b101420588ceaa33546477f54bba976230a9f9d3f31181449634d91249d3b3a7492950a7917a0cfcb0e90a724493bbe7778c3ca317462c5eb8be2a71322e44619389147a3bacad894f5155e451c6a49389147a3bacad894f5116e2abca0895d5112e2424516852722a652dc2c98a5514a64bb42a793b120dd57569c48a3d1dd656c40a195d525e5451e55f9171145a451a6a4d389147a3bacad894f5116a2abc6a38d4924de28b4a5b5389955e4e2451f8eeb2b6253d46a992932a023f2a6a9d389147e3bacad894f5116a4b2c8195451910a5144a4e506f917641bc6a9538991723bd4ad88af716024e24a7a86691abe22d4a5f95d5155e50447e2819d1186424cb008e870f6238243d88d5f2822230c8498527028636442099209275a22f483088c1112e423c7c191ad26f9382655f8e0922e2159c44285051f963694940928d0c2e493c72486990e1652f472b92791f0a225cb1d4fc5a82248ba7e4c8850b7a3f22979cd5f25e64eb46a092c0a75b230c209966e9c1322e455795b122e2354c8388fca9adb3bd48b854cba996446aa5fd4bf1ada052c4614d6d9ada3bd4ad84d6d9672554475694f5297e22d496595d52822230c20695cd028623fc7788d6d1c1152fe77a95b129ea52fc9d68a3f116a4b2c81953adab6253d455794bf157e45c47e595d5275a22e48388d530f623f12a65d22729954eb6461827104ee4b027e2c5270cca50444618fc5081a225c48484851b46471ca3e88bd26fa423aa5fd5b1118652fc13882772581357e69d8d43258152fe55795b129ea4a4c7e588b5145a52fc6af95d52cc622f445a93ad25823a1c45d88c31f7612142939411112e24247c295e51c1e4dea830c8c3090a58ec13d827d2581357e0ce95b129ea4a4c7e595d5155e5044461840f1abe4184ae688c2a0c33eec6d18897090a22f445a8a2d275a52fc8f6852720c23a1c3d892150e16423a6afc8c32b6257546a995cd1172549ca6488c3081e3eec86d848108f20fac9c0840f040a22d46af93ad1cfa47b4025824b06960b0415a4da391860fdc86d5395910e4e52aead5d51b46109421c842f22be2abc8778a3d1dd656c4a7a88b5005622e44618367029a428ca148a3d1dd62abc2098abf22e228b48a35429a1b250a47d69171157e4f24b388a53145a52da7d6ca2d228d50a64608aaf07ee518445e868d285242fa95fc8c10d12204c85f50efabaa43bc04788b4a1df575402390ef1186053495f88b4a1df428caea4d5391762c3c0ce8af7167258caac4d5892aa15756aea8eeb147e5044461837d23da48baaead5b125820df44614da3a822368caea8ef51aa656c4a7a88b50056230c0a683671fde10bc8af88b921de2abc0238049157e45c47d650efa1de28f445b88c111863fbc9138aaf1f5a45c455f841321b248fca3090bf10264cd451694b6abab47b496095b11dd648bc51f4fad945a451a6a9cd5306e6230a6a9cd53116e59cc6d18d53147a3bacad892c129ea2abc7d68b392aa257546c18dad1b66428c02482b50826230a6c1c8b7147a3bacad88d8315ee2c0445c8141270e22e40a088b5005622dc8af94110a0a221485193c91b4a4c8c30a87b11f32387c2ce8ee8a70f2c3c9c38b17165a2c8ca9394c9034e478473e803d02fa104c4614d83a82248baaeacabf22e228b48a352c1a0864b04aea4d539b46354c7d68da31b062abca08935329ea39340ce81a520864e2c9d9866503aa07646a88e8f245e3dd451f8f5709fe3bac85295ef008a55ca6a8cda32766159c8af8d51245e22144618a3f06ce56949df88c09c9b4d4c59c95511b464b046c18d391186580445a4d539aa622ec6d191ed1f5a36b46d990a3008e0ac26a9cd531dea56c26a9c8bb033a2ce4aa88af7117247b45878b01162e4e1cac48b2d1646549ca6481a71cfa00ec5578ef522e22afc0a0818302fa104c4614d519b4635446a98e4d02de4c641c38ecb023240a481a83851d9a4ac46d455a59dd62abcaa98fcb22e22afc9d688b4a14709dc4615573957e55ca960d1ed1d5939361e588c2a6a73bd4ad84fad9dea3eb2907cac72af54e1e45d8b0f03524e1a7d6c8b52b622bdc6c18da311722c049c4842f22be3eb446183671182) (q (ReplayFast.packedGroup 6 0x3bf4b4c91851bb64ab28c5cefd2d32461498092aca05f3afc817550797f6541aaf6cbfb2bd944c65fd9130a36b2fe4af64e9f9d3e46d29f7d3ef2315362e9f78be4a61f4c3c8c5526da61e2f92a45cb2f291555465979550acaf595c58252f5acae2c1a76fd6571dbd46868d08b04ad3346845834efda3423b7aa5bd4b71df93bfea5b8efe9df352dc5814ef59dea3be28bdcef522f53bae7758ef8a6234c44b4c5153a2a6230a959cd4125653cf679e88c4ad175a2c4624e579cae230a6dfcdbf11893ade75b88be9b9f373c461540fa81e4bd2ad0d3112b4137866f0926cac9f593c4614e5b84c6396a70bce171185495e92b88c2a947528c462509ba136231285dc86d2175422684488c49eab3d54462550b8f62542a7afcf5f118558deb1b88bcaa871bd4aa15617ac2e362ca7a88c4ab632ce477a917b234222dc51f92cb2b6257dca44957f26362abca5b56179dea45ec8d095b12bee2c1cb0b8b39291255fc57b928aac2f3bd48bd91a12b6257dcb0b8ead147a3bd455f903325da392cabc8fcb155e45c2b0bd31b2c2e583a756cef522f64684ad88b072bee3ab46c588c52986230a756cddb1d5a583a9b0d37d2bc956b635a90a98e0e42a27a1c7bf1e85362e6c58b39155e3bdc8d08edf15ee2c148c294892afe4a2c77a95b09a9346146a44d5b9ae6356cb0995ac9b17362c9b088b7255e2f0c2e29363112a43b49ce966d118143b644a9088a6c3457c461936109163c129b0cd8b116e230c9578bc31c6e123c3e687cf258a4d82956d57f291135266a494889b17362c5578ef723424ab457b8b051bb6461ca458ead1dea56c26c5d2af1786362c51f92cb155e3bdc8d08eeb2b622c1cafb8af72516461ca459617145a52da6c5d3631b1607a404890ed019a033c19b914b1185362e45f85c51186530ca75514ba562122c8a5826b1e220cba75fceeb22f54c6e5838b0329c94abe5578ef723423b7c57b8b05230a46249458ef52b61376e45d8b0d20fa5abaa19c505110a36926ecc23520b957de76f8b072309447645b8a3f259640ba956cb0d11763b7c8c1918520fa2be4582555daaba2f0a8b3d1672559536645a904929b244727b9c16302c243e28a9c3f722a534e645a88951a7223047b9966d11713dce2e288b89a73149c69c4e458b0248ea69ccd39118639147b995f69eef3ffcb0055f78a5a14ac384889511860d9c9aa8d3910fa0fc4b4395f71eee48447ec4f779e823a1c73d8f7724da37649989433264e3ffc45f8861117157de9aa925c9ee714b47f790931ee657da996c6c10da23f82722ce45116e14ac2968f41112a230c43e932d1bc217549369433264e1f7c1b3922707e24432996c8c31a724cb49b98e872c014cb6295852d1e82489c46183671a723a146a193730d364cb46ed88bf08ae59a4b004e458a5614b47a08709112a489c45b88c306ce4d5469c887d264622f41f7826520ba0af415b8e4522ae4abc998943326361f7475f8d8b264e3c8497188b71d0e1a6c3a48f571f8e011c1508e791afe0f9a971cf2926e5391645e9227118609941f7905d056e0af41b393552d0a1c24296852b112a34e443e8e452636171445c4e4590fa1c2472288bd0a5614b47a08895244e0d9c9718f470d364dcc7bb933128661f7476a8ebf1b161a5c9938e7d235650d47458ed2a55f171445c531b917a0fbc7a0922706ce4cc4a1987190fba22fc19f88bf117a362ca66931b255e4422a19d0072866385445f52ada55a59329adc8b70096566a69ccd39117e1bdc44a887d1d0614b47a0935b117134e6741887d264634e46fb8f410a4e1e0445b961d1176428c7528f5727fe4dccb3888b89a73230c0358d391a7e3c2c9e48e831a8221f499185270a5a1c2445b8f412c3a22ec2e89441200e435c7a293730d363dcc9138721224e0cfc45e91ff11820d9c45c94bf2086199481585e524761604a0c54bfa97e3a927a2ce830a5a3d0429388b72c3a21f4b3888b8a1af3a0c2968f410a4e22dcb0e887d21ae1a6c9b996711171435e741852d1e821c2429388b72c3a22eca2090070ba222540358d391a7e3c2c6a0887d0e8a4b8c7ab871f2826410c45c90d71e8a1c247418d89244e393c9a28fe0ace322ec2e888952cda2304a5390d79176159433290d720554f269aa88c29e8b3d1445e564b9182043c09e8f032c9656ca86bc57d21ae17843285473a3724fea7dbd211024e3eda7d6d2111f6d37666f085d51bb2215a7add355112e58ba9cec48911860d9c7825525916e02440ff943ea3eb47d48639213233a49ca6efc8b701224da2a7dd2270d1a53ea7b9cde11ee6377a9e0c7b11fc1584e11983f72c25354e6a988c4acc3194449f8652a68f3df4768533fa99e4c4c734d46b1cd1580e60a91b92c054cf6460885f0f7e4cf473f895527854ace45a922925653c8e45b84c90cd24272780ce7b1fa648547808dc0a60b230c2439304a3633d549aa837308995426a848bd72361396e19b8e04a4670d1c0f893c6a147428c37f92331bee14ac72d88b8a467428c9198895086e10f4a088f2328424cfa851c8bf117248cc851852b0f1237dc44a88b5086e10f4a08887f1e824d1cb3088c1118622547f78665278219442f6968f0d6a5492851c8c32466225421b843d2822428c45e86b50d6e4e74a10857d1c2e3d6c460887f10be1efc42b5233a466) (ReplayFast.packedGroup 6 0x121462888970cda500c45f8af711721f043e1915f273a4dcc59c8c15161e11a45eb9171198233ac3fd87f90cd222dc51f8ebf23423f2c72391050b86594c84a88b5145a3d442778aaf27da196475485ef0bc617ac96595b1282e3bac45e8bc1164a3be477f9301299e2c5caa8957f25b62f3481c962d24de3074af69131186e46a48cd93cb1d4e452c7f795cd2126509c71a8127261241949b381651bca44bcaab514ba2be1efc46188c508d22f5c8b88cc119d651e4b328c9128564c9491392d9279a4e848f68e792c06049ca9b8d6f2b454416a0188c30f7e23149578485112e457c45f939d0cd222dc51f8fcb1c8e2bdc75f91a1128e314445c87c10f864dcc59c8b0f08d22f5c8b88cc119d61fec3fc92011d0244147aa8e35200e452c8bf8669147e3afc8d09185116e251c628866d182a2f5c1329093117a2f04093930928363bcc8188d6f1b1e30a445a8a2d155e369cb5292cb23e5452e86d914b28c23f4ca0d8791116a28b455787a7259656c46d18eeb1df23bfc5e09301162e5544abf8bcb2c5a49bc5ef913126ce049c09183a927b2489c6149271288e51aa9b3c669147e19ac331866d1ade3dea8f9cf9d28d5391e3df88c5117e587445a4fcb8f7e22fc33488b7118a3f2cb0e88b49f97230c95783d90f7e231445f8af722be4e743348a3f1d7e468445b866b0cc6251c2428c51112e500c3e087c326e62ce460a8bd7198233ac7e58dd7220a050c71a8e47157e52248ab9301231655fc557926f24223e7412591f3222a22f45e093f918523f4ca0d8791244622d451686cb25962fb4a354fcb8f7e23144618af7147e3afc8d088b71172457c9ce8b39161e2f5c6608ceb0f824804a5596530286425445a8a2d155e3d4455f94890cb23aa42f785e30bd64b2cad881472c02429c9808b0117822c9477f91e3256a55fc58b9551299e489c648926f2c5a2f2c96d9039185250ac7ce8c1d2bda209461b91a918623bbc8cd93cb233e31147e552af8f7e23144618f3f2b9a49729cec8c5090e59d2a01c7c3280644149be54038f7e231446188bf15ee45fc45c8c1508d22f5c6608ceb0f861f048af8f95280638d4243889718a22ce49b9939d0f821f0c3df88c508d2457c45f92af1f294e7645b8a3f1d7e4df43858961234246149ce857f269219b47238265117a2f04a0d8ef3116a28b4965961d2126049c98490d51ade363c61496a51b4e3e7487651059bae1f0c3df88c5118657348af88bf1d0247b412591f3117a3f4c5e092b50f8206749b98b3928222bdc8bf88b9182a2f5c8b88cc119d61fec3fc857f28362abcb1d8ef7090a225c21091a118a23e14a7e943b238e461445a8a2d2a0222dc51f86590cd63bcc965911d2a0a5a8498091d12afe49bc7ce94bd1ef60c7c8824f7b967230a4a5e946b261a3decad150ed955e51ae75f91a1192230545878eeb1df23bfc9808b172aa255fcb168bcb25862f7c61a9577233630749d791a918624f2c99292d92742580c6229537212e51aca674e478f821f0c3df88c5118611a48af88bf1f2a121c9b988b9112e22dc51f939d0afe4d2457b8ebf23422ce47aa9007280638d460a8b0f22e2259c86d946122963f4ca0d8793116a28b48e892cb2b622abc7758ef91dfe4c0458b95512afe4fbc7ce8e4727da18d48769367261243549938d8102d61a2483292ff28a943b63df88c5118611a48af88bf1f2a121c59c8af71d7e468445c87c10f864dcc9ce88970afe4d2471a94031eaa452c5578eeb260255fc45a961d0cda3a0458790ed1cf204a4025941f1ade40ca723c7bf118a230c234915f117e3e542438b3915ee3afc8d088b90f821f0c9b9939d112e15fc9a4917121b6518471a94031eaa401c8a58aaf1dd64c04abf8fd30f261e9c3cf941b0cc63a6c58787f90fea259c3258e470d961b447358d8124e217649848e9721da23442c391229c8f1efc46288c308d2457c45f8f95090e2ce457b8ebf234222e43e087c326e64e7444b857f269245c486d94611c6a500c7aa900722962abc77593012afe368c7e9879323a2506c58787fb0ff2488c2cc90ed297a391c093930921aa4c9c0b4816b25fe40748324e979d2e1d9c3b18e7ea03b3d4480e514ba2e2457c6d188bca73b1efc46288c3117e2bdc75f91a10f821f0c234915f1f2a121c9b98b391eaa1144240889708f238d4a0188b9182a2c3c8b883d90b024d243368143157e5224980918b2afe49bc7ce814721da22f49bc921100ea3cac78c8e090752071c974943ca1db2abc55f87c10f864dcc3df88c5118622fc45c93491d362ce4648900718a22bdc60a8bd7198233ac8af8fd328361e4c45a8a2d25965874b0091690496478c8f9962d244e0bbc5e08c3d17962f7ca839197275e39ac2ab9557164a17642f09094aaaf2f5c5ef8aaf1dfe2afc6488c15299e555c60e8c3723524f2c99292d92742580ca9b906d2c0f4e0ca234e6b8f4e1e7c3e18fd30cc61f049b987fb0ffa1fe44b3942b104a1b4c46892230b0a52f47bd8e6b0ec6581a957c8c3090e4dcc44b88b926fa583e2bf9062a7f732448dc8c4b27f6583a75ec485112e3af2b07d3cb1f9545c620688c29f974c949d092d8a9bb230c1fb94dca067103cb134ead9a721744324531b962e439a775ceeb2af65414a189018a9133afc5639505155e4062afbcaaf1df135268bf8d48a55b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5674a7e8f8522fe4fb445a88b70ede1df47e988bd006e4de413f96151fd145fe5eb8b3915ee3bdc8d096af2afe58b48bf9185230e49bc8f6941118a24dcca7e8f8524464fb445a8a2d116e28fc01c92cb2d423bfc83d91d10f42533ca0e9065117a4a64ac58c91060241fc8da8c1f18264b748cb90a69c534fe46fa82a922ae3af2853cc37275e4fea780c8c30f7e2314242915f0f86500c880913f0f824dcca5e91710ffa1fd45578f01214e1ec47148dd722861c048479147117a57a43d183f72722598c35d944f1db624d47b08e390b4d429e461937322be429c45b88c508d21fec3fe87f90fea457c9fe940b22ae54b40398d672422092c71f967d1c1240346ca90d49c7f22f47e99143117154b63fc87fb281616040a1848108f211a4a968f19075240b43368e3eaa5b22f47e9914311714ff646286f3028611a47aa874527fa455c2c0848108f211a4b3e952d00e641dc704900d242243541258d94a7fb22f47e991431171429e6d188bd1fa6450c45c4f019dee230c3df88c5090a3144240847922be1f0ca019101227e1f049b994bd16722c3c2348bd722e233046758ebd1e0241fc6d193912cc605340a38abf0f6222dc51f967d1dd6462c723918f2afe5a848e887a1239e2f0c45a8a2d0576565c15f94b12596514c8538ef925ba304c58b92c3291e4a6460e8c37233641ec62493cb1d4e4ff445a8da11cf24cac6b18d6725f65a0ca009392a7fb3d541c893fd2b164d3cae04e399c7257aa714d17111861efc46287fd0f861fd48af92011fa637d445e83f7289d382eabf926ea89f230ca3d81430cd24c2c2cf4f19a2ae1ff43fa8ff505524fe42cf866d1e3240b470481c7039e4ba26cacd95289d54b62348dcd287a0ab41d493f92a5a40b26e6c46911724d243368f19205a37347058e089e03231424288bd0f425a82a5ec6f3273d44fe88094030f7e231446187c30f82121c89f86f326e64e7a880c7bf118a225ca01846922e2230c3fe87c30fea1f048af8893112244047ca86f32276401ca5e8fef04ca4e1445e87710d1a44e43eb87d9071e58c46e088b921be450c0a192011e0215fc6f786370c7a38a289fd25d118938a6714913ea273230c13288bd0d1a1efc462846922be44ec80386f322723e543e089671b02450c45c4d819b024854461827304ca22f43e187c126e648049c291571fde1fd492288b929e61a346b496351e5e49fc9ad913724e2209479b4d8184e2424c908930922fa3602a5ec7bf118a225c92e51018f7e231444b88c32b9a4972a01c8c30f7e231445f9403112e354cae6925ca8071efc46288bf28060b5c16a915f118645c4880819f086647b40a6966ea203230c8b887bf118a22fca0182d505ae1c343fc87fb0e8a455c3d888b7220230a4168915f273a11a46608ceb21aa52f46e881cb039e513c1248e7d1d76099480654bda8061c343fc87fb0f7e231445f87450f6222dc23488c322e20b5416b91572202457c7ca87c10f864e746608ceb297a4844461826522be45c46d154bd8e1a22fc3a287b1116e455ca5e8c2905ae0b541688c151d764eac90894f12c0222d29d5cbc1117a120423c8a3f1d7e22dc61482d118a20b5c16a870d26e62ce45eb925327564dcc23481f9255e39f41249009024e400486a83ab1b36367445c8dbb287a0aac7f7907327f20344a6c9083116a3d4401c965324454eae9d58d6f04ee4cec240847905ae1c345878469212641cc09391d1116a5a4c18c82491d620eaab49d6932c6622e299dcbcb17be55dc60e8c31188a4e84a30918b1c8e463cabf8f9d296246549618c3518924f2c7538ee71f5a4b626b7c46921aa120416b82d505a235bc124933b075535be73e8d6f117235d433693490afe160498594ab1f96441275dc8b71d7628fc75f8c51167230545eb88b5145a4da4047957d2d263e748c5918eaafb3aec7c68e8917822ce45eb8af7155e3eb4a355461955e3baa723d69926013f2e9f69094a203049c1d49008ac672bdcace96329d633ac46dd9100a013424c8048e78a55f07e40e3807321a5500e3e087c322be1efc46188bf273a4dcc59c8c15161e23142348bd722e2330467587fb0ff222e457b917f28064abc7e5848508f2225c2408c51269215fc2c09215155e52ac74196531dee425445a8a2d1ea213bc8d093ed0bde178c2f59185164a5abcabf918724de3e747238f551c6a1144a308fef04ca424ca1388bd1782049ca7894b12a1622dc51f92cb20ca43547758ef91dfe00c458b9551299e494c96d8c1d2afa452cad15461917e1efc8af87c10ff21fec4628ceb22e22c3c461939d0f864dcca0192af11723f2c44b93490afe22d4a55909527da4854b2985ef0bd6391c71a84691eaa114460a8af7155e3bdc8d085e3164a5abc8bf9185167255fc8c3926f1f3a196432b8f511d061604242848108f2330486d8da328c222f45e0942b211e489c9e68f7b220a542c45b4f7ba2ae22d41f595fd145a3a0c6288af708d22f5ca8588b7147e580498b87af024e4c2480094f11ade05ac7bd90f91d1203447ac8daf1cf9452e0e393aaaafb324460a92c32a6e465cb0193af186e46a49d093cb2af944161f588b503f25804967930902d64192723c8c3242a3a0c2c0819f2b9a436cb4a94612856489c9e696012a1622da7e5c8c3118a3cfcae6925ca55f230c3df88c5255e) (ReplayFast.packedGroup 6 0x3304ada87c126e637343018b0f147e2abc77592cb1df22c5c75f8e4715ee3bfca4593ef29fa196433586630afe52f47408f570cda400473c946122be092c2199117244e2ce4240847918a233ac45f8c1526f24ad47ce88bd178232447e9941b17965a846c58bd717be30a4a83946b186a2fb49cb93992ac2466c36586c9270221a49d78ee124e21664aab5457a97a35d49008e810f7e2314a018f571c261f0c4618cc122e256d4b3a87c1090e4dcc6e686030cda400473c824b28c222d49658a2d08d22ce4240889708f228fc75f840d18a233ac8af9457205a434c55f9489024615fc723918b2afe382445e8bc11fa6506c98796a10f4222fc60a8f0b1c6a3e7457b963d222e0bbc17e8c2917ae43b49cb93992cce369a6e6c8c5090e225c2bf9349117152f63df88c51c2635d490087c10f8645c4461848726e6120444b8479081a56d4a018f57034222d4a0988bf297a1bcc97388bd0afe37340d084691eae19b43018e0d1e5537369a488b89c1b38248694e13917635d490087bf118a230c2438897266e16ec45c54798de64e7a708cda326f248426bad4031aea1efc46288c328063d5c74184871c221f043e1917126e6225ca3c864928c219b47098e0d167259d451f8ebf2b6a31446608ceb22be180c587900109f2373421988b915ee22d45168aaf27124b2cad896011dd63be4a5b8eff1c8e522c9f79149211e482c39b9379256a30a45eb8bc1296244528a4c24b222e489c6288cc1117a2f0c83f8d9126f24524af18bcb157e22fc6098c911b1641ec4378f9d2586407c8cb8755275e30a4af79679186a3a7c989906f27f537363df88c51186500c7ab95b51d06121c70887c10f8645c49b9889728f219243368603200211a4a30848108f2103481690d30752373478c8e131c1a3a0c84791570e6e402416a8fec9e3322d445e840d1c1137368af87bf118a230ca0191712b6a59d424388970f821f0c9b98e831c22384ca3c8f570c9251843368603200230a4234902d07522ce451f8ebf28ae2afca448e472afe462c5878e0d090211e42068c51198233ac7aa90071b9a455c39b8bd7201249bc78c9117117a2f048e594b1155e44526e6c481112e11e4243840d211e373445e4d758a0622ea704c3a9287a382415d82b91aea35ecb334dcd9b9a50f2715c757280e38aa800c19f2001518633690930cca22ecae69000a8f3500c7098e830f821f0c8b887bf118a230c24393731672120444b84792cea28fc75f95b518a23d5c6608ceb28f23fbc13283d921264e7c3c78bc1182a22d451692cb0a061cdc45d8b0f185230fc5eb95cd28c2515c8008aaf1c8e462c0fc8e671df255fc6488af7162e4c3ca588eff1f3a55448ca8bcb275e2f7ca838c3518924f2c9928d9725b151e64a394031c26383470887c10f8645c43df88c51186121c9b98b39112e59d451f8ebf1dfa1034ada8c51198233ac8af8aaf2722485ca3c8eeb117a2f0486d9699211e4614779930922ae3d5c02588b520b2081428188baa6132afc28187372a562c3c7238c2917ae55fc98794b1222a30fc80c83eb19223bac2438b39090211e40cf930902ce22e457b8ad1116a28b458095c52ac655448d78bcb2bf240e4af69131186a465c62493af27964c9496c93a1188a30c460e8c150d1a4f527f6c8bf0f423fb288acc3f19223bac7418b3911722bdc9058b01116a28b458b94172596580488a8f0b1dfe092ca0f804127b25544ace92271796533c5ef95f9226257b48ca8c35275e31249e5932525b24e846228c31183a30549eac7a127a944568ab91152c0159d6461840d2b6a500c3e187c122be14dc29a9675245a4b1445e8fc9112e350c9008e11272219227e4d2c5117a230c206915f1f914b1691688c3081a457c96288972c754b16b3a94032b6a14e429a91710f861f048478e13258a4802916d675280656d429c8535118645c43e187c104ca22f49168897211e384c9629200a45b230c13288bd04e256d4a01853522e21fec3fc87c30f7e457ca85922d240156d63fd87f9116e56d4a859200ab6b22dcb3a95b50f821f0c6a14d41918a573471a52c5a58a583c45c55bf8afe56fa6a1d2c5112e583c45c55b5918622dc206915f2b6a58ec13288bd0f8645c48af87bf28061f049628d43245956d63e19171116e230c20687c1258a500c3df915f2b6a35047e488bd245b3a046eb88c50a0a58d445d88bf23da5ab27e4c8c304ca58eaadac8c3081a3a048af8e79118609c4b1d56758f821f0c8b892c528061efc8af96750ff61fe4a8556759186103446284870a0a22ecb3a88bf2c6a52a445e51718f7e2314461848522c5500ea0191712b6a22e28b8d4030cca22eaa01d4030cca500c8b885bb117145c63df88c522e2225c46184870f821f0c9b994030c92193c90a8fc9117145c6a0188b90b761f043e193730f7e2314234917111861fd48af963b22c6357c7f7827704e2573445e8f3d1f2a44ec905870d117e401c9009531273e48b434687a129e639bc44891390fae0e3c6e08e531f7637cc6f792b70c6e389aa01c7bf1186500c88087c10f864dcc46294bd24ba1f0c3df88c51186500c880913f0f824dcca5e8b0f22e2330467587fb0ff212147808433117221bc8a192011d0247b45579389049638a48f186f30e89478e8f691e3244e092c45c941126e6455c7fa956f1aaa)) (q (ReplayFast.packedGroup 6 0x3bcc8c78f9d206658246a950339bb6500cabf9339296233ac7ca92c3185211842328af7186a2c048cd918d275e2f2c5ef95772d0230749e58c31264a33047dd92d92742311461e8c3f273645bc18a831902423fdc0fd9032ac13164cb04551b955e3bd2b23c14307e2591a6b5cfdf1ad55ab61b988bf28064ce4b568373117e546c2dd88b5218622dcad4922b0cca165c89a85930bca5982915c8bf06e6546ca0185bb2456199492453398b76217c44a93389e335754af152418f921f1c9b985bb112a490499b91d2a18716ec2cb8ec8a483140c9bd85e3271942e66ff90b89c5f21bc3468e2f0f421bcc920924b218547c61399654a3ab3fe48ea91f0a7f707f40f4969f033a0792837ce172476457c7a655c5ab8a5542989d50918393a7e5638e12a44322ec4429220aad32f5c60a8bcb22e22f7c61a9681233655a280fd2691f2543a622d90e8a6cb1ad43839364a3bb0674b4f91dcabab0494aea910aabc75874b0051158b8a23126e6cb0f1b994526a70959b1cf1527ea4f88c29e57171444a966c9c1b21a474bc62f1d2d547e7b2907d21cd3d96ab38f64a47309cc24292389ce339c4a8f546b916e024ca3550ed9b7a4392b1ec2732221382660a92c2a05b55dcaf6553391821a34a99560bab46582a8b6d16d2ba13d965878b171eca522aaabd62d2a0d3b8661e831d187d45c65e591709b9b559c6e65379aace57128f1c3192639527e209949ea2e3362c8b852f7918a4bdcb174f6595ee558a953c8c306ce4a9a8f5c8c1117a08e48f58f64a87b230c1b392089c530dc47815343ac76457c9a1533d9bca37a46f6933ca8d722dc03980e31f4d59668e883350f314c8699088bca22f1bdc42b4ee3985241ec6188c49188a3b8aa94c4852a5147262ee85df2391515e84b8c48ad0331248d4939b2d01541e96192df2a0d518641585a69b9b2c5caa85473a8e64e826bac6f31f494f9e11c8292a4d7457ca3850638a4e418a69dc8c31a7e34ec0a38e56a1a719b433290d2a4a334e4a4353f187e24fc26dccdb911895abe1958c50aa973fbc8ab83230f1d444646184132c75394646182731ca13e5eb4f8f96abf32f2c9365591a7f2564289dc8c10f824482a3ccbcd207142e66fc90b8a8e751ccb0150cba19622f2a12c8b70f62149c3339424a5db3bfcab192ed2af140be965902f1c2655fc8df95a9167150e6a1c907f117952f6a5e9130aceb2abc77a4df1a32e4ebaa44cabf291145c6a8394bd97ae2f7aa18c8b7069e4da27d4c8b700ea012c790808d1f514fd629393f49ecb39e47b296689bb322f415b8dd8a0cf22f49749066aa0b459ca9b5129a44e5292895d12b0b2a44a28adc57d22b559ee8af87bf2cf5552611a9548a4bf200cb06925e9deb3bd4abd9505286235b2aa8caf71172523caa8907d161e558aa48cd39292156d6231846725d145763df915d1189384e949957a9e7b4a4cab14d8da2c236349af5403a8063cf445d8e132b6a22fca5e8fef118609948b888bd1bae1a34a0187c30de637c445f86f304ca22f43ea94f30e6e4e126f8cdc11be254c439b94a51171384e2819200ab23012c2cf54bda97a230c206915f2c7556d6ada94031e7a22ec3df88c50a06480474094bd11864974ac88271208556d68b887bf118a500cada8e130de641ec79e88bb161a52f4b3a8a3f1d7e3bf46288cc1118633ac3fc87c30f822ce49b98aaf1abe497477588bd17823fbc9c294792d321e8434687af112246145eb8c291de622e457b907d116a16ec6ed8b01259655fc5168b1724de52c477f913b291e533c5e595f92072307c89895ed186e30c48ca91a9188a4f2c9d08ea71dce4b643eb91112c7e40aa709c7bf118a52f46af8e1328061efc4628f572b6a52f4461925d04e2552c90894131169552e70988b928063cf445d87bf118a3d5cada9591118652f48af840d21be0fd47ca846108ca0facaa5925d2cea28fc75f8af723422c3483e96af167255fc1d388b5145a504c849910b02ce2abc5688eeb2a023bfc77c95c5299e57445e68d8b24a156463df94bd22be3e54462846108ca500c79e88bb1eae56d42819675118610343fe87f50f82199490a969f0296564486f8ff7069622d493580e927ce167a709c8b90f7e2314a5e8d5f1e7a59d451f8ebf15ee46846ed940311761efc46295b50a062f049008e81297a230c92e827120862ce4abf8aaf27122f2c6c588b5145a4b2c928cc151e7a2c34b3a8a3f1d7e3bf445d907d23062f048d08ddb23122ce4abf930f1f3a1f048b894030f7e231428188bd297a314466088c319d61fd477f913b299e57e481c8c1d2a0e580c8dc8c372742312c8cd93cb1d4e3b9c96c925107e232646148fbb236e46f433292bb242a49cc84b513b967222ec83e84ff161a3bfca6792bb28722f5ca9b4f3da97a500c3df915f118a11a44618d5f24ba22f413b82712b9a3cf4b56913b0e1a22fc80394f30e6e4e12a5ed4bd1c2635d49008e810f821f0c8b887bf118a230c2439373112e1034ada94031eae330467587fd0fea457c6e6866d28c2180c8008b0f1cf2092ca2b8433222e22e49138aaf271215fc331866b29fa596432c946b0de621bc9738e29287a22f48f1828104fe4de46c8914720ca16943ce8f511c564462a35c7bf118a225cb3a88c3090e22d45168e1328ae22e4ad891711aea48049c494030f86) (q (ReplayFast.packedGroup 6 0x3a0cb1a88beab373644aa695ad1f064dcc79588c5116e505c025923106fa0dfc7fc95e326563a0c45f959b0de6455ca9852318826225caa68f2b118a050c93a8fd9033e5752ad4c89706e63ef423495cd2cb555366c895ad1f064dcc79588c5028622ec95d95b92a5656dc2dd8665110a22dc90a8e7b09fe40aca0d8e7f23f25534344869926ba4d2432988970bca17848be8e172855590e5f68de50d7e1af4b2151dd890e4772a99c527264650faaa6d4172a9959962098143273e4b9c7af96652a655536243954d2b5209c4918568d9e0e4ba4036968ca4eb230c0a18e1708263644b37961d24ea22fab2dc8c3112e2254b2d95e0ad5b1e84b5651bf912a231444b8e12a98f22ec09494c6ad3b1ec47cc4d91917a3644a7a88bc9b2323142e2969b1b215536243954ca57f379474e4f99916e149c7cc5257a47209cc46287bf24ae171442f8897216938a671488c0a63722ec586907d2635590e8fc90be9d330fb422e83431d31493e9279642ad4f28b4b2453658d8e1b2485f50bb912242eab14c3f52c51596e20988c1118a58ecae68f9524e93ece46088bd0d1a21bca5d8fb324e2596aaa0d5411e0d3ed67768f3ca90b35346a58d45116a024ca4253adad1e2302a76cb171df253b4ab354238cae508a6a7cd4f1a9a369a6f2cde31bca50e2917cdeb1bda50e26a3cd451a8e369a8e2c8c50f7e4712a6dce13118a171484d4e139186050c70984c729b648bc0d0819f11864eb4ae68e131f7a457c7da93652d4d3ed693e88bca45f384ca6d9411245d3ece7d994bb1f6a457c95f4e13a9b622d470981a1116e230ca0895cd1186505cb4e91109c2728b48bd88b5223a384cb4c8ddb1dfa4614a6d91bf230e49f45e0930f116e230c0a1941722ca37fc45f8c151f3a4bcc85888c3028622ec442912b1e5633ac70b8c9119823f8c6518bc1117a30a4ab450b1a1623142979c8c325e60df49604dffa2ca230c0a194db24fa22f420994111bfe577281ccbc125a640e4af651659186050c70b88b5116e505c516917b147e447470996991bb63bf48c294db237e461c93e8bc1261e22ec83e92cb198250448b2837324ba314497982711796410c57b8d8b297a2ce48ea94cf25a640e4af690a92336536c46188b724ba22d4a0b8271208622eca088895267222043e487c726e6490484a519b99d6305460e8c37233632448d4919f27964c9496c93a12c0622ec2cc859724863e4c30b943917ae54da854c143117a104c8548dff1bde3b3c9a384c0a463230c0d29230a4ab328c6488c1524de45c47ce8c3523364ebc92a9569279637a4a2b50bb8f4e42ea9fdc4f909de594ab48d6911169527e4618265293d586e5578ef8a9db4e0cacf54dba9b649f445e568f917a00dc19f82392d1e245ca7654db9186536cb0d8413028637fe34687a11bfd586e45a961b29b6050c9fd8b39145a2abc77a917b2ad6462c723957f24de2c3c9498bd70f421a34437964720f61bcc795924b19d647e49a188b7147e54049658c291b9a58b493b9417082658747fc902ea4ef304c7d28f9d2a0e49dc8ca8c3518922bdc77f94cf25b630747718c31188a3b648378dd4a4eb050c346886f22fa49c493a53438de6050c20987b11c2e4e149a1556bac8e16ecab5527582861e8434686f3208a49d48be96309bff37fc6fc910f24fa4302b0dd4db117616ecb2395dd1bfe37e40a184130d1a21bc3d0931f2152457c1b393652c36443e93e910f2975586eb0d8df50dc142a60a1904524ea45f46e054dba9b622fc45a90a91ad60df41bf95e3098e22da6b5d0a9116a050ca6d8413117e131c6b550a9916a536cb2388bf2152457c1be837f26ca578cb5388b6a153104c0a194db117e22d46b594db2c8e22fc93a90a9028646b4209858b116a4fec7d990df04e23c643d885270b32165c2c9859d1f061324a8b945f26924df473d94ab0d3222449e892352cc23b0c73f85e30bd643fab53c5271f061324b53937d1cf652ac9e891f89ad722dcb0e902fa1be5754b37556b8b1655ac2cb859d0b325142a6dd4db06fe0df445f88b52b7222dcb0094131eae56da895c8bb0b7613fc30b912aa9b74a4ca6d96471e5633ac5eb8c51182a28b48bd88b5208a2f04adc88b7147e447496595a92af62ce4b4c92ad1bb640bc93794b11f3a30a46b58de51bc650e49618c35233650e459c929311762f5c83e8b0d182a28b45578eed1df246345e58bdf2aee5a0460e93cb1d4e520ca9b94cf15ee558a6b5c8bb0b765772a41d60327423304a4155dd917616642cb859d248651428eacb0d155e3bfaa6dc8b529b61e3485481431ca222fc16891f1116e09cc2098fb309924fe48ea8e831f0639eaa6dd4db117622d445f82d123e222dc26481431ca222fc139841327f23ecc8af936529560b448f888b727f647547418f84a9b722fc79594db116a0b448f8814304e6104caee84c9116d5776a5d82d123e2509445b81430a4e221428286670b7609cc2098fb322be4afc92786112bba157c9be8f70ac8f230cb238d6b1176354c44a85c52cd935ae6b588beac8f230cb238d6b828635ac8b1837324ea1e84346904521724f4c6f78ecf09823df476896ad8de64f02b23c8c322f63bf48b188b5028635ac45f96472d5a5094ad4951b2d32461459c8de31bca50e4648837324ea305462893f917ae41145e090b90d06) (ReplayFast.packedGroup 6 0x4fc477e8fa9116e104c102804b2c4e04948499208a0d7115c45b8205009601b4835953328d6023c99596a11e1608bc9a24efdab7222ec2dd88bf1b222304b4788b700963bf444a870923ee230c0a183f127e2104c7ed920924764d54a3887cf0f9a4dcc82d94271af2592c0718f971db935e613888bf1182424c995806b25f63c846bc82372c8a36c48724efd955e3bdc51f8eeb2d32376c45b804b25962c3445d907d1dfa22fc6c888c12d1e305464988c51186050c1f893f1282e48e420996291fb6314485a92a3145a540477c931b1e7a461c9f78f9d1a9a3c8466091c1241248ec5e0827109022f2c8b89197275e40ec6a2910326463a8c19d95b725763d5ca238fa703f63ee45eb8bdf2ab240f2881cd45116e23146c888c1247222fcb14941707e2050c22b96a123a259fc046932b2206043c21995b302f23eb281dc8c31b22230446283f1116e505c6a6920904e2050c9f88f21117e115c0258e7d2c9640ec99582951f8e3d5cadb4d4d918222fc22b8d4d21da592c7855103917e01b41f88143116e012c8818f81045e35c418d83132c02043cad9940d06a6082482c52a3912e48ea876c8bf118208dc876567f9a9659fa829cd4b1a9a52149434f6f9ede414a6c3cc511b0d40f6aff93cb264a4b847bc92b3207a32e49518c97274630a4618529ba5464a6c81e92b31f623de2b0dcebf2d32586ca724e13a5663de2717d2b31df53cf65868b17117641f4ae88af71e7949f645f806d063e3e0287ed22921f947c617482e51e053ec67d891a5a34e4c947bf8ca29f37325c9515173a2e6311c7cd4ee79dce4692a4fcee719554c9699291a4a5474c946555183986e312a8cccc3523313bf677e9182a30b3bf48c24edf9dbe461280acce9202945e66749178a2ef33a48bb52e199d640526f0cceb22f14ace67591769fe73d4484f4e73912a2312892d1251cf538ae3a98e2aa84716eca11526b86ce49aa73bce771ce61bac30f8fcf1fe534fe69f92b29bbb37746f04e9988fe3a62b14c4792c5154a6a9488c4a003400445d54b79df252da90ec58124393be677a8ef8a16b4aec8b7515da63a3732876d0ed26e136466c888c2ac7b3e748cb53e787fe4f9a6c8cd912c7a123424288c50b8a217c8ae90b4ac7b58f497092a322be3644a7d886f04e6104c0a1949f29763f942aa91f1116e476493e8fd31c5d527e93e88bca5470d9c46285c525454b869708d91117e58f48f888b7293e384c1be837f24521ec492d8ff923da3a947ab9010a5c33cac462563dac7a36428f8d1f125c25132888ce911fed4b866c892e1293e0814049911106fa0dfcac28ff900ea58ac139834f00964a148485111a22209cc6c8508d81624232a26c8c50dee17144378895289947c66c888bf23e23cac46251f185a247c2a4fcd911176527c24293e2a93f22eca4f88b729b65a72a4fd49f1b2253ec92b8143082609cc45d91db27ca21bc1a78f99110a44ac82288bd0f423ecc7c794bb285649c42aa8ff32b76430425e8f1b246e13c47e95045a4b64114728c37f29a14f96462888127c9527e45d8d91117e3e6445b94db2d393e66139942d27c5476e6c8848d11761e149f187790f161e348ed8e131f3209cc209942d117e587c0a1949f20de3eca8edcd9111764f8c3c2848d117a476c72894d11c263e626c8c8c31b223cac7c195ad118a4dccaa691dd237e4dec6c891bf2a9a56b47c19373116e081402594770de61e849738f092b3239eaa3bcd911f0656b479588c526e655348df88b728ee505c1be837f1ff2578c74188bf1cf61bcc9735477a8ee36448df88b72a9a56b47c193731e5623148ee8edd29ea33046758c511f76531c2408479234253847af51a1a3423cac46283732b5a21bc34686f30f423e1cb3251a19782477459c8a3f1d7e3bf445b820515ee46848c28ef3182a3244209814302525a5c897817f24a64a4c516911d155e55eca808e471b9a3d945e59171261e3ed493694bd1be13ed65e08bcb192222dc1028413028604a4b4b912f02fe494c0c0818518524b2c51f8b0f23ba2ce445f8c1522e22bdc61a8fb518924f2c99292d9274231146188c1d25a6533c7ea959d27024c5c9679279069655d27ddcf2b118a0dcc209954d02863eec7de92752b9a5752a3bcca3147e3afc025820523ba3b74a7a8bc1167233046758fe32526314445f8c152c3a51dc6488f330e16423c5169157223a56c4557905917ae55eca808f5700e6391c6e68f652ca62f2c8b8962d261e13bca5e960a9e6756b47c193732176485473d8fd32692506cb5086630b0e166433585950b361e7c90192230da61b2c368912311a239c44348f3324e23a5c73f501f917616ec80f537bac1e4d82accd59920b151de20994e1212651da7afd0931ebd3b762dd8665110a159c76e909526f6140c6e951bfaa9a3644ad68f8326e63cac46281432176224c44b91bf1c2e56a4acd87b10cd248c480894d30a023f4c91190ef22be5a8c99693c0a1df3cac462954d23ba2ce49188a3d1d7e3644ad68f8326e646fc877959b0f6251248088501155e3bac723957f2316225cb1a88bf2c5239ec516941b0286385cad494f5178233046758fe3252631447ec911107d65734b2d846308ce57f46148eed1b9a4952996d32d0da642fa918d59b1b225534ad68f8326e63cac4629231282e0df41bf8ff92bc6)))) (q (q (ReplayFast.packedGroup 6 0x4eec88951e5ad523b848f24d79a7964994ae7958f2a91509eaac93572a913ee68ba8e931f7145e644a88c5294e2302a76d0971dde20ac93951418dfe4502775ca3d1dd653b445b5623a746563ca9b4e55918a1bfc72a4db79b6e579a85bc8c5110242da969c8c32962555c94b8f9d25a64ebc6a38de52c4645e2969d131275e55649699178a0c358e48b89060ac970d9c9e75305890e0dcc79f840d26094f86132840d27c150f64159620a2f353549929178a0d74e8c8355179a33245e4a1e554bab26469c80a8f7922ee59ee8cc913320b24a428c1cc3123064f2c75393a31dce564c7095089a4ca53826a6d2b320d73e6c8cc5061a4ca4182776d3cb1dd953869d793cb1c5d41667f18c929dbf4fd476f5533a5ea3b7a9fad67525e93a7e74f92f4a4733a9c717d4d5264a38baaa8d3792aa147766148e40abdb4994ae7907b2bd93906abb95cf186239029e2c7af1d35460631591809ea7550ca9e53b9a7723d4c78593c49d6b3ad445b4efda9ca465494b939727324e04a4751e39f3a58e48b88c3d187e4e6c8f18dccaa9351e498954cba0f6465a798c8bf1e623cbca65534ba696565caa4959ca6eb3dfc6519290a0a753548d392e11ef24acc8cc881719653bb6a6a8eeca0e309946d153579a9e48bc9ab4eeda34e384e8cc8de11c2538be8cc8de11c5d50be9e5942f1df55a668bd96752d324c045878eed20f23d9483890e6abdb3054aac5061a7963a9c8d192e1285e4182898cc29226150bea6a8deba3324aca719c6471c6540dead09167179a40da73bcde5245e39da6f1cde31bd537b66f38ded285d3a7ea448ebf1d3d44ce65d9132a2f332e48bc4de1997237828ccccb92265362e5e68d8aa5c3330497050159982405296ed2dd233144c689891989f3b3e748cc5195a5ba4652a72d1312329465e89891969df33be4a725567aace5392a84d5092bd95716a848c1eaaef55dc60f4f1590c23c5298dc66d02f64c6a97bc57f25ed57deafb95c4a44b489446150398b7640e26a2cd4520a535f67708d7ca80b4be4a025305a60a230a866d0cd26e94b5624392d4a54322149504fcf9f9e230aad7d5af118952f620694bcacff3514b3f55f7acea57da927c2ff251d406e46188c1279e0534ae5547b881a51ea827d2111b45588eb1193caa5ab0dcc96a544ba896484482755fb95a22b4cafd901aa2e730a48b9511982ae4f3a85bc8c50b7e42da75ac4c91d694ede46288610b7e4edaa02d40522314b5613292d4a7c34f846d14f8d87e20e4c0b74dcf9186052c6e7558183165602719c8b70cd2191471956239d3a499297bc57d25ed5a5620696949f9f10341af963aa2d345a494693109cef2fac5f6930d1cee3f3cb1188d09f3f231443e87bf10ba1bdc7cf52c7947e22dc9638f8ca1b70a9486d50dfa58645c46a7922f2aa6373277ad17b1dea5a6477c94e52afe45c496190df209541e677c8b169e87231442f8f429e9f4e8c7a790789bd737ac2df924ea54316ec30a855f254145268a488c29c0f381c7934dc5a94e39146e2508ba0e2533aa5bd4cf20e25702ae2d5c520e22abca5b4fdb9bca425a9c6c8bb09fe185c9c65039910a159c332949ca49f159c337924ea5a7573c9e55481890a233c7fb9480a3ab11442318f54a9030ccc0f59480a0f346e483c55cfab9e460aa5ed19d29fd46367dc8e9122e956be24283672a0536de46083fb221a438c6db83b91cf93ff64608ffd1cfa56bc87252bf9a8e4afaac3cbcb183a511cac35505978222f45eb8c3d187e4e6c18c876b2a09523646193551c2d4a6e46288971926230c660848525363144a4650cd917a0fbc1328235056e433298dd3f90b51586e15e961aa60b09cc16d82d92609452690892a2aaab16dcaaa561b806a4f9aa82d31d2b46541286fcd4f245e554a7c6cf8d22cd527e64c949ea44b3fdc91290dea9eb3f8c99253f1846e355a9dbc8c511024edaa3ac8c5110251d29d3c8bd006e4e9a8c2d2f526014ede37b90aaa22f21842df887f222d50f68bb9060ab1f30f461f939b06321d9498e96792b1d50be3d886f3285d52dea5b948eabe71bccaf9536b8e0e4daa7a6c56126f941be37988d1209a21e48134fa986220c5c467568d917e08e419f968c9d6f3adc73e4d919b2223047d486f3118641bc3d893851e9a364446088c31f5241bc3d886f3270a50f27a6cf4d22be4eda837c8c31f521bcc6c888c1028641bc44b962f147e3afc4618fa9155e3bacb4c9185116e505c6c888c1028641bc44b93f100962f5c66092cb20f61bcca53943d090a4d54a7a8b3904e24e7c9c28c51178228b499191571de63be4b0d91492636463493794b1179652f457b88bb20fa2f0459c8ef9231a2f2c775961b263652c445e8c9323aa533c96990391fb6465c60f93af2bfe4f2c94d8c97274630a4618529b99264a6c46053e5918a22549f24fdbaa6e4aeca235431916e024ca184fa99b2223047d488c324d60d9c88a4fa99b2223047d488c302860fc42098fdb2116230c0a188bf1b222304b4792a31f523bf48ee92392bca1c2c383921520c5422e462908b27e93ea677e88bf1b22230445b804b1186050c1f893f10826505c9518fdb1f5222dc102804b2d1e01cca99905920b62314a70906a9f533ea46a688c521121c242e287cd0f9e59ec8fb93732a96592ca138d789f53230c0a18d911182) (ReplayFast.packedGroup 6 0x101c7ea9436a0430fbc132822d20420a6c82e5021a04208b486252eb918a230c975933f1cc2099488c8f8325aa530ca22d69f1186121c0f48037288a52a478e80370f6209947408d3d27f20a8480890cd26413c767878ff8a19b14049c752d5ab724baa88cd1192b714bae73092eb118a4b54461501ba8064a22975c8b7118a230ca6192eaa233230c46288c106ce4462975ce61118623142438d91117654ac2dd9611118a529c460533f918a39844618487267e0994975533f918a398499f919d29514cfe6c888c3267e2314a6188b70cd2149c73083f7006e052c0f4816f264e22fc80d886f219a457c1b3837d06fe3c747fd94a90de61ec4a8b94ff251e489ca15912121661d64a4d8ec31c6639b43ca4ec5aa22168c7629512a19b230c2439444ab93159cae4501b918a529c460533fa67e230a834c5e528094cfe99f8e61118a121c45d85bb117e364498f92d52c2322ec3328567110a0994a2294a122be517cb089068a67f23144608367090e511473055bdad2256f2845cb0f1c9622ec55f908b267d35d66ba88bea233231424388c12232406aa1bcf672992549ca1b90ccabe757cc45f546fa64e51ba730c8bd1cc2410c45f923d0dfe4edc460920b0d1a230c0a592e50d6e3f4c6dc91d327e6121cafa905ea5cb4b9445e923d276e230482188bf241639848ad8fd10a5a5432972c8bb208648f49db88bd1182230c90588bf0dfe398497291410a5a22dca618db8a76f230c91e9043117e1bfc45e8e61276e547445b94c32c5d4ede82188bf1cc222eca5393b6a47b230c462923d117a410c45f8e612986547445b523d917a48f473090cea47b23141b384872479579657b95189f2322fc946926110d63e92821ce61178222f46288d91157e410c38493630b8a22dc51f92cb29123a7ca998f9110fa3cac9e288c328e253aca4388c119265a6c3e787cd182a401c42d885926e6423c8ab87ad17ae49841f895e51bbe54946149547254a328c55790192ace462457b93792a3e4c3c9698a2d2b41579645d952b2056199490a85e50ca93e468218f2b294e23029cec0e501c64a92821c8c3118a410c0ce8e61117a121c9ce8f910e1a5794a6188b6a73b410c9ce8ca3118a39845e088bd18a236444608c912b5a3f8c7c19373298622dc51e8c292a3a57943d893611d7e522460a8eb5201e28b45878e47155e1cc461f948aa087231473088bd219e230c2439042a19f22ec44285bb2056159c9e2952b0cca4aec46095ad21763e0c90a8fd3271e4dcc86796a1248a17942f0879f2072407c3448825285545b65168abf116e28fc965967f22f255e48b650bd957e406457b95f6ac0f2c3445d8bc1117a5524aac96072179418655f8e4b296d522ea448af7249a2afca9991891186392ca4590612ba239a48b44eeb9dd656229c1d5671df24e0c940959ea73b23141b9939ca2f328fcaa7caaf20f1392e55f90192a32392c9764eeb9dd64a04aa7506b986241ac9594e619cc245e445e945b112a3fdaa2dc8bf2416225446186f30f422314a6188b728b640927fbcd91157e2abc77b8ff72502483ca9992f522f24a54461814b1cc207a444b8bc1117a314446293e5033a530cb148ca3185222dc51e90191c2e559c6489189127e18fcb4f92a11f0607947b296351d4a4b445168201182a3fe47ca8fd908c60facafe91e526213fde7fb8eb9117e1bcc45e87a122f23984461920b298622dca2d90249fef225446250259f064e3a75cc895118639848bc88bd118a0674a6188b70f6224fc31f969f1f064b447528ff91d724094a574eb99b2245e444b8e6111864f9446294c3145a07a40ce814b2d3e07940fa82010c7e24fc6148e1719222afc51e94892a663a7c7f18ca32c522abc5e08c511f2a46b48be8fd908c606dc0da81ab1d720fac7fb9301182a57f48f2911323125a64abc9310a04b13f48074ea5916e1ec47418ea5204a4e3a968c7b103d23a040158277271e470c968850127f24bc2b1ad1d92c694c469889060a22701b418991129d7322dc3d888bd0f421a343798eb927ed4f96462819d1aa5398645d91791cc222fc9f288bf117a1e84346886f29721d4c3798e03257653cc41288271176159c44286650c8644d44499268a087230c1b3923ca9e722f445f868d10de53cca5385552855398673088951189398644a92bb1cc159eeb3d92b29cc3230c73083732c52052c45d889724ba3f6413b827107d6410c7ca888708ca118449f88910c7e190c32288932d3e589cb0c88b703ee4c5c9128e930696159c7e34e619176159c7309179117a24fc31f86430c8a3e0cad688852a5639ec9df949d1fa64912730d1792806224c32286430c7e224449f88bb22f222f42b387c3110a54ac7c9938d24023f4cb1f92451cfe514434c8ec110561d7480f4fc7916e3acc80f8f571f8e5644730931aac4f118423288871186052c92e82772d3e09c4b0c840d2c4e3f641f59629117607a428293951e4a3b2498b80d31d4a373c885816b23853b263d888bb1c3e3ad476455c9a4e65142a57d37d27f64e3aa85c6992a1535d63d08d74a9e722f445f920b29e61e8434694ae9e9b1e84278872e9d9322ec7648f4d2b91589e0d281a303ba59ba6f5d5931bd5380e43787a10d1a380a9abd02d26ae5422889c0f5227954e694695392bdd418698790609e77575c7d591751e76)) (q (ReplayFast.packedGroup 6 0x328c6bc915f06fe4ea4ade94110b76170c8ea8b0f230a55fc5eb930f2962486462894e1252e523c57b924cab7b398445e88bf067e09946ac88c52c8222dc6c88a3d29122afc74f8aaf203235e41bf915f24ba328c334803726425a3c4608f831fc64d341158c9121a20fdc83f8c152c2e2f0c59c91ef18a256f42bf921d26fa53fc5eb918f1b3d56f645e88bf04ca00dc990934d045639846c89641116e19a419f8d59118a28f4a448abf1d3e2abc80c8d7906fe47bc62893a91122497465195170f62149cb4788c11fc63244b14907f182a585c5e18b392cc24fb451693832afe4c3c994806b03423c3c87d91d51aca2f5ca5892c31cbe119c7aa82ef187a58f49d791a325c23bec959919929aa4f2c6149264aa4b39842c088b72c1e19a401b833f23ce5494b0995bd2401538696195592262573ca705219916e149c15d833f0f1a47f4892834d053e3c8c8a992191a7d367e6148d9f230a55fca5891e325864ebc8d192e11df64acc8cc94d527964994af6939b22ba4a5a6cfc8851ee1397e45e8265006e4c8415d83f7067e48649d38e5f01e6367c6ce8d991fd605b46c29016a6534fb46c888b70cd222f4132803726420afc9a6822b244e5a3c46083f7067e48448a98e5d2652467474596911d8a3b0c7c48699223e1cec9ae51ef87ee00dc1328e6123fa0a7c8a990d923de1604b3053a99cc222f445f833f04ca35644629641116e364451e9489157e3a7c55790191af20dfc8af925d2a2e1ec4293803726420ae4b4788c11fc64d341158c912c52535c1fb907f182a585c5e18b3920c6160490e90d908220a7c8fe8bd718a2463ca9294110b7647548c293a92bf655fc0f78dcd2632584c8b8929724a63a2cb1e93af285d54967308581116e19a401b833f212a479c32c96131d165a44761909d0b1e52626bcc8c5117a099492e8ca31cc2364433488bf006e4c8415c968f11823f8c9a6822b192258a483f961717862ce4b4296872006540cb1d845108220a7c57b8c292bf647f45eb928b2aa231448c7957f1af2384e2dd92a12b91590645e88bf04ca4d34115803726420cfc6ac88c52c52535cb0e9417242247b48ea964109024e9c0f7961300da5052b20c22b118a505c8f691d52c3a3fe490882bb057258a401b82652c824f7420893a905de0bf47095541917a0fdc7f5954128d135e660a9171161e22fc8f193af23464b8477d92b3233235e4a6a4d59917e22f42e288951e561c24460823907de49ac8fb8d58a85f231460a915f06e653fc65194392346556497095cf285d40ae7fc94dc9c27599c0f79612a10b4ca498c9084a9eb324446095cf2796414e82994d5196253d4709508580da42126f1d2112c254baeaad95492a7655627b8c8b70a4e3dc2846d62b00ea4232730ce6125d6230c139848b013e22146f18e8d0c2a07a40a585bb20564a84a189525116e39f496b94c3213241d4462819b1cae4cf26f1ce61110a159c97588c304e6122c6f188c52ce650b445f86f30296458ca5394c30cca2304759886f29f613fc7e188c304e64b5c2458e511e093f0e45e87a11f861ce4a2f919d297653cab39cde3118a4bac46182730916364445b95b92ce64c140a5964f294e2304a4090251cc24bac4618d910b76052c337856704e6122ca5091612aaa51426f1d2eb118609cc730848b0b7e378c96b8e37216e529c69d94751f9d42de73088c302963644975848b0cca38dc38485bf0ace09cc46090b722c6530ca16937f1f2622fcafa9611118557d645e95f50f4245f47b185e72a293f3e78888be9bc74bac461848b0e1239844428d910ace09cc45b866f1bc63f3c999814b294e38dc7df90ad0c8a4ef2999c8b71f9e39846c88de30cde1c242df88850ace230442f87bf2666530485b8e7f098e34e432293bb21393f3e73092eb1186122c38482731f9e230c24588c12806458c85b53cf918609ac9e74e619b22230c73088bb2986529ca2292eb0916052c139964f1182520445b9025917e4764460886f117a3e0cad685270de61e8470190251fa648547d99245233a5aac7d25481a5d609cc0ce81e90916027c0a581e5040207d416892c91e560d248ea9480a88b3984a5388c11f064bac46188bb03d2122c0a594c3116e3c148af9445117e476443794fb26be36349938fe51e521b543629535281d3ca697583f7006e0cdc0f4809f1ae63faaa22d4a71182511445b4e61a5d6230c24588c51c6e1714a3851d5a3aa2312b25d64b11853f6e9328fdb2bd93c467889654a5d74bac2e288951cc2230c1328f291c36230c73083f7029607a46c680372d3e0cfc6ad4e1b917e395488b915f1c353ca673088c304ca5a7c97585c5112a364445d8f2910c21bfc72a8f5b24a206740f4803707ee052ca5394a92986386ca508e3728de079446088b72bea4f6c336928f2016363497e9227264e44843f795bf2aaa47e474593e909e6421473d833f23a238f2794d2eb1e5222fc73088c304ca5a7c97585c5112a0fbc74c966d24d64c0c20881e9029643a2794cf2b118151be9758e6128de3ca27eac33f1faa3d9cacb959d27024c5c7d49054a9935324a9393592b394f869f088c29ab705c41328d5b21e943a601b833f118243a49f38d4b00da5a3407980c4a1d3230411c93e71e0e04440bb81891b2643a49744f03918208e41fb806b06063c0c79654378822) (q (ReplayFast.packedGroup 6 0x590483d826529ae304c5e18e61167253dca1b8af72ac6533ca3c93132bfe4f2c7538deb192651749d18c29186137ae45e8ec719463f8c8d192e12b163bec8dc93a31bd53e7eb20907b117a099483f94d718263984b0b8bc31b222ce44608c911fc63cac7cf8f53112e24ac2428c51232e590473088c11f3e3d4c2428c511256225c45e8aaf1e563244132907f29ae304cb0b8bc31b222afc59c95d320c62f5c9c8918f081a59d49fa8d6d19465aaaae9cbd71852574a8cbc8b7147a37b48319489230a2f5c9c88a2d2afe463c2068eeb2962328c94b91712ab2465caff8eecad571bcc83d8c292b8658e4b5593af2afe52c49619318aba739846c88abf147e3a7c965964111823e7c7a9848518a224ac44b8aaf1e563f8c648907b117a099483f94d71826585c5e18b39231e58e49d795d32722103465191a325c228b47bc8ef9256655fc9339198aba728fcae996411cc223047cf8f53090a3144648907b29ae304c45e961720fe463cb1c93af1b222afc74f94172596225c5578f2b1f0621bc3798bc316724dcc5168e870d0a550c77c87772afe3fa4a588f51258658ac90893e119464c62ae9d6411cc223047cf8f53090a3144648907b29ae304c45e961720fe463cb1c93af1b22522444b8f2b1fc62f0c59c95d3230a55fca5892c324ca4f2c99292e11ef24acc8cc8f9b274630c4aac958d252d3d4eb2094d71ea6590473088c11f3e22f4132925d19462abc1fb80371e563f8c6c8886f19221bcc83d907f29ae304cb0b8bc3157e2ce46a7941718a2384c1be8ff923da58ac9318f5115ee50143ac95791c323eacb2b8ef7241e4a2cabf92c317ae52c27d5d63d275e468c9708efb25664664a6a93cb18524992709c8bd2c8239844608f9f1a9e3144965826524ba324483f94d71826585c5e18d9116725a1cb428a2d2cea38646518f2b1fc641ec6149239147e19a4b1c93af23464b8477d92b3233253549e592652586384c7d54f53917a099446088b717ae398459c8d91157e2f0cb0b907f1f3e497451e94891c322abc80c8e9f0f62149c6518f2b1fc63244379907b182630a4ae18f532c725aac8af837d06fe55fc8448d91116e19a445e83f7006e23044378265066e53ec8fe90c927860afc14f95bb21b2131c2c08e07210d4226a588c51258642227a9ce611672364455f8bc3117a585c83f8f9f04ca497451e94891c3241ec6098c292c7222dc37995c3155e406474f8ca307ee00dc7958fe32d0e5a1451693832afe3d4c62893af23464b8477d92b3233253549e5926525862f5ca584ded916e149c6f685bb2542387ca194eeb9cc2364455f8aaf147a4064a448b391dd55aaeab391851bda57ba7a9ce61116e364483191d90a4e3e0c45e83370f1a4324aa18f53281e0afc79196ab1c0256ea7d5d1852afe2f5ca584e1997ae463a91cd3f5155e41ec77c9239155e4fd477c957f25862f5ca585239aafe499498793cb2c7248e2a2ecf9b234a4b8477d92b3233244cc658945d25213cfeaff93cb19264ebc6148c31253652b479f8e1919463eac8c15427a03257dc94b94269ddb4ebc776522f9cc2364455f9649116e4b2c51f8b3915ee57da6a7c4851cb5509eaac94271a9e48baac6caaf1cc2364455f8a2d1ada4b2c59c8af72bed48be917958ca63349949e59052a9af230c45e907f067e590473096171786364455f8b3904ca5a3c01b94d7269a4c844608c91244e08ac17f82f305723e0c7f18c3d263228f4a4493dd118a58a48f794110b76170c8ea8f55230a11a423395b52afe30a465195fb03de4c3c5eb94b1232a2abc80c8dcd252e40b4af6919f23464b84b0988972cbe3bec8af837f256648646c35613916e3984180833f20c61604b0980f321f547be45e8037263222dc73091ef067e5904132934d060219a4b3093ed21f65a0c17f968f29ae4f7446293272cbe224c44888970a4e58a43d89329034235948ea901308ce397a6c3cd87233147be45e8265269a08acb20968f067e535c01b932126324f744629327112e39846c888b70cd20bfcb2f837f23de314491388c110de457c9e1925d19462afc51e8aaf203258a474f948905e630f47f18f83057e324486883f720fe585c5e18b390b0215fc86c8eaf08222f5c8c78f530eea492cadd8de7251a509499a8dcd2ace2c3c51692972afe41e4ae08c2929625424ac58efd1c824ebc71753279cc222dc293866911823e0c437922707ee00dcb07864f23ce485c32c816f2c264c9c74595170f6254f4761913aa7bb5a3c79588c0a63322f4132803726420aec15c9641269a0c0417982ff04560cfc73094171d524c64462961d2c5247b49ee91d509024e9c98b966703f207bcaa05319912a5242a92d32325f552462e294911ca95906b2088c29dd72c3c77554c99862225c8c18fe32535590645e826520fe22fc19f8c151cc2585c5e18d91157e2ce46ac88c5155e5a3c01b83f729ae4d34b1488c126423f8c15c9641116e28f429387b12a2e522480c94c9112e1204495848520c631442c0930b17ae4674206918f19465494a0885bb23aa4614afd93a72afe37340f794b122e24a5c98c95592262494c6149182a99339846c88abf155e590451e90191d3e522445b88bd04ca22fc01b93212d1e23047c18fe3269a08ac913833f21a20fdca648c911ab22314b14907f182a585c5e18b3924ba) (ReplayFast.packedGroup 6 0x4f3a842d3a32109378e9328de2acf7468c755967aa6274c4c82c54d7a9ae22ec2dd8f4329ae3564adc88b69e8753ac7a193ad117d400e461837f20053566a6b88bb0ace22f4461826507ee00dc33285bb1ab2445c44b893f23be22f4a6b88bb222e225c6af893f118609946ac94170ace0fdc7c18e5d0b0215fca33921b243a43647fc95c71d06489cb0291249cbb22f47308d9129ae22ec33288c304ca35641fb80370b76598472e86572809477e46091df06ce37148fa9220a22f22f4a6b88bb0cca230c1328d59222e353c6288a2d2842304c75788c106ce4734b4a946719462bdc7308b3929ae364455f93f51bb655fc5e188bb20fa2c34b3a924d291e45c445e8c932c2e4c3c5578d6d2b7256dc83d84ff147e58f497693af299e51e498995ff279630a4a6451cd918622f47308d9129ae22ec01b83f704ca50843328d590b765984a1194058cb222ec2b386650b761bcc9e28f93244217942f19273207e5012757d4211cc222f4a6b8d911ab200dc7c188bb0b764cdc2b388c304ca1994adb952b110a3e4c73d92012a861a6c7578581239a24ac6d1919d081a49ea8e6c8c304ca0fdc6af921d23993abe45d85bb266e3e0ca958e7b0d0a19942b38f930c2648049e28eaf10de3f14b309409251242cc32c903ea8432f0c73088bd2c2e2ce4a6b8d91157e22ec51693f51bb655fc9878aaf1ada199446182651ab2445c6a78c5125960fdc01b907f0b7641f4586833f21965a3c8ef934d1cba50846488fe310de0bcc31c93230a4e2bdc5eb9081187a531451f94b122da4bb498e9297299e4d5c83694cb2b8a4ebcae791bb27963c5e9d18f78a22f16ec44a8d3926aa445c90b8f169ab339846c894d7117e5a3c4608fe3117a230c132934d0456324419f8c151a9e3144a0b907f2c2e2f0c55f8b392b723564adb8a3f1eae3a7c6ed957f261e524c44b8d5f19462f5ca5894e1252e4e24a09902aa9272f0c73088bd2c2e2ce4a6b8d91157e56e451f8e9f1bb655fc98788bb2b6e13fc4618265117e0cfc6ac968f11824d341158c91006e432c60a8d4f18a24b2c1fb8aaf20fe16ec83e8b0d284228b49918af7292653148b68bd728124c748b895f9252e1604836913123ba4ebc829947b1945397673094d7117619942dd88bd2cc25024754806d00d63972873d2cb117a39846c888bb11860fdc557907d161a585c5e18abf1672508451693230a4e4fd48bc8af7298a28fc6ed90e7291e546498e930f22e2533c81b96392626460a82cd5ff27963a9c98c9059230541a661893cb2535488691086f31f263cbc2f190689ef33e6c7bc53c591264f12756c8951d59477e46088c306ce22f401b83ef067e477c11c84571e0653341348ee52aca47ac6dd8f21011a4bea842cea72b263de67738f789bc74ebc883d3cb234659eea6a8f79a5c23de28d3cea72b26469c970967b1df5524e45e8037269a4c847879493220e378aa10c8bd067e398401b86650b76479c3279421210a5052a6bd4d7118553f6a7e954523d93e7e5168eeaac834f2ca6a8f79a3324acc77dcefb112e3de2a6bc8bd04ca41fca6b8c132c823984b0b8bc31b222ce483d86f31f3e396c45b8a3d1bda19a429387b1266252248c288c52afe4c3c55780371d8e225c8a38479090a418ca2991cf18a216045eb8a2d29623bac57b92c3252e422cb1e95592b1657fc8dc93cb1d4e4a6c7c695b52822479a763c8bd1cc2590413286f31f3e396c45b9331118a0d9c01b8a3d20fe535c609961717862ce47638d3b29ee540c6518c29080e1044947844f08a608b41c883892bfa324c6588a2d2472314419b91fd053e483272dc8bd1f3e0994b2086f320f641fca6b8c131cc2585c5e18b39006e505c72d85270f62545c99888c51a9e3144ae18897228e120423c90630f4a1e8c3ce9453239e1604b4a8bd7283a0ae4651918f2cea4fd48f6918d15ee4a2cabf94b1258658f4ada8c93275e468c9708f7925664664a6a93cb18524992ae1c8bd1cc23644b208e5b266223146a78c511f3e0d9ca8b85270cd22abca0b803707de09946ec86f320f6535c609961717862afc59c94f72d0a54bcb4395c3251e4d24116889122922bdc8f6962b24c6595c7a8931d2cea35b4a0295672aa21d5c3a987552afe45c4b10930f2c7a2c3cab155b5918a00dc1c88f8d1eaa07bcada5331a3b2149c37985c5112a2184b0793309cb728b445e8e612c821bcc72d88972c5e353c6288f5b1b222afc51f8e9f155e4b2c83d94d71826585c5e18b391df248bcabf9171261e58f4b1b94d718262f0c73088bd2c2e2ce49658aaf147e364455f8e9f1df255fc987964120f63e7c3798e5b112e58bc91791712c7a353c628847909023d6c83f8fe317ae4a5caac8ed7194630a48c1563799264ebc57b91b19cc22ce46c88abf1d3e3be4abf9171185249949e5929b18622f5ca134ed786ce505c45e803707de0994234840d1dae413c8f68075011a46c422783912c6e419c98b95de9cb728fc9658f9f2c821bcc45e826520fe535c6098e612c2e2f0c59c8ec71cb6328c6288deb1f3e34eca0b88bd2c821bcc1328e610b8a2254430949124a2395493593ed29ee592c20384112042484490b955f23da01d4b15866d274a4aac07480e701624c5ca7493c69bd723141b394f71852540c9478389072232c46498a2d2471558e7cf88c5117a))))) (q (q (q (ReplayFast.packedGroup 6 0x5a3c60988bf20f62f0c73088bd2c2e2ce477394d7155e400c516870d1ee24b2c9fa8a3f1df255fc98796391242314421a907f1fc62f5c9179084a847324c9d78bd729624b0c93293cb299255649179296a53b30a479a968f182622fc83d8bc31cc222f4b0b8b391b223b9ca6b8aaf1186400c516870d1ee24b2c9fa8a3f1df255fc9879639278a248462885bb112e4cdc21a931f04ca00dc3329695253a5024ac194230cb248bc8b892652796456499588bf0cca21bc7c18e7b0d0a1a6c85992ef0eaa1d4c3ab943d20994cae57b91b0a0073cd4b4788bf11860d9c7308d911dce535c38688bd006e19942dd826520063914a7b9661281246749478567278a3dc432b86590b4e489c6d0932b1c5653748598d63126e41948e8911a9e6b398477385bb1e6a225c9a688bf263e48049b58f84a40323049a688bf10de41eca6b8ee71cc24c7c60988c31e6a28b49fa892118a216ec44b9337125610d46488c29155e1c3445e83f7006e1994132907f2c2e2f0c59c88b7147e4b2c77c957f261e58e49d793c51f0648045eb8e7b26321a14aa18ca3081a368c9859217253a3f14a0494230eee1964859946320994c669fa8ef92afe30a4a5892c326314d36a6b8f351242314421988c31256120423c8435112e2304614870d117a00dc773826505ae0cfc16a934d29a2432c16e904f182a30f42068ca31fc63dc499090e69e6b32444608c2929ae1c347308d911dce19942dd88bd1186099483f961717862ce46af90031946221479593c51fc62f5c8c78f712596505c7858f35117e304c628931f20f658e49d791a325c23bec959919929aa4f2c93292c3296255fc707943326d64a8481386131f0a4854ae48753112220ac8374e0f9b222abc55f8a3f1d3e28b477c4f71910a22dc9508f709dcf3b9c73094d70a4e22f44618b0f1176099483f961717862ce46148e0f2d1e22fc60986fb20f61ec49e78897124210d423c8481228e418c62891d1239e1e8c3ce8bd72d2a4d2c15c918f2cea328cb1c918515ee4f14abf924d231a43c29e7d4d71cc23b9c707968f117e41ec37d8c13117a230c1328367185222ec83f96171786357c70b8e45279e53dc0a6906318a2101ca1b8411251e4cc46d091ed229246446b48d6328ba39846c8968f117e4cc46518aaf20f6304c45e907f2c2e2f0c55f8b391fc60e44b3a8bd72466461470c957f2c7235b48428f9f1b9a4c5c568815d209151766498bd7231e58e49d79675161e398459c91852afe52c49619265279651749d18c312ab24a5ca478af7249943c6a4790849c1f3b9c45e88c307ee099483f94d71cc2585c5e18d91157e2ce44608c911c1e225c490843512563144831930b155e10346518bd7231e43c4a688c132cea4bd46b696aaa1e3398445e961720fe230c1328d911c1e24ac1fb88971dce535c4909063261600dc38687b10a4e451c8e88bd7231e10344608fe3194643c46288433090211e421a8c2911762f0c59c88bf182a4c8416e8a3d187a5224b1c91852afe42145168eea9c1f32444608c29117a230c1fb803704ca41fca6b8e612c2e2f0c59c8d5f2006328c7f18f2b1c1e41eca688bd71826463cb1c9675230a55fca5892c324ca467c8d192e11df64acc8cc94d527963144b57833705b60b6479a92b121920a848a94e0fa9ae2abc45e8d5f11823984795870d1fc6328c46182652006324401b88bb20fe585c5e18d91157e2ce445f8c1505a20b5c19f82d518a2432caf194dd22a6383c51e915f1c322f5c80c94bd1b3d5346173934c9dcf3b9c64988bd1186535c45d88b729a211e4240892b08664c8460988bf1242314421a8bc31cc2585c59c8d91157e28fca4491852afe4c3c587907f185241ecb1c93af155e4064a4f958915ee4932a4fd07b22e249949e5929b186255645eb92969dcf3b9c516922e9dcf2abca6b88c3117622dca688479090224ac2199321117e41ec5e18e61117a585c59c8d91147e52248c2957f261e304c61496391242314483f8bd729624b0c93293cb1d4e3f8c21a92cb161e4a5caac8c3127463b9c9708efb25664664a4f91bd236e562c51694ef9cc2364459c8af720c14c86a0b88bd07ee00dc13282d7067e0b549a68f0b2642484417282dd05720aecb3394ef1fd553465e18e61117a585c59c8d91157e28fca4491852afe4c3ca6b88b70e1a230ca0b83f71176099483f8d5f2006328ca688f0b18a222fc6098c2920f658e47a188c119260d9c6ec8e171c8a53dc9d7840708222abc94790191b4248448f6932b1ace358c6a694d7117a17142168427112a34e490b95d924664124a0090d29a9b2f5ca5892c324ca4f2ca6a945d234a4e8c9708c311df655649599297233237346588cb3103e554a7a1c8c3116e505ca6b88bd04ca400c78588bf20f62f0c73096171672364451f9489230a55fc9878c13185258e4a688c511abe328c58788bb20fe3f8c7958f43192253dca1b8bd7210a523c57b924c9e8739846c888bd116e230ca0b94d704ca400c78588bf1abe2ce451f9489230a55fc5e1907f182630a483d94d118a2328c7f18f2b2c2e4c3cb1c93af23464b8477d92b3233253549e5926525862f5ca585085a2e24a5c9329559279630c48424f7f9efe3d0c9928c3125c24e8c6a68efaa20f49948834f43955e2bdca13544b91860b9c16b82d528954f3e4618367292e) (ReplayFast.packedGroup 6 0x50a47a04f2faa06113ca74931703de51a60e29468acf7467cb3d4f37a73222fc379968f0f4239846c8866b0cc6251c7c195ad217649fc905868d10de48dc9b9938f1fa652e479b8f51248a1d6c7158f2f1056203c412956d1d1a15742ab90ff215e16942f194e30bb637bc84a8dc1112e0994a7b8d3b251e0a0c11a822d21e639f29cccc29282e4e6446083672b0e225ca6655878cda19a4b0e9399282e561c46083f108ae0d9c01b833f04ca08e4ab282932cd657c49dc558797823fc4ac38bd70de623041b392cb2cf20d9c9aa8d39291a4e7c908963b045e4a3ab3cca2d2b9638d4b3c8e61167236443328abf0cd228fca4491852afe592458791792b1258b494b935715ee5462b3ccca318a2324c83d8e61167236443328abf0cd228fca4491852afe5a3c5eb8a2d2c924b2c58791792b1258b475f918b24de4b7c9d788c124ca37849e58cb11966532440f83c310420f14b3c9553288e2abcae0955b2aee2bdc8d9553ba05a54eca845587a73223041b394172b0e225ca665587a82e4e64460961d0cd219b4ac38ca320b638d2ac3ce61167236443328abf0cd228fca4491852afe3054b478ff1145a59249658b0f22f256249cc9417208e2f048b88ebf23164fbc460836719263144b0e866d20b6572cac79639275e49949e594d5299246949708efb256646646588cb310420f14ac354cd912a572aac3cbd72b0d411e46083f108ae0d9c19f82650472411ca66961b1c523c2c98a558f9182324c7f88c511cc22ce461e8c3f27361dac6d58bd72aae3e749d791a325c23bec959919929aa4f2cae792eb15ee563a82dc8c107e2505c22b83672d1e4d5469c887d0e12523469d905b2422424c7bb8f0b045e47a492e90c72d0e0444872936f24b20a94b068fcd2a45541e6c5963917ae541a9cccc291cc24e6444b968f21763cac7f18d911fe23144b0e8b390cca2afc3348a3f29124614abf8ebf23162c3c9658e95182a41ec3798e0317ae49bca0b8fdb1ff2328cae58c91155e4064a258bc129ca19ac3318de5261a5584a1c91f91cc64602a72d4b1232a4ebc8d192e11df64acc8cc94d52796499481692972b1228b48bc4e959cc24e6444b8d912d1e42ec7958ff118a25874336914f167219943348a3f29124614abf8ebf23162c3c3358663282e58a47ed8ff91946572c6488eef220e3a5457b924ca30321dc8c0544b912e0fdc132944b218e493cb2f52dfa32a4b7ca724de1a4ca4f2ca6a919925663bec6f091a3275e44c496f92dc9d2b398459c8d91157e28fca449589155e4062883cf2b1fc64fbcb1c8bd7275e555c8834eefad1e30f461f939b2d523b8477787610eca1dac3b48e951056203c4128d611cfe4c5c4678e9d1d1a501c0c7804100624382ae5cd3b2b954e667c1968f2b5a4dcc7f89399185239846c886650cd228fca448abf1fe228b4b248b3925962c3c8bc9589230a55fc75f918b24de2f5cb1494171e565874336914f0cd6198c60a91dd2aae38d47ce8ca315ee3984b478a2d1b224b2ca8c8c51167242ecad68f8326e62f5cae693cb1fc63cac75391a325c23bec95991992b262afc9cb90591cc22ce4b478f2b272e42ec8eb879f2406399a82cd6a10d6e4df48478aaf0f5a41847c592eb1cce41646188f4f067e54128eecc151cc22ce46c88665157e19a451f9489230a55fc75f918b24de30a45eb968f1fe228b4b2492cb161e45e4ac495571f3a5874a0b8ff921763cac7f18c510cd6198c64893af23ba01cca7a8ca315ee38445e0962317d62fb46f2930d2ac2369cad186eb1ce221a44088e8d1d2d53d66488c29234653d497092eb1df64acc8cc94d52796499457b958ea3bb3fc46288c151cc22ce46c88665157e19a451f9489230a55fc75f918b24de30a45eb968f145a5924ad68f8326e64b2c58791792b12555c7ce8c91275e5874a0b8ff91e563f8c33586630cda47746488c29282e3fe4b4790bb1e563f8c7f88c51161e480c7db8ca32002500c7858e7926ca4ddc9e68bed1782489c94b90bf2bda556441293cb18623bbc78b51ddad421adca578aaf1f6e328c80094031e164774b2188c0a3bb2bdc9bb90611782556c9759537186247747a78f78a7331e84379868d10de5a848478fd31e9b450c39b8f4ca29f1204208914ea72f4e5c9cc8d471bca41fc9c08e9d1782533c94b93129ccf5a3c7308b391cce4bacaac94cf252e54845e08e9504ca586c7ea4e679fc630c48c18f4f1dde563ca9b88251ac22f0474e82652c3538d671a82d51e16484473355cda4ca573c9758af72b1d384620682651c21588e94b95ed2ab24f2c618932525c23bec95991991f36588c7a74fb7992230a47f18e611672468ca7a92e125d63bec959919929aa4f2c9328af72b1d3f9e7f382d5087e3eda7f3c4691fce573495a4fb79f6e3c2a870d0e1253e448a7edc40d06e6354cae6963aaa0f556ca8392eb1fb630c49e593a3234d38d671a8d41256b4ad48f65377a6ee48449f05497890a525c9534dfb916e131c6fd909cad1f5a3c77388c50b8a53aab47c8bf2d1e2304a6b8ee7118a1c4c8e24ee79cc23b9c2dd8f352d1e22fc98f9003112e585c9b58f84ac2f398477394d70e1a3dc49659003145a4fd44908c51086a3cd4b4788bf20f6304c45e8c29155e41fcb0b8bc3167228fc77c957f261e58e494e8ca328464a746518c291e6a)) (q (ReplayFast.packedGroup 6 0x572c4608fe31946324444988911fe2314461496291e6e4b2cb478b392cc2195c5578f8b1df255fc8c3926f1dde441c57b95f6a20f441cb168de1182a380ca258bc1252e40b49869561287241348c050979dde425c312855d102a16ac8c95041840e41027a6c9610d1a21bc7a6550b9cc23644b3a917b2d1e3f9c44b88951fb6505cb0e8ff92b9623047c18ca31922224c448893f1fe231446149629157e2ce4a8594110b76170c7ca8b0f23164614a98846708c655fc60a8dd71cc22ce46c89675157e4614abf917b23162c3c7f183f717824c3c8889639275e468c9708efb25664664a6a93cb24ca45c45578d6d2b122bdc9264dd79fb2051c849963b15ee101c92694f9155e35b4ac49106aa1739846c88abf145a4fd4b3a968f1fce225c44a8fdb282e58747fc95cb118256b47c18ca31922224c448893f1fe2314461496291e6e4b2c59c966127da195c5578d6d2a16375c35b9531182a576c79b8e611b223f9c44b88951fb6542c965961d2c5230a47f88c51282e3fe444995cb1182324465196610cae24fc55781471fb25a3c8be819f1f2a119c23188911dde4b346f78f2700722afc76f8b3907ee2f0477991ad0d6e49146b693ed27ea59d495e870d22a22bdc945957f220e554456892812bf616e4749965d11a23e2c74b9578a57b39849fa967518a25a3c59c8797257a1e7c901906500da2bdc945957f220e554494095791c1a4982966c3f72d1e1adc9668dc1147e30546e455dbabc6424c78595db2c76540c20884511dde2bdc9458d492afe441cafb9551147e57ec98e940f00725972a7cd6a929f23bba888d6a922223bbaa98c6f32a61542e5168e611b222afc79b8fe7127e2abc6b696610cae4fd4b3a8897112a3f6ca0b961d1ff2572c4608f831946324444988911fe23144614962925965a3c59c94af271e4df4a858e611fce225c44a8fdb1b22505cb0e8ff92b9623047c1937d2d1e4e3c49f94af157e3cdc5578d6d2cc2195c76f96751946324444988911fe23144614962925962ce40cf81471f2a46b47ec846707ee3bbc5e08ef3287e3fbcb1d8f1f182a36946e4543f9cc2364455f8edf16720fdc5e08ef31ada59d46288c292d1e1e5c3d08c151b4a3722a85d0931e1658eca818411249e3bbc57b8c1525163524abf9107271257dcaa891ad147e542caf74f1f9e3e4a3a6d2ca3f27d614042f18da51c922bdc8c295ef2afe4fc26e4ce611b222afc5168edf16720fdc5e08ef31ada4fd477c957f220e2bdcafb53f1aaa2441a7f3d61d282e3fe479b968f1cc24d2483193230a5614b469c8e8d1182115c7f3848127e2455c9b48dc9282252ac74395e324223eb4b348dcb046e3a8c73e82e1287e06c47aa4dc99cc23cdc9a4932320c64da446083f108ae5874a0b8ff92cc24fb46e482d504e2576c1178fff23d2510c79091c31f42058c86d4dc991820fc422b961d282e3fe4b1495e3242247b4b34810f1b9608dc7b6817502de3a8c73e8dc9016e599a9f8ce61282e58747fc8f37269234e46c8968f0a5614b474688c11c6a328c22b8abf20c63fc451696492b6259d451f8c5118524b2c59c8bd727e250442dd85c129562c3c8c2937d1fa63a1c34d954f2afe3f846a295e32422562493787a12cd2372c60a9047244e08dc6d39557178244949438f9d2b1e3a247b49084a7e32f5c73094172c3a3fe479b93491a723644b47852b0a5a3a344608fe7090238d4651845719264f148318ff1145a56c455f93f5147e4c8c6288c292c524b2c59c966128764fb432c8aaf28fe3be4917957f27de58b49f88fef1fa63a14af18f0b1eee576c0888f2115ee494c73e91c3287e05940fc8ad11f72459c70253f19cc22ce49658a3f145a4fd45578ef92afe5874a0b8ff92d1e14ac2968e8d245e58b4ad893ef264651fc69c88c11fce120471a8ca308ae324c9e28ff118a230a4b1493f11d0a578c8498f0b1eee576c0888f2124a64a1c7518e7d23861bccaae943f182a45c40fc8fb91bc13816a9d8de0a7e323041f884570a5a5874a0b8ff926fa4dcc6a28e872bc64844b34810f27e13f9eae588c09c6b38d49aa8fe6accf0cec1759666a29f2304746cf83271d54eeaad953aa73358b4aab8de09e6f30a479b88c107e20d9c9cc88bf0de65a3c3d08e611b2219a451f94890cca19b455f8b391d1a225c44a92a3229e2abc80c8e051b9a2b44940928d02b654e42798f309d1b3cdc460836719264e6445f86f320f65a3c3d08c131cc22ce46c88665157e19a451f9489230a55fc75f918b161e4b2c7468c5117ae49bc51696392c9245e49d795892aae49949e592e7155e4a44af2929a9c0b314479b8c93273222fc83d8c131cc22ce46c886650cd228fca4491852afe3afc8c5926f2c724ebc5eb88c1161e4b2caab9265279628b4948514f912e0d9c8a78273069e024ca1895a7292e58eca1f8e052cbe101c198908d089e53a48a4931703de5a24a348e7cabcb30c497595e5296d4a465578e611b222afc59c929119463dfc6af8bc0a52353548d292e11df64acc8999291274653bc9758c30a5cf22fc2e293551a7221f44308857273e4b9c7a094292c753a3679b88c106ce4e6445f866d229e251c334968f04e612141a780932862569ca4b963b254e50fc702952f080e0cc484692112d1239f47468d751e5e22fc37987a10b8a34e443e88572836) (q (ReplayFast.packedGroup 6 0x30a46f185bb161e46148bc957f2b1249bcaab963924ca4ebc9e592909bc73a7c5eb93c5117e1bcc83d87a118262ce4b30943b0cb22abc8ba92811df2412cabf962d2aae49bc96f8de2a5034a047c84d5f9cc23cdc9a4852d0a563644b47961d117e4f146af86b50f023f4ca5585632cc250ec32c94611cc23cdcb30968f2c3a22fc37987a12b2a37743fd87f90e9d357e7308d912d1e3cdcb0e920b1182569c62888bf0f421bcc1b392e72a3a28fc9a493230a5a28b4ad88d5f090210349e283f125963f84ab887ad26d252ac614966e9abf4b2c7308d91157e28b48b58e9f29122f5c90588c11926587445f907b18262ce46af8af7178257dc945957f185249bc8b8963924ca4ebc9e58f7ea8c341347159460a6d34da446088bf0de65a3c3d08d912a6a1a043fe87f5294a56442cf85a70eb21d547d08dfd2a223f5c07380e301d239f47fe914529d159be55f8e9f17ae324c45f907b18262ce4b308659155e3be4abf926f2c724ebc57b8b39157e3a7c77c957f22d622fc379907b0f42304cafb955724ca4f2c94d8c3125d659bc7c89166ab4f5a3cb0e920b11824f141b388bf0de61e84242809304e60d3cad38fe71a765a1cb1d93b5208254bc20383311a7222443c6965f089e53a498b8e9103de4ec49478f51244e43e4a52956d292a39948264d399cc2364479b920b118241041b3934920c614ac2968d392a06113ca74931703f23e8484693f92c023d2c923561fa44e38aca52566fa50259ba905d61d2d1e482cb0f857f0afa4e3ab0fd61d117e5a3c379868d294a1d4cb0f920b24fe42ec3d08f371b224f147c195ad1d1a3f4c9b992452be647e42ae94070b4e464c415862511a159be55f8b39155e459a7f3c327292d5876b0e92cb2d1e39846c88abf167230a47f88c511fce16042bf857d155e505c7fc966f118238d49518e45291a328c9b08a3f1d3e2f5c5168ef9245e554cb478ff11fce15fc2c0961d282e3fe4b3788c1254659648ab857d26c252341f8845726fa3cdc3d091ed0b025874a0b8ff911824a8c22b857d264618e49b9936929fa3a1caf196691b9608dc17c8ea2a3db4e7cb50930b0d6a4a3ca558237045e0c0417982e723ce578c8f68f55021e51640d792831aad554ead8957f27de305451f8c9311825a3c7308d91157e2ce491795572c5a3e749d795531926230461e8c3f273641ec3b590471b56568c5e091a3252e4b84af69640aaa749946f093cb196232cca64881f07864bacaa98af722cd59667308d91157e5a3c7f3857d1fe215fc2c0961d282e3fe4b3788c125464d8451f8e9f291a0fc422b8aaf26fa314461492cb1672423c991852b0c724dcc5168fd329fa3a1c34d8ef92b6248bc7f096591a8a3eb4af1957f27de1e8408d9669021e30548238af7046e56cc5e08e7d23f645c474492c723e20bc47ce9549187a3cfab37d61d282e3fe47308d911fce2abc2be857f0b023fc46288c292c523cdc965968f157e2ce485d93c51e563f8cad6938f26e652acb3791570f621eb47a68a3f17ae3054a4490192a665a1474f8a2d1df15a16abf918724de5a1444b84810c9e479c51686571dde58e477a8c911c6a42f4651955723064e645e08037067e09946ae93b923820a6c9f35399a59639846c88abf16722bdca134ef5ac7228b480c8ff9275e3bd45e08e1119462bdcafb93989deb52c477a926527964c949708af71df6509c8355685ac3a505c7fc85812c523914b428fd9208232445e083eb29f23984a998b391de63f6c6518fe3261e52c48d693891c9159be7308d911fce15f42bf937d2c3a505c7fc8f2b2d1e56b49b98ff1211e225cb378fef2ca2493c60a938f27f62abc55f8b392cea4fd46b695672c3a505c7fc8e611fce5a3c2be857f26fa56b49b98ff1211e225cb428bc12cde2f5ca588b391dbe3bcc9878fef2ca210442c08fd907d63cac7ed8ca3254632447f193c52176314461496291f2a067c9c48f0b22e239da7cad61d282e3fe47308fe72d1e36442be857f26fa56b49b98ff1211e225cb428bc12cde2f5ca588b39157e3b7c7798aaf1ada59d47f7965108223cac7ed8ca30b024a8c6488fd929564e3c9e290bb18a230a4b148f371f2a46b42318af71d264444afd93f09c9345c46f054f99dc253e2927d24f251e0b9ca81566f9cc236447f3857d2d1e56b49b9857f26fa4e3c9fd8aaf157e2ce4b3a92f51ada559c7308d911fce2abc55f968f0afa15fc9be8ff11fc235b43d08c152c3a505c7fc95ad26e6423c44b968517822ce4b3a95331de61e7c2c08fd907d63cac7ed8ca3254632449c794ab1fc64f1485d8c51185258a479b930f17ae52c48d6819f271259bc7859171082239daab3d57f230a559c44285031c9257ba73bd5031bc21144a7c51ad9cc22ce4a998ef3261e3f6c6518fe32c3a505c7fc96292d1e3e548d6846708c64444b1c93af23464b8477d92b3233253549e5926521be4b0c2b385031cee18427f3d68f1fce225c73088951fb6505cb0e8ff92b962304ad68fe3194632444498891127e3fc46288c292c524b2c6c88abf167228b48bd96752a16455c3d8877f147e59245eb90411f1616eca558b0f2316461492291792afe5624937962d212e3784a9d8aaf15ee41827c5cfe7112e542c8ab904117ae39846c88abf145a1ec4b248a3f0f5a258476f93f5112a3f6ca0b961d1ff2) (ReplayFast.packedGroup 6 0x16ec2b38f932a565a3c13984851fe248dc2c0857f1c2e453a91bc8bf0de61e843098567278a19942dd96610cb2178c91b88c106ce587ab0ec8c32d1e3984b0e88b70a4e40642e085c31fa6572ca598d532032572c379968f0b82587445b85270f6258d49c294971b225a3cb0e88b7203217142e085c31fa6572c29396351aa654a41b386f30f624e1472286692b5e4814a559411295a5a3c73085270b8258d43d88e4520c61e8474386811e9256ac7ab8f511a7643f48a454aba95649142648d752d0e389aae5cd5306ce398480c85c10b8a587445b85272d1e22fca9495cb112e4dea6a9cd912d1e587480c8d53118221bc34687a1217617042e18fd3116e149c33487b10de6543c9c288930c8249fc2e085c31fa622dc29387a12a1e190444987b11d7a230470186f310de1a3485d85c5282219a49c78ec31e4613247938e3b1c564f5c2ee942b240e3f7c8af8f1f218d49fe93f94b923924e3ca158f230992209472c8f269aa7398480c85c12c3a22dc293968f1aa6225c242937a9aa728b46a9968f2032170446085c3117e50449c78e812c3a3afc1be837f1ff248a47524ebf9cc23644b0e8a3d29123afc59c90190b76462c8c2957f2d1e22dc2e088c10b8617149c78a2d1dd64fbc293960f17ae597a6a9cc5117ae39846c8961d147a522475f8b39203216ec8c591852afe3bac9f785c5117e50446a98ca315ee3f8a80cce611b225874b4790192cda22dc9aa86690a4e0fc41b387a10f621bcc9c29147254e58ec90995cb242e467494796611bf6224444992270cae57cc2ae961ea967225c242960f296559b6b36968f203223043468e6121761e846c8961d116e19a429391d90f621bcc8a393852a2e3e0cad68e8d2c6a3e1490a84c92cc23c9c32b8e2b294a39ec927963aacdb59b446050199cc2587445b85272d1e22fc80c836726aa54a4ae588972c1e51f49b055cba4760534ae5535586ce19a49aa8e4522994066730968f118222fc6c88abf2c3a28f445b8aaf20325224a998e9f16722f5cb36934922be24ac1b98ca31f0656b451693832afe461c93794991cf6314457b8fe2a6933984b47961d116e3644460966d117e2f5c55f8a3d155e4064a4495331d3e2ce49a488971fb6328c51693832afe461c937965f18a22bdc7f15349916e1ec446090bb0cd2149c9a4960f28fa485c3279361090a0b448be91511d363a34ad694af27d61404a248ec31f82178c2f592b90b1e160ca1591931ed539ee1bf837d116e1ec43c68273245239ec74185011ff24844a9f90109cf70cd47308669242a39eca0796611d0200e49f68f0ca93356b445b95171f061ec485d85270cd24d24b0794490b22163ca578ec329313f8e7308b391b222afc51e8e9f291222dc5579019270655fc4608fe31f061ec46148c91182a149cb478f711cc22ce46c88abf147a3a7ca4488b7155e40649c1957f182a5a3c75a900f1dd6422c27e939a9ee34df4a578f711dd6422c9cdd62d2aae3784aad939b2b465382b2fce611672364455f961d147a3a7ca4488b7155e406451693832afe230445f88971fb63f8c651889318525a3c85d8c912c523054139833505a21e2cb1d965f1ee2101c20884511dd62bdcaab908b1f3a4bac61895cf2cf630f4b548d7d05ea233c40788251ac207bc74e803101f243eab36c8952cd95876b47961d117e1e84379920b11820d9c1f88f370afa54747f786b51fa6484c98593732286370c8a38737225154767308d911e6e2abc2be8581241623041b38c932c3a22fc379907b2d1e1e8460992cb157e2ce472292a3291a1214a8e879118a259d451f937317ae4bd45168681185256c477c94a52afe1d643aa926f2bde58e482593af2aae49949e5929b18624bac57b91669e6f39846c8968f1e6e587490588c1278a0fc41b388bf0de61e846af8897112234ecad38fef0d6e1ad477894ab2cc24a3c32b961f0ac63f4c74184f12c024ec46d0952eab4f28b49058c932b4e3144b0e88bf20f65a3c4608e611b22357c44a88970f421bcc7f08c29182659d4b568a3f1d7e2ce48ba85bb23162afc8c2957f24de58e49d78b0f278a22443d6928117ae4b2cb248dcd2aae49949e59290a2eb5a3cb0e920b118239846c88f371abe225444b88bf0f42569c3798fe118524f1444887ad25025ab451f8abf2cea54cc97a8bd718a20d9c649907b18264b2c59c96610cae2abc51691751df2412cabf91872c5a555c93792df24ca4ebc9e59291264a2c3c97085671df6587c959826523322f04a6a8f7f1945357e6148e611b225a3c79b961d241623041b393c51abe3fbc9a4852b1fa6158c29686b5295650ecb3086592c3e22fcad3951d145a56c459c92cb147e2afc74f8aaf1df255fc937916b0f421bcc9738c51192641ec609966f2c721d4c9d794a515ee1b0cafb8bc12361587e45f86f32d0e58ec2d3961f251d357e6af8ca32c3a22fcad3968f1cc2547451695b12596364455f8a3f22d6522479b93490a5a1e84379920b11820d9c9738bd718a24f14649907b18262ce47f087ad1bc630a4b3785bb29562c3c8c2868122f255fca52958924de1d643aa95572c7257bc93293af279653249758aaf2b81378e730968f2c3a22fc3d095a70de63f843d68d5f1946547451695b12596364455f8a3f22d6522479b920b11820d9c9738bd718a2324c83d8c131672)))) (q (q (ReplayFast.packedGroup 6 0x22e27f8c8b5117e3fc445f88951eba4b2419482cf05a63874139921111820fc46e3926b21b94b2645f92c9116a09ccb2a93750a06174444a848b266e36fa964c8b91e5622fc45a82732592225419a88bb1172364c2e2932f25f601acb4d94851eba23041f891f726e239f4ad98111028e3dda997c8b50126039499790950a4e50c2964c09309060d4496452fb916a024c45f833511724beca428f5d04e60d3c964847d23ce23047c085c52d362254a438f151b6a36dc73e51e78b8a225442f94869ebb22d438488c52c3a22e29bad375118a3d742e288b89ebb3d7445b86690a4e4dd44628895116a479c90b87090f62403c85092f7117e0cd491d9375213548ee460926b247656cc7d18dbf23ee0cb4194927d1fe6487c75b52f7a6ea231444a8f5d116e149c6c986690c92231444a92f711713d769ba88c51eba4dd44628709112a4014a4388b521ee00c401c90052a4a2f0445e94170642122c9ba809325963db445c9007167223143848c29112a2afcb4d885f10c2216c42c8a2d1182324c45f8c152cea3b7c9fa83f11fba3bcc65193c528e21f3c3e68aaf17ae4dcc6b690950bde195c2f2909f15ee55845928f851fa65a2c90a92232516463c51f9337238e506cabf9427161e161474e94b121be478cae78c3115a6467c75591732a9543de802941709160c849ba88c5116a024c44a90f726ea2314a0b848b1172401419088b50126225487a80e5265e42542939430a1eb231424588b908fa0ca42418321116a024c44a90f527da4254295852d1b7d43de87b93ed212a14ac2968dbea1eb2314384889521ea217ca4350f5918a43d46b9969b0e1222546db8e7d1eb6401ca434f5b91820fc47ad9371918222fc9b88dbd21d536de46083f10222521c8038db721c540169ba88c50b8a22e2a92d41706520c842459375118a1c2445a9525200a171445c5525a6ea22e4a929375118a22e42e2969b116a00dc1fb941706421c2444a827327ce4dd446288b9282e1c247ad53e7917e4f9c11c90ab23ee510c7835525a1562302802c093200a038c4628895212a1dec295852d2a4a52147a88d77117e22e49a8936d2d1e4f7c7129306a00b038c80288b8a1573cac4625417a6ea2314a0b85c51171505e45a9417118a21f4384889504e642ac84d88c11a763c4471188bea6eb22d4b0e88b89edf3dbc4624f6d9b2222e26c9c8b91cc222d2a51c709118938764628e1d294556ce46083f1022256cc6c98f6c9b23364445a5199a3324dd4899561d9cc23644b0e88bb0cca16ecb4792bb246e159cadb952b1f2659844618e611b22587445d96292d1e42ec46083f106ce56e445b8c9316722afc51f8e9f1bb655fc5578ef729124ab496586650b76159c7c9861b2b6e3d5c442938d2a5648dc62892bb20fa2c3472585810afa3914a4692a31fa61204b548a2d22f2523c9f7937d1946533c6c59507182a1e84b508bd7264654ec6148de11962408c6d595e700da3e0cb3f55079cc23644b0e95b9116e22ec725968f217623041b38e45145a533c9be8ca3155e3bdc59c8a3f29124ab455f8e9f1bb655fc83e92cb161a45e4a4793ef25761604b1483f109025aa4a46923718a230a4a835661917e1e8437996610afa48547e986811fc21cdca525661917e1bcc3d08613278a19942dd96610cb2178c2f28f1325f240fc93954cf9cc25874adc88b7259622ec51f907d161a2ce4a678af72a314df67308d912c3a22ec5578ef7167256e451f9489255a2afc74f8ddb2afe41f445b92cb161a5a3c85d88c106ce392c7228a2d22f2523c9f792bb0b0258a41f884812d5254ac2be857f26fa4a8ca468457192616ec442938d287219942b38f930c3656dc7ab923718a210349ce969520e22f04afc8c29232a4ebc9618c1525524e7c99193412b594b0e62892c320d22f04b038bd7252d41a693290689c973644b47961d2176230422b88bb07e20d9cadc88b7282e16ec442938d0ace1994725808d2b063f1469d91491e16424c117925924ba47d4b43925f21c9392eb0e88bb20fa398459c8d912b7222dc9658b0d145a45e4a478abf147e3a7c6ed957f155e19942dd85671f26598457b8e4b299e362c77b9489255a4fbc30992bb278a1964a76968f2c7e3ab4a0490bb1182115c1f88367192622149c6861b0c3256dc7ab923718a251fcb1e8c150f422f5ca9d95ad19463a34aeb904d1e753a366148de0ac7b39846c8961d2b7222dc45d85bb281251fc83e8b3925962c345169179291e2afc51f8e9f1bb655fc55786650ace3e4cb308af71c96533c6c58ef729124ab49f7861325764f1432c94ed1d5a5a3c85d88c108ae0fc41b38c93110a4e34a1c861b2b6e3d5c91b8c51258658f49d78e8d1e1e4e747ee92a5178223b4aa4913d1852573c61882eb2796443494d8f731c2d3a367308d912c3a56e445b88bb0b7641f459c8a2d155e28fc58686650ace3e4cb308af71c96533c77b9489255a2afc74f8ddb2afe4b2c8bc948f27de184c95d93c50cb253b4756923718a2328c6149506ab5b4e747ee92a511da3e0e176913ca17722ec33285bb0ace3e4c309952b2b6e22149e292bb21763e0cad68e8d2c7e3f4c90a9373248a40e434c8ec10e621cdc80d96771f5d406e80d95c8ad535aa4770916f02225604ad94f0f86e600dc7878e10a46f230c7308d912c3a56e445b88bb0cca) (ReplayFast.packedGroup 3 0x58749b15051ac3a4142a51d61d294539ceb0e8e72a22b587488a55ed985257b2b53d6a7116957b6af692bf24c95876b0e88b89f37324c4608f9b234a46648bb51959852465496e907b1c1153ae9648c509fe33fc4b0e94eaa2ef45dc9ba90149e57587479588c49fe33fc445a4d49a51635247055177a2ee3bea730ce611169595e57b9656ad1f5a3c45a5177a6ea45da9b1d3631189415e82b88c4a0a34144462537591725876b0e88b49fe3587488a52c9a592231444a8ff1116e149c9ba88b91b261714b0785011b7d4b2645a961d11713fc645a8ff1118a587445c4ff19fe24b2444a8f5d2c5e22e2964c8b52c3a)) (q (ReplayFast.packedGroup 2 0x196432b8bd71a921ebc3d68f6f1cea4c34930955122ce58b4aab955b25d64654af68c311e5622d49e58ea707e2445460a88bf1f36521c9d19473187a54dc5e0833f04ca3aa4828961d2c360b7c98a561dac3a415a7b7d61d1edd53aea7588c29b23364445c509bac3a426a6dfd61d1b7d521eb0e9486a6c7) (q (ReplayFast.packedGroup 1 0x305445c8af72cae5a3c7309115167228b4b3a928b2afe53ac61494a324d64b249b188b7147e5a9c965909511724454296852b1b7d425684a908f155e) (ReplayFast.packedGroup 0 0x88a8ff12136230288ad11511713fc645c8ff1116a364455f8e731186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000080090001000000000000000004080000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000080090001000000000000000004080000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000080090001000000000000000004080000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 79, 86, 156, 172, 175, 187, 206, 215, 219, 231, 234] 0x48008804000080090001000000000000000004080000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

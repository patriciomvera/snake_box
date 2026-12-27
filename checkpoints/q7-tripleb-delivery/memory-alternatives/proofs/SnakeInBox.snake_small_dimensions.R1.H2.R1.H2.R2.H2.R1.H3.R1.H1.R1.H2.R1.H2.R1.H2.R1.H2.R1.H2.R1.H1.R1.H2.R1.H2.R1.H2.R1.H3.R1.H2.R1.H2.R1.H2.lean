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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23b4728cd)) (.fork (leaf 0x12622c41803) (leaf 0x143856))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdd5b3364)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844e891) (leaf 0x2bb))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf7de825a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xc157b2f4)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13c8c8)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe7dc838e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11be3026e)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1422744681d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x131832)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13866927e)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf24e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f725e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc8589310)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13365f27c)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12b8a6)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb8569236)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13a844)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d418)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124898)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023c4768d1)) (.fork (leaf 0x15226444809) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe05b9370)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17a2ec4e89b)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x111e1c436)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22844c889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfbdf025c)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12f65727a)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x12e25449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12a824)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xb4561234)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11fe38270)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x132834)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13ae6e4da)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x11718d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe5dc4250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x117e2826c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1025fd260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13f8ce)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e27c4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf3de0258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbd5732e4)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13b846)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10d613266)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xdb5af24a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x14167b284)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3bc738af)) (.fork (leaf 0x18628c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3545a895)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x110e1a432)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e8ac)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc357f23c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12d653278)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224446889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe9dcc252)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb255d2b8)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x11de34270)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x105e04406)) (leaf 0x1181d1))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd1d9c336)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x139e6c280)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc5d8b3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1368bc)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1005f93f0)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xca58d240)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13466127c)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023f4768dd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf1ddc256)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xba56d236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x125643484)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1338b6)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd95ab248)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x13f677282)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623445883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17e2dc578a7)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2043e)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12f82e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc6d8623e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x13165b27a)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeddd4254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6565234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121e3c272)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x20230440841)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10960b414)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xd5da4246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x13be704de)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1378be)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff260)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xce595242)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13766727e)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf5de4258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbf57723a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12964b276)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e899) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10e615266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdc5b1360)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3946686d)) (.fork (leaf 0x18622c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdedb624c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822844e821) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110619430)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5b036)) (.fork (leaf 0x1422644b889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf8dea25a)) (leaf 0x3943a8670cc1963084504a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11e88c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12c651278)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1298a2)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb155b2b4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x138840)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105603262)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd159b244)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x140850)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14585a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x115623444)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x12222408809)) (.fork (leaf 0x1b62744d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf825e)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x120890)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x133e6027c)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x124e42274)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ae0e41a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd85a9248)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13e675282)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1922a444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe0dba372)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f636c5d89b)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11361f26a)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4e89b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfc5f13e0)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11f88e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13065927a)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xecdd2254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xb5563234)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1398c2)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2844f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x108e0a264)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13b66f4dc)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2444788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe65c5388)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a8d3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x118e2a26c)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcd593242)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x136e6627e)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc60881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf4de2258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11d80a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x128649276)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde1ac33863)) (.fork (leaf 0x1822844f891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10de14266)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xdbdb035e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141e7c284)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x15224444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdfdb836e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee35c5b897)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11161b434)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x7506a)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xfb5ef25c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xeadce252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb355f2bc)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11ee36270)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x106e06262)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13a66d4d8)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba14426845) (leaf 0x128820)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da394668c5)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11762726c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1308b0)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xcb58f240)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134e6227c)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x13e2644b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c828)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4e891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ce12266)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x12581a)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1428d4)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623445883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe24e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c5b8a7)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114621440)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfedf625e)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc758730c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13e8cc)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeedd63aa)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11b806)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x122e3e272)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xda19426845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x109e0c416)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd65a5348)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1418d2)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe75c738c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x11ae2e26e)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2844e895) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e00260)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x137e6827e)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12d8aa)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xc05792f0)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12a64d276)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744c821) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431823) (leaf 0x134838)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb2362)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x142e7e284)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12681c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x14227448821) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5a034)) (.fork (leaf 0x13225c4a889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf85e925a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11e80c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12be50278)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x129822)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11c63126e)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1422741081d)) (.fork (leaf 0x13a2544681d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1318b2)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd0d9a244)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1386694d0)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1962ac45883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x11562326a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18620c21803)) (.fork (leaf 0x1762744d81b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xff5f73ec)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x120810)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13365f4bc)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2744c895) (leaf 0x14a864))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf05d9256)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb8d6a236)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13a8c4)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ae0e264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd7da8248)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023c4768b1)) (.fork (leaf 0x19226444809) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c4f89b)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13583a)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfbdf03de)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11f80e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x12fe5827a)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12a8a4)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xb4d62234)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x139842)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4d897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1328b4)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd45a1246)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13b66f280)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c668cb)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11862926c)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1025fd3f8)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x121892)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13666527e)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf45e1258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13b8c6)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10d613424)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xdbdb024a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x102a03) (leaf 0x14167b4f4)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c5786f)) (.fork (leaf 0x13224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb824c)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f897)) (leaf 0x1171a1)) (.fork (.fork (leaf 0x101163) (leaf 0x11161b268)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x72064)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xfadee25c)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc357f2fc)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16228448889) (leaf 0x148860))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xea5cd252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb2d5e2ba)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x11e635270)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x106605262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd259d338)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13a66d280)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(bitC h 15 1 5 (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe45c1380)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x116e2626c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x130830)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xcad8e240)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1346614c0)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744a815) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf25dd256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbbd702de)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x125e44274)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10c611266)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd9dac248)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x142854)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63d479873)) (.fork (leaf 0x15623445883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de39c578a7)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11462126a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfe5f525e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc758723e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13e84c)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee5d53a8)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb6d66234)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12263d272)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x109e0c264)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x141852)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe75c7250)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11a62d26e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744a88d) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1035ff3fc)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1376674cc)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x85)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12d82a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbfd782ee)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x129e4c276)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e899) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10e615428)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0xdcdb224a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x14267d4f8)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdf5b724c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c22844e821) (leaf 0x63e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110e1a268)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x6604c)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf95eb25a)) (leaf 0x1181cb))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc2d7e23c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12ce52278)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3945a875)) (.fork (leaf 0x16224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb1d5c2b6)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x1388c0)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0xda19416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105e04262)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c244)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1408d0)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 7 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 4 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe3dc037e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13683c)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xffdf83ee)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc9d8c240)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x133e604be)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf15db256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb9d6c236)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15687c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x133836)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd8daa248)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13ee76282)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11e23445883) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12781e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a8a5)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2026a)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfcdf225c)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc658523e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x130e5a27a)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xed5d3254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb5d64234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12163b272)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4781f) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10960b264)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13be70280)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe6dc6250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6b8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13783e)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x102dfe3fa)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xcdd94242)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x136e664ca)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf55e3258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11d88a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x128e4a276)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdc5b124a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x141e7c4f6)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023c4778b1)) (.fork (leaf 0x19224444809) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe05b924c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14227c4e89b)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x111e1c268)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x79072)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfb5ef3dc)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc4581300)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13d8ca)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a22c448889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11a804)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11f637270)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x107607262)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x123816)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13ae6e280)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1288a0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3946a8c5)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762744c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcbd9031e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134e624c2)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ae2644b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c8a8)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x126e46274)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10ce12422)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x12589a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x140e7a284)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15623c45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x17e2ec578ab)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x114e2226a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfedf63ea)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x132e5e27c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12b826)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12363f272)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xea1942a845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10a60d264)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x124818)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13d673282)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11b62f26e)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x103e003fe)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x122814)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x137e684ce)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x87)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xc0d7a2f2)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13c848)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e891) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1348b8)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xdd5b324a)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x20220430841) (leaf 0x142e7e4fa)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c41368e209d7b09d41398e209d770b841728eb98d961d9a75bc25d04c6389275accf71a0d392e7258b5e9d67392c5ae4eb19c962d6a757ce4b16b13ab67258b569caf395c53c4eab9cae29da754ce5714e93a9e72b8a729d4b395c5384e499c9229aa751ce4914d13a867248a669d3f39245324e9d9c92298a726ce4d149d3a6e7268a4c9d3339345254e979c9a292274ace4d148d3a4e7358a3e9d23394c4f44e8f9ca6279a746ce5313c93a2e72989e29d13397c4e34e599cb226da743ce591369396e72d89a89c9f396c4d34e6593323994727898a9d0b39944c34e8390f610ba740c87903f139fe43c80fe9cfb07d432f888a9cf712bc432861e9cf30e1428f85729cef13d427b889a9ceb222c32a87f10f9539ce32a87f10cfd39c671584610db2115a737c0d1110139b65b8866916e5392e5a98e2f16a939162ee85df0bc2178c71386bd0d82226a723c06f00d134b644382331a5a08ea72ac9bf1382394623588829c9b290c7168a449c93297c2958a609caf29b471a8a6e9cd328bc51688c31405398e50b80c3143139ae7358a29142e286472e8e6b1cc2394c5148e6313b227a44fd8e6b1ca6397c5148e631456283c5088a0313ee279c73489d69cbb27b445f89ee9cc7286450b89cf11722742735ce6b1cc6394c4f58e6113ba39744e68e59137a395c7248e4d1ca239547238e451a0a340c4a64e459c8a256a723ce4712d1395672a89729ca339444c04e4d9c9a2642724ce491341395e72b89ae9cc7394c7308e5f1cb2396c4ff8a0113da27bc4f489d913b6273c4e889c9136e26a47318e4f1c9626244c5898512f2366c4bb4e639332264c4ca80c51cc539ae7298e611cbe284c50a8a031cce27ec4f489db1cd3271c4df88b51381399e50189ed117a27ba732ce6512ea38a44bb4e659c9625e2731c4d91101394e4ef8e3313c1398672f8e5d1395397e72f8e611ca6393c725899b133a26544c4898b130a25e46cc89769cc3396c4d54e5f9cb226e272ece5d1cb6395c4d64e5d9cb226ea72dc9a31c62269272cc9b11c5626ca72bce491ca6267a724ce4d1c92263a726ce511c9a25fa728ce551ca225c272ace551cae340c680894a9caf39144ac4e559c8e259a729ce491c9e2632724ce4d1c9225f2726ce511c9a25ba728ce511ca6340467f89489ca739144ab4e519c8e2592727ce491c9625ea724ce4d1c9225b2726ce4d1c9e33fc67e89469c9f39144aa4e4d9c8e258a725ce4912d6392c7268cfb19f2250a726ce4512a1392e723895e9c9339247258cfd19f62512725ce4512a539264b08e4790fa2572722c879129d390e00488ff0015390600488fd001538fe00488fb001538f600488f9001538ee00488ef001538e600488d9001538de00288ab000d38d600288a9000d38ce00288a7000d38c600288a5000d38be00088a3000538b600088a1000538ae000889f000538a6000889d0005389e43f887b112d389643e88791129388e43d887f1125388643c887d1121387e00588770011387600588750011386e438800a9c3321bc0054e1790da002a70ac8690015384e42e800a9c2320540054e0f9026002a706c8110015382e407800a9c1320340054e078f3e002a702c79d0015380e3cd800a9c0319f40034dff8cf6001a6fec679000d37ee33b80069bf319d40034df78ce6001a6fac671000d37ce33780069be319b40034def8cd6001a6f6c645000537ae32180029bd319040014de78c7a002a6f2c53d000d378e29d80069bc314e40034ddf8a6e001a6eec535000d376e29980069bb314c40034dd78a5e001a6eac52d000d374e28780029ba314340014dcf8922001a6e6c48f000d372e24680069b93122c0034dc78912001a6e2c487000d370e24280069b83120c0034dbf88aa000a6dec453000536ee22880029b73113c0034db7889a001a6dac44b000d36ce22480069b63111c0034daf888a001a6d6c443000d36ae22080069b5310fc0034da7887a001a6d2c4230005368e21080029b43107c0014d9f883a000a6cec41b0005366e20c80029b33105c0014d97800e10540024d95800e104c0024d93800e10440024d91800e103c0024d8f800e10340024d8d800e102c0024d8b800610240004d898006101c0004d87800610140004d858006100c0004d83800610040004d8180120ffc0054d7f80120ff40054d7d80120fec0054d7b87ee00226bcc3d9001135de1eb80089aeb0f540044d73871200226b8c387001135be17480089adb08340024d6b841600126b4c2090009359e10380049acb08140024d6383be00026b0c1dd0001357e0ed80009abb07640004d5b83ae00026acc1d50001355e08e80049aab046c0024d53823200126a8c1170009353e08a80049a9b044c0024d4b822200126a4c0f30001351e07880009a8b03bc0004d43810200126a0c07f000934fe03e80049a7b019c0004d3b80ca000269cc063000134de03080009a6b017c0004d3380b60012698c059000934be02b80049a5b01540024d2b80a60012694c02d0001349e01580009a4b00a40004d23804e0002690c0250001347e0028023000d34760028021000d346e002801f000d3466002801d000d345e002801b000d34560028019000d344e00080170005344600080150005343e00080130005343600080110005342e000800f00053426000800d0005) (ReplayFast.packedGroup 6 0x3f967f289d29a67221c01e8d33046940b63578886a0572f141328bc6a0532bf42f28afea04f304c3988c14a04b01e43c98880a0471dfc7c187630d06388a810c7631bd23e6a80fc887046635a411a501d9f4608843b1501b8b0605ac71390199c6e389280bcb390c6a2cda80acb0b161a2bf457f8af111ae2ba2809c5cf1109404611b8886a01f18c4309500d895e184a805c887047622b411b500983e20a62803c37f200b0d54472834ca0071cb4394889aa0031b3c3698ee79dce223a7ffc88b03e20ef418a4e93870604941ac4e6382f605e47104e6788fa137a729c5290ad5398615087311111397e44582f306c20c52735ce2908493936446835506a234947264e8f910616fc48b85ba9d2314542dc4e4d9a9235847104e49910a14842ef85d29caf1b6436a8e229ccb2f141358bc69ff73fec7328e571c923a6c52e8e4d1d223a3c7358e5f1cc2394c51f8a2d148227b47338e6313de28bc25b89c09cc7271c4ed8e6313de27b45178a2d139e274405f84d31101398e4f489d713ce27f45078e6314493a3e74789f71d2639a45054e919d2639a47488a0f144e39ac5204e659fd62a1a7fdca89152d396e7f58a849d373a6c72d8e59144e3fec7488a109cb728f472c8a21142e286451d8a2f118a28b272ccffb141a282c7338ffd9d1a27ca7fdce8d1d1e27e2746ce8d1ff63ff472c8e5b1ff239927fece5513893fee7f289d49ff33fe444089950876264a7fcc99300a226527fbcb451c722d1a7facb7f1c6e2e027f9cb8d1f462e3a7f7cc410f2a30fa7f8cff11fde222c64f880519393fc64438c9d06e6327a7f7cc9d1f1e327a793cf2719923ef46634f2791163c9c6648fc7198d3c9e793888e9d13339c7208ce89fdb33bc7218cf09d233a3c4fe8e911fca39844ec4e8f9d1e3fb472a8e889fdb3f944eb4feb94f629f4098888c9fd306144424fe7910a14a431685d69fcb273c78089d09fc728b4517850309fa389a7f0c8870d061dfc21486ac9fbf38cc7124fdd9f8e20641d84fdb88c617027ecc5bd11053f5e36e845f08ad3f562958f010b9a06127e9c56f1bae3f466dc8e269f9f1bdc4444fcd82da22626ebc56b1bae15ba7e5cafd15fe17f44414fc9831a22127e3c3bf1f7a222a7e2c3ad111d3f0e44084af0c62137a781ceb71c4a011c7814fc1825a0da40a44fbf8096093a7dec84711053eee44084e11f3e3ee62768e269a5b221c11d8d2d11160c7418a8d6b1aa238927dbc88d06d204a41a74fb5821a06127d9c88b06c60bd418a4fb186560cb47124faf811e024c7104fad860a0c0c7104fab86ba0d9c44c4fa984aa0964459879911013e9e35d86c51c4d3e9644486590eea1b5c4198f9a9f47089c4464fa191121bf449786fe9f3f22042708dc309bd3e7675b82349f371be44444f998f8e222a7cbc4ff0a02226a7cac7f30fde1fb43f88e2709f213ec44d4f9399061fd46424f918ed224543b54f8f86ca2232789c0fb1e253e3611383529f1722341aa88e7069d3b0e761834e9f132bf40cd8afe9f0f1414283889a9e0b1bbc7824f858d02388a7c1c6ed0d021d8a7c0c49b0dde1d8a793ccc719923c9c41c88889eff17ac2f3889a9efb1cfc39c8e269e2313ac78884cc9ef72ac45634f798c9a1bfa7bbc72512161c7a7bac0d511013dce44682ff06fa3d927b8c70111113dbe4058f669edb223417f8f6b86fe3d927b4c6671c453d9e446834d11e20d4273cc3831cf13d961a6888c9ec737046e484e29ec332c471e8cb29ebf2024332889b0e6e1c92788cdc11b9213a26e3cdc71e213d7617983b09eb7320c64287fd0ffe389a7acc0d711013d5e71386530e013d563c98eee9ea70bbc4454f51910222dc0684f4f904a24a44154f019e0211fc4404f4d97d22ff27a5cc4b1c76313279eccd31e793d2617f83a69e8f23ac1d74f458bb222127a1c2f307513d0625088650c313cfe1c182529bdf37bc79b87e49e4b3c9466e4f3d9e4a336a79dc7ef0fda226a79cc49709913cd679a84e29e6f221c6fd8dff0d5537be4438def1be21aaa79ac90309c93cc60fb8f309e6712e425e84e29e6319744454f2f8926115a796c58d0a213c8642b8f209e57128443287669e53320c1978c849e4f331c1e38cc89e4b335c71f8cd89e47168c2d08e229e4314a42e74f1b8dd23c6a78fcdd91c4d3c7624d84c69e371b9c7114f199b9a37747134f17898e243c2624f159b9e389a789c31911be0c6a788ce011c4d3c3e57e819315fd3c3632c88330f8d3b6e76d88889e17193c3564f098c62185a783c64d0d653c163768e229e07095c47082529e0301ec24088849dff0eac4474efd8efe12842634efb842a083c7104ed784363b5a77cc71b1be61c8277bc88510a6173a77ac83710453bce292856a9de3199c38d4eef8e4624c43904eed911e20a449d88249dd71ebc3d88e229dd30bfc773c3d1074d3b963c6879111353b8e1e9885b11093b663958ed89dc31ddc3b7889a9dbf09dc13c8e209dbb212c33287f90fc13b6e6fc86fd1db31cbc7134ed7842e388276ac88507a201e40c24ed38a4a1ec42884ed18aea246c2b74ec985e60c1c44588451d913b3e442888f074e34e40c24ecd81b603747124ecb909220dc1d74ec98cae1fc43e44ec78d9a1b447114ec5910a063446481889d870be43d6888a9bf3222437c8df90df93b061e085b89d7f)) (q (ReplayFast.packedGroup 6 0x405e5468aa29fd73fac54e5103951a2a72882d101220a3012880d10122062fca880ce6d22022f8a736ce6d202e2f32736cff31cda2eda7f9cff31d5e3aa47568b689fe73fcc5d14eafa1fa3abc87f8b2ea1fb43ec87e8b18a1f743e487d8b04a1f343d487c8aeea1eb43d487b8ad8a1eb3a5487a8ac89d2b3a7474a8ab29d3b3fac74e8a9e9c8f38ac6878ebd1c8d3fae7528feb151d3c9e6858d091c52012c77d802ea03715ec0b1901a9e5b15043d28e2d0a4a14547964f2f8dd21174715859708f23cba744c63b08613fc617381fa9d1b0fcc0804e9b9d363a327f2ce9b143a3f947f88a349d4b3a6c7528e89143d3d867b08f26a2133d848844fef9fde442289bcc81192144d663f8c90a2673204647513198fe323a897cc6118e544b66308c70a25730bc72751299822308a893cc0f184544966088c20a247303c610512197d22ffa88fcbc117ad44765e18bd8a2373a5c5d64e4b9646392a88ccb251c95445e57d8b0ea22b2be4587511395f62c42888cacf15c53fee7fd8abea21f3fec55e4e8d943a3a9274dce9b1d1a27d274dc9f114113ad66708eb49d33337c75a4ea399c23392755ccdf19c944368868aa69cb744345524ffba21a3fec5544ea79d4e2a42886d10d1cb63aac7518e991d36296a886cea71529442e7538a929d6b338c75a4f2599aa3c92793ccc51e4d44266618f26a06333048185107997e40c27b0cc9b1ec13fbe64c8f609ff3325c7fc4e85992a3a12727cc3d1c9d3a1e61d8e869e9730e47a58fef18893d2e7a58c50a20b2fbc881cbdf22032f2480bcbb31cdb3fcc5cf4e9796de3a5a74fcb6d1d3d3a865b58ea09feb2d9c7544ff39d5a3fcc7fa8b651cda2dd27facff517053fce7f98b909c972cd47254eb396663aca758cb311d613fde5968eae9d5b43fc7568ff71656405c59d4ff79fee2d2287fcb1521fb2c0487dcaeb21f32b5487bcac521eb2abc74aca9b1d3b3fac5454ea594663f927f5cff11fd63a9474e8a5514623a527f5cfeb14fd3fc650d8e8993e22812745c9851d153fb64c18e8a9d6b3ad47f68e8919d93fb67f68cf49d6b3ad47f88e8919d53fc67f68cf29ec33d846578ff119493d867b08cb89ff33fe46568ff119453fe67b08cb69d0b3a146558ff119413a167b08cb49c9f393c7f78c489c9f3d2c62a4e879d0e3fbc6234e879e96314a72ace551fde310a72acf4b189d3a5e74b8e551cda2df272acff517153a5e7f98b989d3f3a7c74b8e6d16f53a5e7fa8b889d3f3fcc5cb4ea19d423a7c7368b789d3f3fd45c34ea19fe62e52754cea91d4239b45bb4ea19fea2e12754cff31725392e7258ea9202e2d0a754cff716a13ace7598ea9202e2d02754cff7169d3ac67588ea9202e2cfa754cff716993abe7578ea9202e2cf2754cff716953a9e7538ea91d3229647504ea79fd62a0a7f2cfe51d4e3a7c74b8a569fcb3fac5404e8b9d163f9472a8e871c9e3a147fc50f38a32220a878c2f90f4e222a877cca7070a32a2876c7ab0a2a165484250eb8f320b944404f5f900e3d7a806c631201943a6715808500f201a2873c86520193f5e7158fd69ebb223c1de8f5c9f2b02840b781c907da04f40d84f1391160cb47894f978fda1fbc7cb8f94a1cb38bc0f382f103c1438e7158f2e9e673ccc4404e739c6e39ca769ce2d1da53ba6774888ea00b401444650e186f238f41988267071539c6259858f1ce1437e2648907099d43763b189130ed5436e44185bf121216f27a8cf511ee93d8e7b18880a1b338cc04150d7875e223a86ac3a7111d434e1d8888ea1a3175c44250cf8ba62212866c5bb1105432e2ea8884a193174444250c79c7218fa862c2991111430e7178646a18338f440b50bf8f92222a71fce3f10bd42f671b867e9c8339041fa50bb8dfe222285cc6fb111142de71781e0a16b1bf444450b38d6a221a858c6b3110d42be18a888aa15b38b407a50ab852e2222854c29d1111429e71d82eaa14b0a6c44450a39c6a14fa850ce2b00d1427e1198886a13b38a4017509b8462221a84cc31d1115425e189888aa12b0c644455093862e222a848c31b1115423e718805ca11b0d54446508b869e2232844c3531119421e1a8888ca10b38b42885083830e2212840c189110941fe71c81d2a0fb062c442507b8476221a83cc239110d41de11a8886a0eb0d5c44650738f96222a838c7cd111541be3558886a0db1f3c445506b8d5a221a834ce4110d5419e3588886a0cb209444750639052223a721ce4310e54186410888ea0bf16e4441505d8f8a222a82dc82b111d4166413888ea0af208c4475055819e2202829c0cd110141461d4888ea09f138c440504d9c56115a825c4e71101412626f88809cbb13844404ffd9c860fe2817c3310666226274cce99205e28dc7348a2d145e28e42798a19143a281c7fe89ed094627ba72cc9ed096227ba817d02f1cb2286450b8e5d1cb2285c81790491ffa28244f88e8b1fca39547438e4f1ff23a144c188af130939765018a071cba3ff2824c9ed011a27ba823c1c9036141166098f7d1829410e30a891f0c31410610f82251c4140fe04f809b1c4140f63118469099540ee3b089330ecd3c36786888aa0730bdc71050379c860f941fc503581a62202819c88d06aa23a41a94ff99ff2265a72cce5914413c9e7938ccca0633c9c665502f9cb2288a72ace551385) (ReplayFast.packedGroup 6 0x3a2c8ed90f8a20b476c8f88e8b220939b68ed8e8b23e239b45f04feba3b63a2c7f550fd9d16476c87e528ba3b63a2c87d8b169d2b3a2c8ed8e949d3b3a2c8ed8e9c9d4b3a2c8ed8ea49d373a2c8ed8e9aa1eb3a2c8ed90f515e544468879110a2033a2c8f891db22013fbe8778fee9ec343bc7b05109a1de44227fcd0ef1ff144be7f6912ea25b3fb48964e87a49e3a1a727d24f1862393a944cfed18b94a1e7f68c5e9e63126424e8e229cfb39f47988888a50b04348565283826604dc710526d9112388c936864d1f354a0609e813f1c4149fe84488cf20e949f680a8ad115b549ee4408d91086e3eea93cc5fb0bee389a93bc8830b0e178474752758b32166c31685292296388c8c68da31ca549ce92e90a7113149c60da812d028d49be85c892b216949b636d86dd1c4548564199214a4d722040459034a4d322341c1813b1ec948ae3bc922aa4cf223c2ce885320c1499651784f31459498e7c98c8aa4c31de424f8762a4bf0da4096908b11ea421a92ec25f04c2226292dceb703fe096292cc68324af1dd43b15255911a0da40929088a4a72ec45e98bd524a340ac8f9cbb917362e927fdcbcf17a240ac5cd90f69cb743244909012a21f3a2c8878e5b241a2a6272dce5b1ff53fb64468c5721e23162745ca511d16294407e8a529d17222c8798a52a1df43bc44651dba3b63a2c2168feca3b7221c7f680411d1547c68f8888923b647cc443524f986a487c61951bda37a2222926c4a908ee4132925c089025648ea924c12d248f0df41ac5245825648da921c4ad087239aa6facdf50fcd490644588870caa42cc6ff905ca47f0b0c15c523d895212b471151c9a392221291dc04b246d48e66fe8df10e4948de019909c9b37366c6cc9048a46b413c6d49048a303222c4438e27230219546ff90b2a14b394423490a4a46713b421591bf24632414264522f89de13c444d522d911239f4915c4691f3548a64838f70a44f22042758471209d438e23b90e2a44b220c2ef85171fb13e3e4028f8f111537de8168df720d5488e216812b2139377682f8ddd2199488610090b6a43f487c3c582d1110d487e3c48888a43b00dc84e4df59bea1f7a90dc3b507654866446812d242f0d8c84552158f424192909c47d0bb548461348e249fcb31f489b91d11cd3322c6468f2918ea31e274dce9b1cd23f92907cba517714836555815f1559482e76c8f771dde19942398e26a413147c3f38de30ae5481e6348c78a40b3aac74c4dab9ca614a46d552039556160c556520195a62b6a8ffc8850a3a15cc6f08f44a3fb221428e90d11bc215ca6e5cf711b963e6a8fdd0031ee147e6111821d1c4147de0b781711c41436603b90d8a3eb2aac2bd8aaca3e72d847988b62a3e32d8473e8b62a3df2bf42fb8afe9b5736ac2b951e58bba47928f6c65923d7145c3f9905ca33322142ef9198a3d3421471151e79102073482951e58bc6226a8f1cc0b183936e66dc8dad0ae9478603590a0a3bf30746154fd39b2236346d68fd2a3bb223411091aca3b72d848d08b62a3b30df483a5169809a45a28ebc203216d35c66b88898a3ab31ec64551d39cc238928e8cfef1ff23c948838eab1e7a3a628e7c5e11c4d473656d8af0a2db45b44464f15910211f43908ef91e2a413a8e5c4670e0547262f08475219536de443842b205a46a46db89050999471e22e904c9bbf3e646ef906ca38b109c7354ddb910a14742ef90d09bcb37946ed90d0a387412c4858e5ca38319646d9d06b1b6642ca7abc8891db63b642338f56a37f10ac27684cca37b3b647138653217546ee446812d237322341b18f8aa36f22042758473209d46d61b18e92a367222432c88451f3546b68d6888ca36311e482651af886e15bc6da8e5ca35b04e41c18f64a3572214294847d10ae404a7dec8491f7a22228a4c88908ce45228d4cdb71b6613228d3c4eb08c6132a8d2c88b22e246028bcd1791109468e04880951c41468673e81f31111467e3b987831e7546764438369007e427a8cdce23231a39aa8ccc52121a145ce0b99172a32f0e14843516f877a45ba8cac149118e05327b5c1251ed5464e878918aa32315140968612a31f10a4735518d8a861504711518b8a8a422a8c4c1291c41461e83b88dd20f146164448461108a45228c1cdc51b9a413a8a4c8890cb245228c0c88b20da41c432a85171c4d45fe3b8877d1e7545f63d187a51c4545ee32790c2a2f311c42f091779e8a247486551759f7a0ef482c5173812e45628b8c7f10fe6389a8b7cfbd20ad455e10c809522ad45b684588cd20e940e617a9038a2d7079485b516980660254091909ca2cf05dc0ba8e20a2cb221c01b915aa2c707a485b5161836a06fc30c515f821642b28aec15902ba38928adc88703e20dbc84f5159838e06d409081b09f7b3ef41e3888a9d871e8476183611115455e01a813b21394556253904ca2a70b543c38888a2a308a41158e20a29f1ea43d58e22a29b45343bd82d1111145363c08886a29737ac6f687de9cfb39f432d8886a29322243ba8f9aa28f150c25a8612a28b0d841099088a287319c63b4e5598b630dc72a5141982e309a880d101181144fe5f88c08a27b2fc4601513b97962f8289ccff3176943de5d08bb49feb2e845dd4ff79fee3fd287fcb03162d3ab65818b1c9d532b5c5764eaf95ae2bca74ace95158d))) (q (q (ReplayFast.packedGroup 6 0x44be897910d276e2a82886d10d15714ede5558aad11a22a629dacc83255632129d9c49d231d4ec64418591106e11a46fe862320bd4ebe82e893d1f314eb62348623098d4dce9b98f64a7570e141be87e6a75311f491a53a785720b1c15e8898a74b18b42a286129e93161c2c88593110a223c1e8826f07ce3d229d1c6832389476617f91d8a743186c3a9861ca73f04bc91d539da5b6391a9cdc88b217e24b483853998b26220a9cbc4a70956388a9cac04f05c2093a9c9c45f20994e4638d89350e394e3e5fc8c8b181631ec60e934725a54e365449017156a2adc906938b9532440a9c4c8890ef642d2973ce5725cd4e1e3178495209d4e1621d805111014e0e32b9228a7033b6471386650e494dfe37087930ec1477644683ed23b9444e41e8e3ea22f445c8898afd15fe2bd457488d715cd4df61f48fad21a94dee44588351f314de63ba86d70ed93a5e2648dc9098d3a8643386169cb3220450b8e591d354a1e5e28bc720561b0c4434e4f9c9e4a1a896ce4f22593ac67588ea0a25f443455d5287a50e44ba8f8d28718dd3a7e74f91f11d2e2eba9bbce9f17554dd674f8ba89d0f30b4743533f81464cfa9b9c38511194dc63138882a6df1f9c3f1880b0cd2093a99ecd8f26793fb63318feca59b24a496650d99a3a43627f2cd891fc946c6365846123614ad636b92b4a6a71e149a94e558c62395293dcd8f24f548ee043923aa4bf497c446517387d645ca7b5cf6b11194db62c7846122a945168a2888c9c8f3424723532980924ca2910c30124414dae37191b0a5570ce4955526fa4de2222922c093248949fe93f888ca6d3163c236845b22a9461e8c388869f8f219c7e3881b1f89405e7459016a6cf1de424b8766a6cb41641f8888ca6c7220403b9034a65f16249974e5b9cb6221282dc84f20b54d8641b9058a6bf214c82c535d8b22415a9adc09921414d663169357a31a187a9aac88f1f5a414295ac86525694d4e234934ca6a310ac858534f9f5a42da9a6c659108a1c0a9a5c659110d485644786cf109e48529a4c36121154d1e6158e86a68b3b1c7118deb0e494cf699e888aa687013484e534186e239028b1d1631c414cfe0528e20a67b45c428b90bea10b1454842533b910a071c0858fc8a6731fc433287e2a66f37d47135335911e0fac7e253339b6a36a42ba533185f60bf4710532f88c24be2996c2e105713ae63bc8eb8a657026404e8e20a49f493c8965329810e048c91b53279d3a3a547bd920d15314c961b4925d25c14c7698e902711114c8e3bc87669eb3220481a88b31eb13a068d08e809e973064944d28918523d2a990c2132602407298fc0e509e6220298ecc13054e305298dca2f145a03949328880a3bf302c8ef8e869fdb45f432590c2a28345047f65317911a0da498b5319a54a3e163418f84a62f151484453158c26244430d5313a19624648674fbd9f7a220a988c58908f6471a987c4a513de3a6c50c8a1724ca02245018ea4a61b22040e49034a617126c22e858925f14c26093812b1c414c1e4428ae720524c165788b06a607322c7fc53018eea221a915c83724554bfe9158888a5fb3e247878898a1b33b3486c4f219e42221277bc88508f6167c77b52fb8dbe1b8c71152f98dc611ec826522184e607941079220a5d304fc684821b006a4ba297bc8651c463c8c2598612a5eb12bc9785015961a40545738af0a5e71dd436b92591f06388a978c6e10f2640ea79acf3511014bbe87586e120754bb604e909ca4af1b5c92b52eb83ca08f2974ce211f5e4272973c7790ec54b9657e927915fd4b8e0da8148a5c3221c80888db20ed4a76775929ca5bf221c1b08f9ca01345343bf8779110e402444452dd82ca05a444c52db810a021c71052ab866e38943fe92aaa5b30b2c44c4d33a03e34cc71252d7983a322c96acc2b18f63a1c969d28718d94b4609492aea59f18944019068a59b3e0c3b186831e454b2e2328e26a59312d42598e22a58f414c45d9054a1e7222c879905ca58b214c4164e7d870a0df442787e8a343468473e8886a58718bc80952c1809e3cfa95fc7e912361f8a95ec0471ea14aee75b9010a573188c23484c6a56f3e9444352af86d24aba95ac591106e20b2959c59d10a220b2958c59111054abe01f8146a55b00ec7cec88704263e727bcc8890eea3de2955ce311c4d37666ec8570a553199c86152a7906a20b2841c88520fa22dc84152a589421dfc3b152a3910e0b3c8ce517b8d0245ea950c62d228d4a7e3d0929d909e20b278dc7a11e354a6e6fe814aa53303ec196831e9a7f39bc69f90529bfb03f4879888a9e37213c78d882c9b6742cc6d98dfd1c4d46c625491b0a52f2aac556816302d638927dcc4eb1f714a5644381f106c2427a949c1471a9e0522948c88703d641ea947c0df01c222627a1c88f077a3d0a946c3f107d2415a7f9c0370256051a885c6350c5a41f28e8d14d21d60aa43b54f09895e3c227f2d14f22f548a64449229217143be25088652085498e93190ef1fc9498e44590ef18fa44dc93191d09cab125430e512ba1de4742927d24f22553fb67f6924f1ca93a168778e849e97493c7a54e8b9d16442a7fbd1f11fed476e74591f123b63fcc5dd4ea1a3e23a8287dce8b23b643ec58e4e9fa3e23a7a88dd1f122353a9e7458ea6a21b3a2c8865139a3b63a2c8f89138a1f3) (ReplayFast.packedGroup 6 0x4486a3a91209e9b51d47a65139a862519489c50f9a862519487c5105a8ea5194a18910d22093faea188feaa1fb50c4a3290fca51750c4a32928a9d2b50c4a328e949d3b50c474e4e9ba8623a6a7bdd4651ef543d6a32943121e94446a329110a21f51948878acf15c94406a3a9465286244348804f25a8ee3c9279ed4771e7952a6a3a8be4a94f519456654a5a8ca2b2a90fd47517cd528ea518887243e41eaa51c785085a131aa50c7852365437e2348623291e36bc263548f910e188c81e948f21bd527e21584d0a7af3a3c9eb549d80864272a4dc88f21a6234c8285499892a3ee42685445848e3d4278ccdf91e31487e90f9444a92f147c3f99410a92b4e640b99042a39f177c8e75493806e3c9aa48c07720a9523e020948da43e427a9ebd0cd21b63ef49eb4d779bfa417a6b8d0951ae242bc6bb9094a917221c162919c9aeb222c44783b521a635d484c4e6da8ca51d4a188bb11cd9522671c8898a6f714549bd548788664712a42cea929073ab4758535d911e20d49ae548186de051aa3fc659283551f607b90aca8f7221c1b7909aa8f3223c36b9360a8ef333c42c8cd0a8eb2f6c3728bdca8e72bdc80a547188c63c7e78c946c9bab363c6cb8dd51106188c82f8fd908c63c7aa37d18d0c62187a8b7c3bd111e3ef48b7894120b151b62658901099d51ae2f2819911093c6682f8f192199457e07c915ea8d3222436587792169519e44486531f9d519656093991585518e446836922d949f64428ae915ea49f2a30d0f12315517e44783e704de3d0a735ce5d097e39aaa12c88f284a4352a2ec0b71eb134be6978e24a71f30649c7545b807a098c9705459807a3e72a2bc75b0e923dc2a2ad2d318f5514e020909ea8a33b847b8544f91161fc48365189825e4622a26d0ff1fed4b7e4438e2500764b7aa24c88b03e25122a25c7691b3e131aa24c3bd2131511e24f877f0d061d92a22c041098d510e109925d11320ddc12c4dff83e241ea6f8cdf11bfe4afaa20c2131f46463c443543fa8624a5c98d9326a87b2bf40ca8afea87706645688aff15b64c12700c1c9025a06d404483e9036137ce6f98e01257d3dde33292bf1c023ddaa1cc71f126e1c72a1bcd63210d430e71192fb218550d67d191aca86750c44408a1724ca3a72752cea5286327b425189eea85f2b7457893e0a85b1dd472b90dca8574dd45de4fcf91121e142348fcea8530ef41798f4311a6434aa13c60d162550964798fc4a84716342c78e22a84322341f494189d4b3a9474d92651431507e44384290d061dfc858541d911a0bcc1f491baa83722243ba8f70a83304b4a0bc369210d505676c870d0e2648d2a09c68d0d22131aa08c7e512621f9a698c12f02523b7a8d5c8850c6e46aa915d1a103e248aa695cd2b1a624042a07c49f231d50363119042a817164482154099d622c1c58d538fa51231a2759c7791d6548ae9158888a15303e48574d43a18a350c8544eb388d21c0a758d10d1d61392e886911715ee392c585911b163e447c7598f4d26ea448c5de924f17a644c45f3938f22553fde8868ff6a80f44347595119a21a4462a02d10d1c9544e688691389cdb44347365403892e1dfc3b6526398ea47c463d9263226e31a48958c651f26322aa00c09f009242729ffc3bb1c8143b629190eca7fb150480653fb911a0bfc84452c58dc24b129fcc88d05da4fde1b190889a6f34dc69d8fe8a7eb043c19453f3911e20dc3679064a7e308849f7c3831ecd4fb65df92529deb223c36b8ef4a7d7223c43286e120c14fa601f9270a7cf1254311861ea4032c2c80a9029240143c6878888ca7cb10e49d953e39dc60f443f05279a4f2220a8fec51f0aee15ca9edc88d06d204b484553dda7ba24f49ed51ff910a47fc48691fca3df47bc44153e196122b4475453df911a0da48c553dd8dea1bc482e53db8dea1bc47cc4d6386d63e3c44351438fbe24f43f05205864231d29ecc79327b145068868c751d5e2c1c58d8eb1174a2ee45e78be517ea301c60c928923e231ec89b8ea921fe3fdc87b913b227a45046358c7924093a1631b90318a52176a902cc8d1ff23d8479292051e7a40c47428c8719123e4c63291429abf320c64287ff276939965e28bc71cca48427d2c833253d4f2e7178d131a1a3b7c37293cb110e09cc4448775259a21947d28833253d3e967178d131a1a3b7c37293cb110e09cc4448775259a21947d2888d07260e746ac8d5f1ac6222c7d983631bfa462c44184611da64b2497953d3911a47644658f729f4b09cc4448d131a1a3b7c9e588870eea22341cb8393074a0e743728d591abe358c7178fa511163ecc1b18dfd2316220c43292cd1d9642d476992c920764f4c97952cda59a168496453d9a47a388c3418768a7af37f485753d59b2236548de4d4ba29a1dd48ce52cba59622229e5c88304e6222444683931ab24f2c1398889109e1e8495a5081910a07248408d4b1fd14f4e387904ca7a302cc05a909ea79f0df419453cd88ce3b6a9c0ced9270211d47774e5f9116397c1b08d50a7974ec472f4d519aa242629e4c8651e464a7a965d2cb1db54f1e2ce93a4a70722243959382a78b22341b4812d1f154ace43292b2a5eb219497a53c380ee3d629e0c259116609529dfc5950b2e388a9decbc51f4e2f1a9ddc2d725b14ee627c84ff1eb544365949371164d)) (q (ReplayFast.packedGroup 6 0x53f2a50d4a11111503e341940e9cff37f473f54938256524aabdd57b1fed54965fa8c0d183a44fca925095a12a222a6b8c0df01c24a3c6b89327066a426287ec8850b3611ec3168f20a57b220406e92bca3fb18a48fe4ead95322ec463a8d9323de47d47ad8ead21fa3ac47fb9377174e3fec5de93ed2952447490f8bfb17ea3d348928c0b180e307460c9502a1a72204170808b111e05dc0ba88d31dbe47e471090d30eea42dc7de8f57049607f471a94e8ab6f2204170808b02ee05d48fc8e21216e092c0fe8d711ea156d621b8e5cab67149c96151c5886a4712ad8c1c51eb156be0718f50ab5b11a444154bba97632126e8c785257210a4a114e75808e039c73752c3910a11f496155ab911656ac71391711cea3744a0855ab8fe6146ca0855a983fa42da7ead4110fd221647ea528ba5163fdaa80d5011905569e3fb8c84a923220498f9490ab4b2c4ca875573910a215c3169572ab4718b42c3861eab433fa46a0907c9c872154721559f8ef60afc6d7559d8c5a161c30954a3a9464042acdcb072905559eab3942eab333b648b884650e05532e6008c069b5f4ae481e8daf299555de76c91712aee389a791cf231f49565e6cc856aa9972114a655595a7065442a64c8811b225322ac9c649217556464229382a1f743ec75853378a4a4cdaac7c3bd1d7a526aa84c2b52a113eee440847d10ae489c827923522e250443f485210cca3ee2825c8811f72412c7dd54f3a9e64f52a71cafd15fe3f2ca71558da246302c9278c1d268e562e63a888b18c63e4c8ea55899c4e3b643298702ab0f525cac2ced926a5560e39790baab033dec757557f9b263d52abec8451d6555ee568928aaaf310e42b555778cca195c85e5575910a215c23e86372ae714a472d55718fba1f6472d538da71a5292ab7cbd1295155b624a862f2a6955ae3bd909eaad3125489d53158c5a4c52ab3d559160d559675b823ca8773dec71b943b252d424e51780e71459426e443803f05ae0dc484d5099911642644639092a9270274a4955639f7a0ef47cd555f86da0ee4aaf5561839a06c2aafc2c7037a39026b8c88b01be03846b88eccaabb28b4a85c0e92a153c667de83bd1e31556e71a8e64aab340a45745465a8ca3fda7efcc83190a3d6c19c83371fbd555e01e947aa9a72bf457f819529a555565018a891102285c9329430aaa7090ca83515f823e457aaa8c1cf20a5479e87591e6aa9f3c04738553d95d22c1c9f0953d25c9553619b9098a1ff3fdc87f954b95fa2bfc9728199032a4062aa4cafd15fe06640ca8eb6aa8f47c463d5545a13e550e02084c6aa8306cc0d85465aa4643fa84ad09511e6425aa98ca03151254c47bd8e3728c954fe5ce8887176240aca78553da4063deaa6cd4d9098d35c607d8d70a90306d401f94809cb33964752923b140554ee111924aaa7338d47125537963e501aa9ac5870c461862a99cab52949426e84d909eaa63280c5448f7b286247d47f1529184ba4a42a97d01b155954b65e794a8a5c700fc971509b8482426a73bce7722e154ae8818f7aa1bb1dd486e52d9910e497496c4d619ac20c2296cd2d92a0d54a62c4924caa0354046425525a68e3064a9252d7a246487c9278bf92262302c96b55279ef62b72a92d28928ed548e7bd8ea8aa432f145e392870d7e226aa8fcba7177154765e794a917e9546e5e28269178d54667fd94a8a99b20cca665517886e15b2a8acdab266d544e8b887e4aa232aac55692971c66376296bd2d72255543e58d8eb0aa1b221c01e82632021542e0758898aa0f541c4435509855a427aa83d07b116241e2a82d0fd1fed4cde9049336aa0744b474391d5a2624b4c8ea912aaa030cdc19c8e24a9ff10ac816515f82ea457aa7ec0351e4d4f4625184af1ea24f4444054fba5263b329e8cecd27a24a4a9d1c435274553e6421883f113553de711936d88f24db289dc631201e248c30b5139a27239b489d94f5a0562e6aa79c9091ead53c687b913aa9df19349544f559b1a3b642398f54a9db1cbc93752c7a58e2202a75c6350ad553a67668f50a9cf223c1379428a8d72bf4a358afea9cb1994a724e438c66390a6bbd099212a3ef46bb54e58ffa1f82a71c5f311355386a11940ca727166c9c954df9096226aa6ecfbd2595536e13f828f293553666d784ca9d2311a44228e90a9af1de4263539388f64e4a6decdbd1c45528623494a0a9ab1e1432c906aa9a751ac7124fa58d9e3e92a68ca8928613fee5d88ba717723feaa67c7971c8551f6082947ca99b19647cd54cba92e4b2e9c192ca9bb315ec2c18e269bc337846ec54c99f7249ec21b904b9216412aa63cafd160d531621a8e26a98736a46da856ea98320dc441548da8da523426554bf886e3bca936c5950b2e49b290dc3cb24355276018949ca97b488c26354bb8fee1fec44d54b9893e10a426350e38b12438aa5bd1d71c4152d632892fea96736ac71354b1910e00dc84e8247202134ae516931b1a563892a57c5c50b861f7a79ec0af2339441e8838f3ca95b1de43659262a9570e0492e51db911e0ed41e590d6a64f0ed41dc8898a2833ef442290aea4c7125c3c98768a87f1b2c3c99366a8cb5194a1f5477a8ee498aa3ad47728ea4502a18d46528624c9a725d47528ee392a895d477225544eea3a913aa21b5194a18910d23b543eea18946521f5) (ReplayFast.packedGroup 6 0x53ee711917d0a2a3e6279ece63036a06c26a5ceaf2acd3a0e443888d04263a0a8a5c51f22853a0e4468e832916220c1be888706d2402c12e82472296352c7c890eb233a00fc1c295bf0f262204acf8f3d06060c141a192db1ea202d4a7d4f3d910e220470083692316467425086231e7a02dcaed948ea95b4a4c712559f910a55cc42b85290e2e450a6d7c4b509664b248be95998ca24aa2a47cf511109522e4438219291535be2c391cf0b813a0e4418469111a3a0c1a084a1110e0da431194a30ef24ae4020909f1ade437ca4788f522960e14adf83810486091412382652b323cb48788779094236bcacf949704fe0a3c1668f910ec652b4abb8ed910ca220427e8dc32afa39c43288e231c523eb4812817720aa3f140e283cb2885566644688831d060d04250888706d2188c3bc90df291e23d48788385110a161c294959928214e0642b862d0a524e048a18fdb9b563766333918c9d07223444382130ef212845448a031d4a405c4468c93110e0da45ce83852b7e3a9c897910f27b6518c8c58b131532440ca528ae1222e3a8c7418883108a11a4311948f2572437c87794a32bb601044428ae924fa427ca6d953727122fac97f8df926ea373c32894a91c4e3dec71a942f2a1e2e945df93ed223a487ca5394b1110e3adc98e931f224a5114aef9509184952c631186311caa375c21c94229d070df444655458a5237d274cc219014602947d693da9d573aac74c514ba2962234aa28343110621147d1888706d211a43bc8e83007e4674951900b1e7a02dc05d92ff1bf20524949865106863e8c4438369070a0e0ca5894451d6e3eb43188e331e5a38ac6ec8e23231a3f6a741c7790942220c234888d2a8a0bcc8788fa3110e0da495c90df0082367c7418e890d0e3fda7edcda30add566642287f322e256643e08dcd1fb53fde4228ff70ca21c0c99e8ed8a297220c446954511ea3cb44428529070a43f442b914b231a0e0caee5545910655142c888651f4943be2c8862321dd5516adf888d11065514aec88871f46518c7968369231621141c284690c4612843bc94db28d24bfcac886512bc2188c2348fa3110e0da41c28d9f1b464eb4268919d20163cf405b94450c62375c7dc55e1a846388c82f8e710f761f0438887130fd1577e65e8bb120562ee4a968bf5181a30749a38e4f28ee4a2460c8c01180d5776316852910ae394c8a58da3259256f2aedc5870c5a1872aa2c37d1119536e44383692546536caa255d9911a56fc44188871f46518c442862d0b0e0da48c5838523fe0df4ab98dab0a52215c23a8e272baf19948a155d590ca50fa962c86510664b12ae9c881292e1e4ca0894c9236e45c2a63c8810f263eeaa9ed53d298d376e7a2890d1bb557462bb85791135573e5cd94f0ab9b1e1421492b8ab9708449964e91910616343118e90ab933a6c50c95c78c463952ab0c1b5024255827f2ce9b220535ce23984e8a7a32f4ca53543b980244f26bdc079214157062c393e6ab7f223443383e707d2220cadf877509421d8c92c868129c151161229444ab7f2234adf833f067657046bd83db068a50ec8058885110e00fc1f38d4b068e219c122824704ba4f443b3900b1ae6091c1228793110235c479e8f50a8772a24753912f221e223419f833b2b822b4456f911707d22c4c5ce8ea3110e56fc5748af511063194445888519260f9c612834510ce280c3bc943b094256ec31184691d4a2ec465e87632572437c2c6858f2946405c1be83832a1a40ac6cf8e232a9231d454c911f1bd22c2c7ef91032ac654dca528e5f26ea2b6c75b8bbd15e24c745e98b07243e543c5d28bb92a5a3fec892924f22623fbc7928eb5220e3fe46458c7b25a64d1c60e8c0118154b367d292cd0d02199c7f255c1911a0f9c43395c10eea220cae387630ece49643408f2d1c461184738870f2699571e25a84b322fa3cb4964868129dd57165cd9502ab8730747fd8c0aab8357044418845111a0fa4adf83450676402c4428887007e0f9c1a38867048a091c12e93d1254646746a58f3d016e56ec2348f510b1e40848c6913aab83221cae0888d07d20f9c1c2833b068a219c3bc84a10ec6220c42295bb0c4611a479690df257240f42c794a31b3e45f471182650ca23acc6e794972aed57061be888cab7f219c44683e91106161cadd4d719ae2222aadec857265e452c71155bb89425032adccc0d183953a655581671559540e7fa956f176243daa0dc77528364f8648490baa0ff058483f543b871e4ec4857553d95d22214a9e943b27c14e4e24c9392aa5f54bc5554fcb95fa2bfc7e585f31dc952a65558dd91559448628b90a29d3f4caca1f8880a73b343c688939c9fdb361c6c48feca5d3343468592e8a233446474f5405a80a3a7a88dd11922353a8ea02911a9e4b3c947514eab9e4a3aaa90fd21f22413fee90f8bfaa94f487c5fc512fa25e529aa03cb21280d529655b94a4a7931b849e4558fab1e223a936c92524d9510624f9440a6fb4df444754cda99a22226b0d0f11ac1516ea2d88869c0305cc7005429a852223aa0cd41911194f566cb93d4a7bb4f7444553e58a864f928ecd1d911194fc69f8888ca70f4e1c4404eb1a1e20fc4846533d9b264cf2977c2e125dd436668d90d89fcb361c7f24ff79f461a128afc2fd22bd557e1ee955ea1c7117487154fd810e)))) (q (q (q (ReplayFast.packedGroup 6 0x56fc9c0888b070a0bcc1b188832b123a24473918b0eea452c779858d0b1e16447c294291eae527c30192a49de72a24753912f2702222c179836315a22b7c54c8aa12b7e0e1444195891d120df4473918b22963bcc50c8e9b2206529456d8af7202a443c88b941d162654dc88c8c251762324c813877518ca35c49c0888b06c62b4454495bf070a220cac4837d11ce452ca0e8c9327421a0c340874d0e9e53829d0c88b05e63a248c58ef3143230943ba948728523a9c8978adf15322a8474d9103294a2b6c57b9015221e445c58995372232462c5d890270eea31944458beb1eae53b490193bd1ef6447c75795671e9a543c9bb8bbd17a6529c892924f2b9e4e843168ae91d525134234862309424bfca34842b15fa2bfc6bb84d10c9a1c3c386870b03324aac6d48e710fc214948cd53a18c464e826b8cf910d0635c4a148beb1eae53b49f68a991d36440c3ba8f5724063deca768b13070a222ca4f862d0c6618a45748ea9289a2bf457f95bb08d2188c25092ff28d210ac0cc88611aee1344344868f20064aac8fd53eda4064ef47bd911f1d5e559c7a6950f26ee2e9c9f694a7224a493cae7526b88d2188c8778efd285210ac7ab4d7190ca4a742598766a3f736d4860549f8eea530c23486230942527aa92d1891e0242dc12592c6ab9f523c5d38bb1197a577cae79524a90f219442792b50ec61ec43d792c89de71dd4af992f50c6250a477984371ead452e44582f306c6220cac48e8911ce462ca0e8f8b0eea452c2c689230b1e16447c294291eae4e9c25786311e1210dca438ed110c62184a11857d0b0219348fd514b91160bcc1b183851106562474488e7231650747c587752296222caaf88e707020ddc1b182f321d61d5c3aa87932322220431a808b1ae249ac7a88079049642dc8c4514ba296022cae182e1247e0b147ab95b7201a1d7c3ba84af236218c421b94871fa63b447798db11e0e388a8a5c881095e18c48739429235e3d5a9d3c8812b6f0b84445836305e6557c1c083771ae2022c09788e72b6e3d4490d824b274e42dc0e2918900f249aaac4c88b110622142c388571fce56242d99242ab13222c1798363110622142c38ddb0c5a215c7f3957308ea1dd41c288e72486462c2d88dab2b11366e44184a12bce4bfc3268dd0abcf579c44152438b0e18b41b182f311ce50748c5861b122a576a744cfbd106e526a6edc8850c5a161c6ed4ff79fee45c2aaed55d145d36be42294eca4171e84a4b920aaab3520caac90fa9d07501c88c55f18c463a3aacfd189211553b623394eca887372c6d98f70a993363ca644e8798323a1aab0c0892ac14e06446838311064e04adf888d2886567caf88e83070a239c6d782c304de570c4408631095e3cb442287750cb2472c3c9936d1f0a3a243b6918d1c46219443188612746490c21c957929ce45c46cd8dd71cba3b448a595771c4e381c6f38e11269a1a74350944f2482226c3eb85b5222536be4468883270256fca21959f2be23a0c3ba91b31ca23cb48c28f85108a452432c941b11ce0e147448daf231a388c71493a31eae45c4a4b851f21e21e849ee81291a6255e444090d321aa43a4a5b93e2ab87022c99655798c6255e2af8c8832b3e510c741888d11ce57c4ae18f2d1e9257cc44055c3abe256fc4468e832886567c9c0888315a2239c54c83852b8604b409788cb0252462c75e8f2d2be6128431193532b2238ac738858f1c423c0430e90b70c6a092c12492c6ab231dd47c28e891f22388c385870d27465642ae1cbb10cb21dd442291cb204e2a24753912f221e2b7c88b8c2519262a848dc8f8b18c6358c1b491eb17364ef49668f2d2be632f44408a191c023a6c58991031d46529488f8adb15ee4054a9b9375177a2f4c90f93530e5652a47bd8eaf2ace3004a879123174a493c5dc958b2a5a570c9a34f49860a0c0c9cf92db1f5a05dc03c8e46ab23450c28f8ed8abe356fc4468e832702220c8c288e7108a1dd41c295f121e2525cac88f56abe321148a491850cb2506c3ba95f10a2e14547ab8f851d123d2471188cb231636bc9d153dd908a1dd432c8f4927ba14547c255f38eea4db43c98f851f2156467968f851d1236bcac855f18eea46cc8c28659283621149ee88cb23163cb47c28e891f2236bc711870b238a3d5c28f870d22854f767c591b91ac64f729bcd0eb26f157be9bb8bbcabdb306c743555baab64ef2af5cadb1c954b363ba8865259957a60bb90e8abcf11a43118ddca7030df4446559f911a0e14441959f06fa2232acfc8850b0e18b4acf8ddb21fa4e02af2c1bd27fd376e442851d0bbe376a7a4cf8b2372358c1b491eb1b65472e39791ca9ca718b42a184391ca547a68c691e8ab0f24347a254439d061dd444683850942510c441884529424d4cae692b90856561c3ba84a1257210ac31184691e921cac78f5587a6a6561c8a58e7122f9578e8be93ada2f6388aaf0d03f265956468c693a31c4557668b8917d0fcd560e2329582a8871284741877528863e4444193532b9a3cb4744870f1ce2388a7d2ca2f1f0e28b2aeecd6306d23f827fbc4650e5e1c0a744c7a329dd510e2508e830eea22341c286830d020df444193531e5a4ae4711842b1ce2452e76c87110e26452a82ac12f02523af2ac6cffb243e5632a47cbb1174e540c5dc8b9b205654b2a5ed4bd1c41) (ReplayFast.packedGroup 6 0x37ee3ba94499f0a1da2a3acadb260a543a749c3691d25399e3178e66a787220406d93c2a58b16748a792c4a5b30e0c9348ead1ec9569ead38c829d5b04d47105157809a455a98fc2f320e934ae44195cd1d223b1a6a5cad115b6352c441514ba0b2250482b53cd8c46128430a4d75960e501a6fcce9b2ada2862a6dd18d2b3957ae3f4891d0fc956ce44288572b6535be6c785171add573624e95cca2ef45dc44252438f4a149c3f3526b911a0e0c935544588561322a3cc88f10ca51e2766c38511193f3e49a8fceabab2f4c90f55dfa89a40a4441506b87d21b5c447534ba69641aa9e3c2f3237149ae365926a9beb22142948dab202643446e28df49c97399471993bca26f2b6c98350dfa02a22326f2c47d0e41530676c8581200549ae442888d24d6223c432859d10a6530482c4f319e6250326fac7e71bea3794713501584324f6a75ac21927bd3c967928eb4a9cb0e0c93555899cc65582935ca891d4e44bc9c0888b06c62b4456f888318ca56fc8878a99154249ac4438b9d1926409cac4812d025e04a41a48b1329ca3b7c75e8c2518022fac80a8bb106fa54348158c7521be4e046329589025204bca728edf184a409c6008ebd17d649ac5ce8a891d4e44bc887888b05e60d8c5688adf222e04b45898ea31762221c815911f1e9a448c927837d18ea0d24a8690152b7e462c6498a991542220c1c2900b2a92097489b8b1315123a9c54c8aa1225e2b7c887862d0b0e36acae48fdf2206529456d8e4b197a530443293c725664a842598eeaa26f2ba457a8b0b2a6e4dd45de8bd3294e302c60e934725a631ec89b95df07264f2caea8e5f231222047668d3d2889577e65e95df22562e94645950f1fbe2c1c9019242a1bf280c23486230ef243bc2508ea5197a437ca5191031fbe5524a5295eaa4872bc4a998adaa02b56249c0888b05e60d8c09695bf0692462c44188852137188c25095daa9cb49ac5ce8a891d4e44bc887938111160bcc1b18ad115be445cac4812d16263a8c1a490271926221c54c8aa111063194adf94e51d122ec41be8381205631d488f909b140611a43118ea52206529456d8af7202a54dc9ba8bbd17a6487c3bc90ef0942490ca6d90b51bf232f4a4d8d75207a4ae486f94a315d22fac3978ed918020ee492e8041279a4b941218245048e097457894a91c6a452c85b8b071ef634ac75b8c2523123aa403a931f2a123ab450b81c501b1426e9358b9d15123a9c897910f2702222c179836315a22b7c88b9589025a2c4c7518bb1110e40ac88f837d18ea0e041bb94e52b7e0d248c5902719262a645508883070a3194a45919d2546402c84d8c250ef62fac12195491e9a42dc8c48e2b02ee486c96c94e92a662b6c57b90152a6e4dd45de8bd3294e44949278c01181630749a394751d12409c31685871b564f348a5886525424a72a3acae915e251d45838f7b2a1e440c5d295c90b22577a9e6cc83190a3d6c3ff93cca9cb5624adf83492702222c1798363231649ac4438883070a22146ed862d06fa55cc6d588570a5211d476c8e270cca53943f09099212a51246fd8fbd028655ac7b85589a702222c17983632b7e3e2a935ca891d4e2a64550912f221e4e0444582f306c62b4456f911711063194adf902724d656246c78d9323ea3d6ca998adb15ee4054a43888b05e60d8c1588d312115521e6128bb106fa239c63a918b1926422c90c812f0252521c5898ebd197a54dc5f58c0122324b5c1c295f31b1652c296bca191d36440c7bd8eaf2ace543c9bb8bbd223a494c7a692d6ab1349acadf93812b12222c179836315a2220c1c28c6506fa239c649908b243204bc0948d3116263af4a438cbd18022fac612918b18ea2ec4813877515123a9c54c8aa1225e443c56f911729da24248a093d502822aaca998adb15ee4054a9b911928ee1dd47aa94bf237951de50c8e9b22063dec75795672a1e4ddc5de911d24a63d34a5391231816493c60e934725a651dc63d9289226e30646038bf5291e40c46c695cea063389c972944d1d522ba431685870bc211d481854ed97d6309463a8bb1204e1dd47538a99154244bc8878adf222e3d5ca769203297e4ef4a998a1915b63a6c57b9015220654dc7bd91191d5e447cab38f4d2a1e448c9bb924f177a494ca538c0b183a4d1c9698c7b226e573a818c8572061521e69887752796213c95a948723121ec47158f84ab9f480c54c8e9b22063dec7538aa12a662b6c75795672a1e2ec48978adf15ee4054a9b9377177a494ca5393bd197a573ca4f862d15d23aa4a26912b15fa2bfc6458199276952feaf98631297d49aeadf93812b12222c17988831d1249ac6cd8a891d4e44bc9c0888b05e60d8c5688adf15322a8493591f52a662b6c57b90151b26363c7ad95bf06fa324c63a9589204e1dd48879117110631945d888e71f1650748c58b132a6e44649d3938111160bcc1b1926b2b7e50741c288e7231647f444195891d1212bc318913b1cf2219443188610af250a480195ad24dd4e9e4408a19274e3a6c61291031ef63abcab3950f26ee2ef488e9253243e452c432884f256a521c3d887af0d064bdc7c292c90c6a38ac7388ebb2a49366e6cd95e70b2250a28a5ccbd28522faca539125249e44c48958c8b18f64b4c9a38c1d1802302a935d5bf2702222c17988832b123a243ba941d24d6)) (q (ReplayFast.packedGroup 6 0x1b449c9536d8da24db28e9d1d31825416e82d888eac9f508c22e8ec0a2970f9c4464d199a32345494b4eb59a3e346c94b55298dde471aa0dd41b1111405626a946c9b93372444152b7a2e2389c33292bea30f221c01e91869b93372444782b7256e3724447875f0ea21d6c15b8fa3202a3724a948885111e165c3af82b30eb60adc7d18eb52432222cb11914aa02b223475a80a124324054440888b110e379c41a87ab0b2a415a95bc88908d23e8c44690ef2432405495b888aaa531d6c22e95291102028475a4dc99b922224b2788831d6b0adc4468fa324ea1d7c15982ad094650342c7858d1f0a221c7db8eb52276220481f955383ca554c8b554b788b252da6e4c2b71f464f4c6e4964f0ebe1d4415987490eb60adc7d184a3111a49d46de8ecd29ca4684807964f0ebe128c341868129c2220a807c8871f6e0da475a903f211622048c4900f0c623c247158d3b2c7a46fc93d945703e255ac905888aa8af3e6ca2b8dcb1e6637ac6f687e92412371a6e5d27b1102372c7cd84bd1cba10e47118dd3266d3726b2784a31b92593c15987490eb60adc7d184a328c62214446836920ea53940f381e511164e944414dc9910e1a0c717875f29c2220a93ac88d1eca232c83a53a5ac4648b2a31c75f1f462234a31836920ea422c9d28ecd2c7a49d28dfd3991f7a2074828564f8142220405180a50ebe1d44159875b056e128c4469015110e593c7d1888d025a3d9480a888706fa3b3434196252432222c44087510e9246fc6e48683111622043a48dc11b763e148be95ab2466220a6e4cf351b9212ec27691712c963e148be85251bde4eac7138ee31fba59328dfcfa30d021a0cb1288810ea21d243ad91bf2ca23d94446962509d64df4b248882a6fb222c275917111064df49cc8173110a4934294917d2c8e4eaa9bec88b110613ac828937d1f7a3b8c8d2917d08f21c6c77c91d71f7246848f55651899a3cd43488883111655d423c962329f5593e99f8e2d1bce592c23c904d11055936289939aac971174441564991161e8441a91a4ac8f46947718fdcac8b0d8493f5643900e43028a5d14b111d59068a5888eac7f220ca11962320bd58f69cc8ee3103e43528c3c263230d58ee71a9044ac7348d47135281a5023d92b1bd14b111d58d67d196249b7b04947d183831ec9374e6e98dbca20b548488251e98a2647a269fc2e11a7d46d617991b4a13307bc84c51d3982a4c748e9539584420e0c9ca50679202419ab19c36925c158c630b89230c25499e31184c9099610ac2319170a5c70da4971535f911e2194370935f127e499ab17c5912c5b20d483255f7906657da9a7d34f1c4158ae03795e89bff221c1b08dfea1cb0804872562990ce41d2b13cc8b18f64b4c9a394cb183d58964468d632115588e7de88352935588624a940cac3f41047b953d98e6a1cf444d5557910e098caab4d879b0e360c6c293d8ac3b193c954561b8efe48ca776c88f0b1621447765619a04e2fb2769c5a11da5585eab3950ea54f16449535615a28a222ab09c7931de15836b068882a947402ca515459910e0da468a8d1728b1584696e908e9de7410477953a1820e4e8292ac38304264952b07c545211158361f490eea3c301cc8f050a991160d8c8544d2da382389a854d0a91115350e6a18d2cac1720d4b02560988f614a497c96078b62176a86cd0d90322065c44c56058dc24a7a806d18d2019580e31486332005514680194509c233844447560190ce2194a4d4e45911a0fa49ed544fa89e1adc7225283a5064d0aaffcadb24fa2bdc90055fd8a5614a47f455fb88d21de426555f987d24d9269fc8811c4240fc0258d3eaacf3a947458aa12a662b7487a956711054c568c69314abef223c43286d720ad5636631958cabeb0b0cae1504d8b1e4132ac8c5451ec94e1e440922f270d3d261ae9086a80348bc26451779b8645daa4ccd9108565262aacd0f92ab14a2e574928aa97752ec6415551910201e4aa851519c424544a0054b788de4132874c25111ce095a8c2c8890db246126f2c7931bc934be78084db20a546568ca92931a5d434e447884f27d54f7642884710bb549261b492489e2b22043c988811dc60f44442847d1e2949068c4836906b1513e8f286b91c8938461e88efe9e0f223c4198f069bcf3e14a014f07a29e415a908c26b242135466a890ae9fa73f4c960503785be0f3c81b4fd39ace093a8d8c669049d56de043909ca3f71e4c78a55bb9e9a448a9f6c35b04c2402a955c5ed1c4d4b666878d1325b135de1628edf2b853c5691a8f14a5b30c1496c53a1824a35c68ae81569de74e7c71055258d9651da97bc6cb0f2637eaad6c6cb10761cb4a3f4e79879e0b8c7fe55998f4656629d3c77925954c067d1821326023e428e0d1c1110d366e05880d89deb223c2c888651de94ed64478591293f20dc8a54f9f9cba3e7c73b535f911e16749af5361911e16449b055cf8d96472a818ceb7291f064492e54bf831e49727aad1a3058a0ae2997c4b3265d4fde09293f6a8ef1e4c257903aa7ab1a04a1154ed9f0a36ca9f0cf571db24f82a7bcec729ed52c62c3862f0c393ab609d8eaca14f038485350cf99263fe2864d0c9219e249c44255f3908a48b296bc47d1db2199442b8726a90f11e438d4e778fda1fbc73b5417824a505aab5c293050641429fac3d127e9) (ReplayFast.packedGroup 6 0x22043c987611b4a51dc44386071116388c333941911021e4c8db8ecd298e2214a6495d322e2155c7ea90489f5f22346a9830506064cac440936b1f5e0bfc9bf900921e259c444581af0356128c842967111163cb4825877f110e22341828303265622049b582ff26fe4024b38888b035e06ac2518e9f060a0c0c995863111013a7e9f387450e8e3a7c4408793236e43c476694c9292e389c44084970f26498c7f68e6b1c453a7e1b49086a10b421474f86092cf222043c98609236e218c430888d0c46222c3a292fb0eb23fcc4408ecd070655e27f9d0871fe6358c4438db7085245c4b3784c9205a504441e8e09245d59e6b3c8ecd2ba559e6440888d1116421cb3c8ff3110e1dfc6c356799c46199c8bd8369110d3a7e31893e69fe722341b490869aa743c4869504b911a0c14181932b11024dac9bf904b2ce23cb4445504b9236413e446852b060a0c0c7d7862309464cac44091a705fe43c4b38888b209e220433386651c4618c4a4b904aa09f413cb3b9170a09f0c14181932b11021e4c17f90f12ce2222c0d381a50946067caf587e9110a21647ea8fe91a6e41f47d68d411c52348497d95e30ece221c304904f292e3ee471b8fc106d2354c7f98e251bfa598474f56778c625322825c43920953a7e7648888a6ff43c405280a321a63eb4446566f9ac60da48d28886a387470c44052b188f2471a804c88d1a5243c480480991f5a434a804c88d2ce2088494a8213110d4a564408fa311161dfc9318f2d27ca4beab38d671252a223c179888c9a6b4f6460a5295ace243c425192951a7a028c69a8099110221943708793287e1d9c4449009256259ba94ad671252a029481c888ca52b59c494a86e110ca59c4251879326fe51dc3b38fa3229a3a7c44652959102027481c888c9d3f0bd417b90391d3e348494a8888a02b188c43286ef08ba413480a903aaceb1934a11567388c651b2b38c1af237559be7de83bd20c559b644382cf007e456a855c88907860a8c855548da2a65232b35ceeb20b54dae22e936aab53078cad450fba8622b447548ea5271a352c441948321f651ac9728e37252d4d269a4888cacd30ef47ff81f10fea0c7ab33cecd24e9599610993dea48f0bfc9235663955a2aac57e8aff28d617ec80d5661910e0da4109945aaa9b222c0f7954cacaf51acb2b507983d641e2791c887006e3c8c6998148acbf2fd4aad952cacbb3e143b24fd19a3a347c1098eb703fe0df49e0521d825e086c90e4f37a1a23714809542590b2213ca124de39bc641bc79b8fd0acb74684a45531f911a0d8498f5659911e1e849ae5657a0524b944428e31287a3892996cebf057e4cb2b2ac6650e661c9281bc1cb070240dab21c6c10b02590ab29c88d208246b277cd39902e646aab23c0a9014e4312926c88f10b2215c86b817311094df644690411ec9584e23e88572c255946440847d0f2618bc257904eac9b1b8482d513791062b4489b4e41837239027eecd631d9a4232771d14f26b9491e1b492469bdf358c7c5564b90b2214c7a355aba5f658728ffc8851e4211d442b852923fe36ac71391710cca1faa923c213248d36ee77590d29beb221442b8df4a90b221457390292909370676395849e0f223c3678f069f6301b403990a09e273c4c7d853a584564ca2858c92d216149de441846324ed518e878917d2432222a99bd2fb2bc5374e1828ede9f67222c0f48fb29b8f221c1b4803f203d4d2e4438775269550ee446822127a539ae21c8e6aa257223c1de82ef1c21496e92d8e24ac4f2fd46069129249e44c4b13912aa65b0284996505b909e416c4929060a5134a24a1d8c1a9e6743c43d091bb1115372e1f382212565482eb188882a13302bc5014fb1911638947d89098a8af4ee4a5d5269911a0894934563d911a0dfc17f908ca56709bcafa50b3839e013c0ab5067910e419c8595153899e51b49bcc041110d4596443821b22c94f260ba817720814e269c491a1213d3c8e01b92929a77220424b87931e694b36179888b259a08843678d3b0d023c8c179888b10664f22791c6cf04421a0c69dc2f3111619648788d3b10ca4aa47914d3b87420e8c1828303234634ec179888b2c1a43c49bc91530586533472890a11066219495984b5110a40943b64d3b860a0c0c8d183a12c1a1b3c9bc83050606388471482f31116454c16194cd21e2220c796846129de388a9bcc2b926f212bc1708880a6f3495c15c886526f13c2671184392335514e443821328a5403e99593ccaacf44bc5448ea6a8a351444445553841e554aaacd559110535de1088d76a7c34f8444452cd8dae4b32a7dd4fb111543ee74a90fa9a7f34fc4404e959d2a559a941cd0d250545467569150ac2f3a54b0b54999b1e52626b7cd971add3a664608e98a0af223c13783e721a9495e4329256ac3b1e8cb0e53f7a7ee223296cd2d911194fb610993eca60308849804e679cce2202a0bd41711193a4e1098e92abcb0b4caf251eba3d6222aac1d583111136be6d788889c87202472155c18c5e570274fd33f1d3d53be36694eea8ff51fc4444f47911e3d1c86a5063911e418c49c9056a6274c4c4424f4f9e9e223ab15c2752c55439610790e49da7150476951e1810a478292ad2551119561e442958721a134be31a8d2eab5b56b444451b1a1d646c28b4c22322d14e7e112939ea727))) (q (q (ReplayFast.packedGroup 6 0x4bec23d871727593c568c791e9246a069c0d790092c964eac70384a311024b0c8fd93eb0dc23d1c44085231e29463e8f49235034e06bc804964b2756381cb38888b0356128c3d087dd111e22348c78f731f163e8c4728d630c5a221c8098f3708f61dfc8be933f1d823f827eec77f27ca4bec9314f158f2618bc78a8e6708724bea8f7d44f0caa419aa62c8871fc2510432a94c4a3d348d49d591e9235622028f4d671111647a40d781a7201248d4b2593ab1c0e06ac25180a10a5218b4446893d0f4a1e8c8098f3708f645f4a599005110e1dfc8f7888d1f16358c49b871722863b348028f65110e3f847d18ec1203952ce76683830fc219948c694b2a3df22347c58d63200a3d944438fe11f465974760c4290caa183c8168e271b5a51028f4d235034e06bc804964b275647a4760862d0a521f8c38b90129d833b0444080890142069c0d790092ce206ac25191ef1d9a222c44690051eca3f744438fa30efe4cfc7c8860110ca1b94828888324ee3ef46db91a4a3df069c0d790092c9647a429487e69d8348d49d591aaa3d348d40d381af2012592c9d58e072ce2222c25187f123d259c44459235034e06bc804964b2756381c0d584a30112028476081af20124f12760c88d110e1dfc3f8862d1e4214a423a8def1c4e10ac76090fd1e42199c38b87d10e2a46347c88dbd23fd3b068a193731f464cfc8168601235147a6440862f08fa432cb28c88108fa18bcb2851fb910218bc23e91faa31f22341be918ea4a722341108f72a46b48d49d5967111162194b058882a46b069c0d790091bba48d47a3888f2c96381cb38888b035619943f88d950a524afc92987e1110e4dcc44686551bde1dfc7d18fe11b6645f423d9438a31f08847b25235834e06bc804964b2756381c2519235034e06bc80493ab1c0e59c444581ab09460224316888d1f16358c8c785292c961dfc441930b1e5a3e14b1c93c51b6d463e9e28886a46b2204317847d0f2648d444185292c73389c8e784750bb5594e7c5888d2ca60e0c856814521655946b2887931b9a58e29d5c5871105494e3f8866524a64f8a703ce071bb6220aa31c51f2af1494e7669004a90f1b8ca4352138c5e484a703ce071119377644783d11e8d381e80481af0356381c44390092ce2222c0d781ab09463774929933b1eca0df4a315253894606ac0d790091bba069c9298f4710b2223c1e8967111161fcc9d5877f28c63e8c99f86010c1e18341e783cb1f16147ca4b92bf100e19a4333918f23d240240d781ab1f16223c0d392531e8e0f2c1e78ddd10b20f44b38888b0fe64eac3bf946309463e8c99f860f0c02525c40392bf0cd2463c333821f265638b47118ec1110547a644092630dc647a497d4e0786d23e2a8c7cd6306ce0d744738fa31c6a365c6c98d8f034a128c214918f27ca40b49c2888101121324a858e0723de0b7411f8fab0d8e38e436485090c76142a8f7c25129224842a31cf651d9a525a9d5c2211eca147c9d54ddda01259c444581af035637748be9463014208848ee88811eca18c476685430872375aa31cddd2ce2222c25181ab035e40243d0888f034e494c7a383d122fa10a43d28c0110b22e6ca318f8b1ac6324c8f7930f0efe1a0c7f0934b267e40b43dd87b917da1834307860110c2218c6a0938521d23a2c897910f197a2ec4631888b11062b446ea92251fb22b7c57485ef0bea445c57a952116164e3488d8adb223e2bc47a68b07280e4dd45de8bd3294e302c894924f2b164d1c60e8c13182a4f643828807228543a625186830efe4cfc43086010c1a10a442c8e352ce2222c0d28d871f22220487580890992147ca48921121d219a44418fd9228617bc2fa88071dc94cee3bf88650dc240726eec8831d8336246c1925328c640240d781ab2ce2222c0d381a50946067c28b86232846117498786e326164dac8e3888114323c04044809d14063bf49c6842d1d8220d42dc4ec195123e2c1b3835d15d2188c445851723de223c65e8f471d820f441e583cf20a2557475e9431285e2ba43118e3511162b446ee8e8f108a17dc5f68fc92676520c6a28c13182a474c0a6829f25b9518e80481af035659c44458c25012e02841108dc911023d94766837d292e4f143d1888727ca220ca31942326d5494e0d79671111640240d58f8b110622244228369110e528432c8fce9ffb0e047fe5483a2223a6c745912f15be445c57a8b0b280e44646498bb11b2e364c6318a9929a252a4754948326ee2ef488e92531e9a529c892924f2b164d1c60e8c0d17ea54645449504a01340244414fafa99215a42b08f23a2e250426a0d40f20fb388c7c295aa9a6f304c14f8c14abfb15a42b09410a09f031c0608a19145a50c27ddc8810c5e3eeaa6ad4d5110d3ff61e78ffca0f3097483c5009a0122232836d06d122e41ca99fc765126e1d8a804d0090b22223c2c7858d0c1a128c1828303267e4cac44087932cba221c25190090c0a16342c78591111e0c14181933f265606940d390f10b0e0bfc4408793236e59c444594c922e206ac0cf8369042650847669411292e14ac8278e27229a1dfc33292bf10b257f469b907d1f5a3504791565d8efe59729bfcfad1aa540268789671035e069c0d284a30c4640249bf888d1aa60bfc1828303265622049b58faf0c1e3f5436f946e9fab22049b585410c1e) (ReplayFast.packedGroup 6 0x12543188d1d20361e4c8db55a5aa2238a4878888d05e6222c9cc866511063cb49b590c2a0d3398c83495a49f3f356c7cf93071ab6352454493992be252146e4817302f6398c984932b0c5a06740d18d231c6e46ac7908a191e0211d474d90532952012494d4d239ab64cac29490f11a4646ac42b888d14320bcc994933911153726af89485260e2c4ca878dc91432356c8348d4921e22234179888b044a342444685291512012c7798a03286228bc51684fd0a0645c442b936e9f3f22148b38f9f110a356c8b393071aca35a49c5804b04ad3e7e7cf8d2527193e7e44281731626543c568888322ce2ba456d8af1260a54f45838afd28d650f40be8e2500862a2469291031532048c0ae815707062232692cea514064e7c4464d239ab6348c6928f9f028e4a4c1868e7f02063a347f8830b1d0248746b053299d362a24a888f7b22062a649948a03286254e698d90932a723f8a6e4cd5b20d238a48d090f111062234179888b1e5a426c97d90e3255246329c5c22511194a6e54c952aa0d3459c89b4f9f867a2232af8c88d271a3a94501939f271a3a6c50c8d5b2732459c8d553079ab64e649838e9b143257c49838ea51ab63a6c50b8a031f3e2232af8d1672355460e55095329f3f34246a48ef2a60b2214574817f26094c1e9c694851a92220c5688adb260e3e7c9c68ad11a92356c4418adb260e0e648789183111a0bcc4458f2d1112388471491a11cae57c48c292a91c4557c68c488891c4243ac4438ed706d2421caf8877b058a3e42af8c88706d200cc12290769f3f22346ad8e211f3e280c5449555209e43c4179921d110e223471082251106222c796888d2312280c5449555209e38848d086231c524bec02592a9213a388c2168f5ca4f749ec8b84f9faaaa2a2402480cb1532286488195309ebb117477e5183a3063d746a48d5b11064e345688adb260e38841cc888d1ac646248208f9ea307222c179888c9f3f3cb40198e29210e093491b82af21d64bec1228f910efe4b826c3c18303022ba4982cafd26093d766a48d5b11064e345688adb260e3884019948521d646841ca839f07460e648789399111a3d74445918920da1fc46c3888321d624544318861044a3e7c96d88810c6239dc8c18f632be1361e6c3888b111a468454488410c4a4ebc834877d110e3b5c0f583692a22421c94d938b1ef5361e721839507320e7c1d18f5d111635248758ef32732220431884af1cee45e43119494a71705449c54f9fa1d648dc9c2923b110218c47cf506da0da222a983c17b02ee4c1cad2548591062b446a5950f290a05cc5895335911e09bc99a50b7842e42daa6ed0f105fe4afa800c7a121a53ece6fe8fb29b8b37146e68f34ab1b213c367882c9e733ee479c54398382072c44c53afa75e222a7b4cecd283150be44486cb1ee137de330864b218534ae57a8b0aa49b223c0b98ddca45b222491694e4a7272aac556857f0b0a226a94acd831106188ca11845d0a2e417a8d6cfad2359594e7f0917ca3bb11a42684df19be222328f4d1e9111937c61099420a3d30e0c1099416ab6b084ca0c5227a44e45c4af54f9f9f3e220273bc88122e239dcada5009835e06ac0d3900923d222146f891dd01322234b29838302164df28eecdf1201247746f8888d201206bc0d592950706401294ac1af201237c4446929511ce46b294ac1ab035e59c480488871eca4a544414e079f7a41426f8cdf1111e2a64ab38c93111a47a457488851c0e4024b38888b035e06ac0d384a3272602240508a03184a3a949c68ae124fa49346ee93c51a56221a926d24d1e8e21641e583cf278a221c5cd88831e5a37dc215842925f62ec47c5836706ba5574a1784632ce6373c6e1904d1ed250e2a17c88b1e5a4bec8228a031d4a2a248819567221e4e3457091172236300465e93bd1c4e447c33295e30b1e4dac50c9531285e501c9ba8bbd17a65634a968bb921f62e926fbcf2d0c46221c3bf8e971dfa132422e8f85267e183c6a08da91c4e37bc6fb5393835e40249c993c5110d49369e288890d96222c44394a111054e4e25188810c6253246f8888d23d2221470390092ce2222c0d781ab034e3e2c6f79393012e1e4c8db8e27249a222c4408631299240043c991b71c4e19943bf8f4729ba21646c38f77290e45f2926c8890d9649329c9c88d201259c40d581af034e381c6f884a31bde3e2ca6e939320122204a3b87931b92500aa6ec8810c62532444587930dca1b8c36f91b720a2220c7138fbd0caa5774a7d5001911e37741e8888921ae40043c294dca72759c444584a3035e402470388810c6253249c986550c1a22340d58f8b0cca220c9b58f2d2bba4cda926c66511124e0c76c8fbd249a1c92695c883111234aca5053939102389c3c991b69be32194b38888b0f42213c37092a7110537ce3328df31be239ca82dd05b111d59ce3119672a3d347a4444877927261b2c70390092ce2222c0d781ab111a18b47c58d631b7247a44449671111621144414db9a5960da444391c1286a3e1432c842b20de148c2a08db8a3d347a491a81a7035e4024b2593ab1c0e59c444581ab0946463c78a8089014202649f5888d1f163dccb0f8d631f46239431688870efe4cfc307860110c2218c71684291d2e5312716c8870efe38b497d8f91275a432c441930b289e388c3279066a75b)) (q (ReplayFast.packedGroup 6 0x440c7bd94a91e4e45f422e8e8f0b8e19948a14ed7911a3b5ca9a55c9a73222140b9817702ea220cae4888502e61254441862302ea05dc7cf93990c62571c6e28545111a4f249be8383153251d472c8d631c415726a42938d1d4a5724501888d1e17358c7795647911a0e0c9be4d639c5e4dac8c6547591062a249c6910328ea598c7bd4df99d4a440a8a0d141217549ee93d8df9025a22326fcd27b2732220c6fc938d0a8a57226fccb132a1e44dc93d88831f3e15149cc888d06fa4f244659629279949ee441927b1d3628649cc8df9110a05cc24a86231ac64f4c43390429ac737e444293c9111937e693d8ea51d3628647cf93991bf2188c6b1817b02f2591c820888c9ac755b424a862f0c3a22349e98f8b2372491c7d18d631116221c43188610efe3c2c74785df29313c2e4438a0308ba130c785918ca93349dc4438e9b1432526474791ef1c4d591e93d8df91ee54d0e8d090ba9bf3219c46a8df89adf188c23488451add49ee544938d290a49ec54c910326862864a98964725da48eab23d38d290a2a2493d8a9922063dec44186232cc651d4316939920d238bcb2393d310ce23546e2849926294266316886711aa4e2ab23c21f111937169cc886711aa1862a9ac88d06d2391484588672a694d0e9c69485151249ec54c91031ef63e7c9a188832cc651d43c98dc4a28346848a05343911a087c11290689b8b12bc3169399111a3dcc1be886711aa0f9c844914727fa221c97d903a9ed7342c6899068a4f749ec442862d1f3e3dac4468225271a223410f90689ed73dac43388d52716220a93dc88d1f3e4f24441817327323dac4339554a7171284a9a555589425032af8ca891d4e4e34af895c8a11322341b490889a431e3c8f2552b8ab6152c54c8aad2a554bb66858d09208222326adc8891cae52827cfcf9f1ab60e441cf839921e22a249cc92ed1a42285c74d938d290a555431884af0066220c77c8793111a0bfc179812f11164e2c93d8a171d362a2476683831532440c7bd8aad2ba6151cae3527ba10e0da46b188871e4e49ec6e2910315324d0cb238a2d2862426405590c49b8b3dec8db94a8a4f7222c422863106d2358c443865920da49ec6e28f630c464332793c88b0caa1fc48364d21910634847cf8f27111a0bcc44592ed094634346a4903f1c524e643bf88831e5a1e4c97d936b289134867cf8f271a4234a46ad809d010e280c752938d290a22344438369213e4534179888b25da34346a4903f1a4e38a41cc8f2d210e280c75284a30f264bec7ae87689e4f3e7c9768f2700963f4c714888d05e604bc445909d246e1dfc2168793260e220c79686231e2e11743338e22a60f4bb42578f9f1fa63c9c878888d025e52741cc804b246e1dfc84e842d260e18c41798f112bd63b344038809210e358ca009233110550064458883234a188c41e884128014c1e26b84c90c46220aaf5d2ed111a0bcc4458a031d4a4e343bf82ff095e18c478895eb2466220aaf5d0f1110645c4af5888528ea4c1ca694f279f3e34346848887006e3c9c8c4888c9fa74e2c7cf52eda5da222c179888ca5db223444092ed273e3e7aa3ac88515d205cc5688b1328e9413ea9e950ea5db3e7c446822514323a6c9c68881151252145019431145a28bc28188831f3e38a479690f11a920e64a989103153213f444682f322e24bb4711845d0c463a6c544953122062a640248123140647a41c18887210e3bf46b1842d20da427432a904f1fa64ca2983ce37292e389a976d171024634241c1904123d2421c4438d630c9e41b27cfcf9f1d3628649cc888d0606459c8d54f9fa71a41a4181888cabe3156c2a58a99155a460a6add3991ab657c44468f9f1f4604bc72c8f9f271a52149768b132a1e4c1c01992ed271a22340978e2905e6222c17f8fa3073243c4544939911062b447968adb2b6e3cb45449399248a22340978d0915120da47268ecd02aa2a648818f7b2cc62c1c5788ae90096220425787931f75491644386811f0a4b24025804d11022a648819244ab6f48dcadb84a3110218c46f58881111622347d191a115123e14ad2910315320e0c8438d6320da1fc43f9940d2b8e3ee43a685591cb937ae4438369210e3b34056814902a22a648818f7b2b4a480cb318e23160e50346f58af10e9a489c57455f1a2ce41a49c68e9b23562862ad2c881248b3decb318b07281a2bc43ac90e315d14c1e976888d025e3e8c1cc9307111a0bcc44591a121e24e644418f2d0c464912983c88706d2421c5448f5d143254c4881838315313d769cc84a1110650343a3862305e6222c17f8ecd1512571c8d38f5d21e22ab4901854722e250427aecf7b22060e0c54c5245a48a3e1434a8f5ca48b1dfc250888b281a41b4430886324cf3e5c93352ed911a0bcc44588831e5a04bc7d192ed1f4649140258ef911014bb6aaa86230096524c9768887085a3d747c24f9f9f3e0bfc4464f9f9f3e220477c8d5b1f3e285c74d938d20d252145448881260e4684589950f2b4a57c46b28d692716013412d8383111957c64408a171d364e34af88ad115b6220c09193051106048caaa8033110243c49cc847d10ae4e2c9a18e850946177c3c98e672ca215a4aa2530595d24c145788b0715fa51aca1e817d22ba3894022815707062232af8d3992355569654c91031ef62aac55695a51102) (ReplayFast.packedGroup 6 0xbcc1818fad11163cf4ac48e630192394c72391af1ab5577e5448ea7225e22349788f81111e220450c8e011d36221457395df271a480489b8e829f2b1a04ab6c6df2c394bc62508b131a522e74978956d14323a6c745912f15c23434a02953715a257faab6cb132ada3e548978a891d4d3e566868f94a5e34bc43119569208615042a1858f0f264bec6f352f194323a6c9c64eed8f423bb27c0cf810b222c4c5448ea7225e443c5688adf222e5014a9b95ff271a3a6c50c88652c413d1688b8f449f033e0497888811a522e742c892f510ca4a34976960b11154a36432964c9f2b50147ca9536a5e343c444692f107da437a978cf81110222346948b9d1e660fc43d787b1247a4bc2b2cd53728093d167a294049f2b2b8493e4f819f0221944428d29173a22341098f9515123a9c89795df2cb13e564458f95143212bc41a862d0b2246bc79f87a11e0a356c946935d21c64acc8114f95910a2a24753912f2bbe2b9c74d938d2402446489b9406acb32b4456f95652232501c89b938d1d362864a0e96589f0316440da803f011234a45ce8f8123de524c7ca8f6b111a04b41b48e01042657dc8239293111247dc75b82cf25d53daea4991ef15123a9c8978a191d364e345708d0d039206d401f808911160dbc446812d0426411c7b5929315a247dc88c8eb715b6079ca038d8728ba08f27cad1ef10ca06b47ca94810b22582aa40c88b0dc206d401f8d29173a0dbca4092931d6e4ec4952922b11123e8c167823c9f2b0fb44464f818c62164431184951f0222347008591036a0fb47ca82192a764cb4a3c88889f033e044328e7b0efe1a048c6845d22a9352674d8e8a9a5334a45898ea32ace3522693ca191d364e32694ca891d4e44bc6948a891d4e44bc887888315a22b7c88b911b2bfe4e3474d8a191a4e5962694ca171d364e346868ae122362b44aff5565910a2b9c8148d2aacb3223c2c888650c46402401f81b50c6239ec8d7888d0a863c14b2c94791116222491582cf2aca036c03880bc9a4f349c8148b0b1a522232693c8851c022232694ce0115ce2bd2742c47d10ae3a12a24c1ed20153526887911715a22b7a69dcf0109e634ea686d10f15c2445a900cae115ea4802aefcae7110a443c88a911720522b4c56f50f9a1f2577a866c77f09424cfa7b1c88105c23b9270bc3691c2d431675b822f1aa14aee1b08e5f25754a2e2a291b8abbf577c9454ee59102013caa84ee19dc23b947c85019a636424c80c8fe2a62b4684a72523bac1a219c9da52ed87d6223417990dea3df220404481c9278552668c695c69cab04b42a28e54a2db45b483a918b1d9a36aa6b1c88101124af26e2d1a10cb2522aa9ac7931f2152b60f5836929594e1e9c3888e9d1f186c48a861cac93222c41a87a12c92389c496933ca4ef220421c8631238545e644285870c5e45e2acbce231f0a4634acb934aa50322341f49280a1ef3f14b0682ff076555beab78bb121ed589616295c29daf582c44551af8a824f9a904c881241246bc7134f0ba7325034441552b88c23e6a72cce59271958be427962eac7b2234092963ca7df04949f755f78f4257da8d5d039237149a625092b8a8f3223c77a894128f148c691884ccaacb0d8410993e9007e03ecab2521990b2213c7a3506985c2028413782b8aa633aac1f88f24a1330c9c19281091d6e4f0293ccd9724f14d5e8fb8d7aa6c3223c3679360a4f709ec3679050ac2300f4b084d21911a084c9e9538785fe3772b2dcbb1223a447ca7a9374a99f18c44318855299d3d261bb8f48a99f2024a674fb5910a0f447da4f9b91123e6ca7252839c4241040199282a99b2224a6688332cb53e6e8d08f9a9e7f1a0c9f2565bacb63e6a6b3d39504420b840278d671e7d407e443803f06d20b1410c901ea2ab1bbc2d1915509ba1d9a70bd189210d384e0a290b2a027188c4414f45abfe54da7b5cad12bfd535e25094d69dff0f9c43387669f8b3f1447b8efe9f3f22348f488f724a93b9e8b38ee6a8eb0dd41bd88989bc7221c6c6842b1bc641bc6d6856ca9a353447545437a86e22329bdd37b1115430e33390c2ac7758ec8e94d359a6a304a953c7a1254d52160db83df06e24ffa88ed11d17622ef28fcd1f925655726441888d2b92285c74d938d290a220454494752b9222049cc8f9f10ce2354b104f9fab92285c74d938d024a3e7c7b55475953251d48818f7b15562ab424a85851e8a1e4c7334f45910218c49cc85490a9a4f9cae3886108fa05cc44093991e8a404c7098e17270e218469055c99f3e4e64ae48a191d364e3493d84a126ae220cae48a191d364e3493d888d1f3e42640928f6aa6af22140b98883281a219c44681251ed53e063bf84a110ca3e0c7c09356a4f7572450c8e9b271a521493d8f9f15122a64a3a91031ef654c48fa92030c5a223425088832132188c2949399273e41a410f96672432222caebc8572bae58e290cc88d24320d8c8c595daac13215c2c496089ed73dac93496471a2241a2ae4d3992b924e640bb91aaab9357240ba91aaab935724a95886711aa55b4441552baa564e648d5552bab9218dc93d85291f3e2a249cc81731106571c31184950a8a150c446952b11064e640b995c7271a3a947858a02aa575214a958883273205ccae38ea51e16280aa95d52b1dae221c9e491b92c8e58944458a9924ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e8c112821f2792221c7738f4721ae461437288891f7a45f46fd9321229219643ba947f1c32218494287b7061e4d2c6d9963d1b3a366491285ff1bad404e3d0888d202644443d187a52592223c8e393d30f4a444486d87a31d8a220c9cc92c928193b1644687a1111e0f9c3d290132222436c3d192c9238e3e0476293cf0f264fec36c9366a79f223496490f1279e220444783d10fb61f743ec87d521e2523c9c890eb29d601dc69c91890402482c7e890991e06355c841520b910e3e147388882a9d71f643ed93910a8a04941f183db07a253ac7d483271fd218d490554eb910e3e147388882a91f223c365812507a23f1438d948f21d615141f183db07a23f44a758077204a42647819189210608046ab548f910e3e147388882a79f42244438f851ce2220a762c88d0f42223c1f387a5202644443d192c90ef24cfa9fdcf81111a1e8444787dd0f4a1f54878917d1f0a368c4438369111a4fec09286312c1e15aa7d4d0eb0fba1f547d4824f270a15ac31a8ec51fd242640c8819724b9355e6ab93cea9d70f446bc93c104a60c9c9c294eb1fd135e61e888832c6218d47628fe91af2523c84c51c78d964c8286dd11120261e84447888d0f4a1e8c1f490db0d964b2499051118f42223c433901307a23e0444687dd0f4a1f543d190f110c621848888f470d96435c7de91c71f46084c98088870e86196494287b70f7e0c3ca21934b11064234738812522fa565c2a18d990bfe180c6f050dba7a6223a6f0cde121b54a164468213110e19643d0888f07a243c486b8fbd0d9643547a387a3127a4a147388882a50b4a148c6888d0442084c44387a50f464b248be930121d63e8c3ea91c5110651fc32c8d3d25ee3b64ad68ee523fa47ac4009450a50b087c8209189250a37bc87951c78f42223c43393d2a2231e844478867111a4f249e95013911a1e8444788892026219c9c393c927a5404e80987a1111e2224446827304ea43c43d187a520ae44448c4888d042643c47c09088a2231b94444826f110e4b2498c8d8329c2220a853d35724f935ae8178d6b214d3efe8208fbf1c41404e3d187a521e21e84446888920ae4b2444190132222219cb18854329c14446446888f1dd24f249e95013a026220c3d187a5259244442c791c6a223404c44687a1111e44441f388671e8a1e9488a82132632221a88ad31922293d163d0888d111218c4440888f22220f8c43383db07ce18d480983d11f021e941a58f451c5605dc03c8fc51daa3b141db8109064e4c649e09031110d3d16446911106961e84447888921e20f9c43390130f461e949648f451b064624100916b2632221a7a2c7a1111a220c87890570f465382888c7a1111e223477493c927a5415e44783e92499404e80987a1111e223444483d10f4a43c47a3905710ce44443d187a50f42223c1e890f111123d147a35111a5f624dc8888213288e221a809c7a50f42223c44693c921e21e8c0b992c91f0249d44338f0aa2231e84447888d07a243c44448f4710ce22048889057288e445271fce3f0e761cdc71351159f0243c48448886a2231e84447888d11121e8c3d283d121e23d1c1f492c91f8a0edc1f1886707b6415c4418f8106961514b188635288e221c910918900f23b547629099064e064492e93c09e8b22341f492c910ce220c97d8d298a8644ea82ec65920b93e061be888cab3f22341b4959ea5e34bc47c08d2910ce223c5898f451532443c5448ea715424444a509533143247d49019663222a404c318888d04264f4c2c385292be239549e395d7111544565749115280a54dc6958ad1225d44466948b131e122b4488855ab8a8638ac7c295ab23193d16978886723d13a6e74d9533294a4edc7f254a19a922a84a528a891fc93f3e4448659108a3f3ca505111a2223d12b2cceaf26ae445c93e9658a9670df4a594faf8aca3ebaa53cbd5294d3fee5ea8ffaa43f2f5490f5377a6ee447294ad377177d4dd69ba911caab34dd45df54079612501aa87cb092a1d559eab38ade9e13559c570510faace443a897d12f15bd4d5e8978ae09d5f44bc8875431a8623aba754d4311d51405ea188adc9d4b3a9480b4e8b9d4a3a2a74dce9b202d37de6fb8e22aaa7554c4434e179c2e2232862c22d218946be2c691ae9dcf3b9c4474d099a124d5ab35d66b111d46ae8d5888ca0d30fac8344dbb9b76223a80ac4a720294e5e9cb8f089d2b3a54aac4f499e922232b12c2112c494f1e9e3888ca7df4fbc4464d899b124a52adad5b511194006800888ea5234a4444352cf90824b3ab26d64d111d3a6674c888c9f8b3f144475485859a5212a43c793290d4fb69f68886ab331b34acc52799b1e49e2694cf811a52223c74d888d142e3804aba8a189a534bc44468a891a522a64ab386090c22219c7c0888f271a440c6868ae115a22b6caff8e83226e352c7008f7b2cc62c1c5788ae90426497c722941921e20bcc76685292ba6222aaefd36b20f934a67c08f9f111d4bc644692f11a522e747c0888f07d22a24753912f2bbe4024a7e8a171d364e346868ae12a7a34a45ce8f81111e4bc444695df09424024a7e812d07d2491c10983692b8218bcb329193232e0bcca63888aaa7b2214574927d02e645647418a99220654f45788ad115b5394e97d9476a9fb04b41f4821306d23804a7e88850b0e57043179665232e) (ReplayFast.packedGroup 6 0x3af4b1580792c4636dc2b085590ad23a3c8a1935b0cca42b29bfd08d21e24dfcb1594eb2bf9482e4408793236e482c8788faea417220444492190ac215a4a6484392bb134e6a47888b286a2212a75c86110c61dfc2509266a15b394478f4e138216384c8565615ac563bcaa1acdc10aca188c446812507063d9487894bd111e1dfc25093850ac215642b48f2d286a3a3ca08917b10c621840b9900922b23664b0a5391a97a3e7c447548f91123ab64468d79273216447a1888f04ea09cc1798ead237135e644681251af246e29b3c591111d38665748e18a7f70bcc9a453cf90ce0fb430c56159f2e48c2b13d627111937066e08887111a04941c1888f0b2240046a99614a33f221c1c18213282d431e863919ea97b1644432960a9c7f17e471f5029a9be40a46ba4dc19f3e221a9d0d3a11c49537ea938da6a18f17c486351b584420f9c8da4e1b9c36537a7b1c881207e3d8c7104e919d22579c6e052b98d524ae2941c2211f513b16763864d27c136cea968ffa9b531dfc250888b1b52196442286cb26a63b6499e8db323d550d63bf84a10c464334a1a86151d8a4f047d18303060a38ac22e9283297950d630a943521993b1625190090c29369e5748af11b4e501a86dc2bf04225782a53d5ef294d3ed660982a5182943ee7f28ae9110a2b44aab90fb1f6a548a854cba521513866a938e18a38f549cac0511185424a5aa8dd33d1db1589e1c194169feb2e6c5d88ad117da548ca03965b28563d349108ba5294e2ee47fa9627289a54b4a8d9656a0734c6c73250a9a52a42a28eec78523b9369e5689522ac4f2fb4b135007911a0bfc8035217911a0bcc90b4da99b52369c8ee54d7807e0104a6b51659116221c0f891652071367627e9672a88b36a4a224db3a1e237bab24cd8f1b26365cb24534ba0122c4aaabca191d362b4456d8af11106220487d959b2126552a840c17321013fa6a868fe92aad58ceb1988869faf3f5c22f87130e054a16367882ca9772bfc2d28882aa270bcc17f95131115572e13782bf2b95539e1f394e6a7734ee47ad85012975529e9e89251294d38665789220a2931b2c7ab560983e208f2990d0f121a5344e257913a9feb2e6c7fa9503294e589a685c88d1a1e342c09491aa9af30bcc6a94ee39dc6223aab8c2b318494326a50952721923ed698d92969fd33e8c8a682ab0ec53ea6446838324e93c2e446822125b155665d29558a3bb188c8ee4ee7a70a3b9a8bdce2325f6199c8bd4da591161e8c85f4eb9974e3fd28a3d14d057e1da283cd079110d4ea64408793095e18bc9d453b79d52548c98d952ea77b4ef48158886aa87550c90f54a595123a92a50ca99294142a6a53954397622ee2970c88105c24af26ffc88706c237fc970914d2a8540e67109039215154ce44383612a655126443825d28914046443925d202154ce443825d03da4042931c77f24c55916176837d042659126b5d1a1283543265449016a197432c2af90c8a1db1504876550783da541a9bcc42d26f135b66b68d6a9d4b3a94a9994a5276e37e2910cad111065024a87902915d2548a91ec85907a21fa2950c4a1281537761e583cf24b9452e3d0914b111d404e4408a1724ca3faa7c0d20d2a65353e9718d4f255d3b9e027856aa49b1e84447924d1a42220c7738f810f46404c3d292c91bb936fe8c6909a9f03221c441924d21e2404c773888508f645f444687dd0fb21e943d1862d1bb646349648587274604b4b1c8def0caa3f826eec88508f6463431195da9dcf493480987a121e2223c1e8888d1a424f4c4438225043e4f247738ddd21ae1b944448fbd28fe1c3c980524d911a49347c090131e021e8444787a50f460fa44338dbf22fa4a8491e92210b9617248a3522190ce22341f493c1110e38a496483e307b6488444693c1110e084c1e8837d0fba1f5487886cb1d7249549308da51b463c2c2b58fa90c6a0c9c7f452219112488471091671f6a18d4ab88882a47b1e849508dbf22fa1e8c3d28f81249a404c447817707a2223496483e310ce0f6c1be8f010fba1f5487893c1110e084c91e888d111e219c1f493c1110e084c0bb92c907c60f6c1be8f0104ea220c70895710c6a18b476a83270a8635e291ec8890d963ae492a92611b4a368c2b586350b963b541938fa8aae34634b1853c19f0a4332950c8851b7e45f43d0888f111a0fa443392a10b0e220aa43d089244246226dfc7a1111e223480983e910ce1e8c3d292c91b7e521a6bccd792781530639695d12981521ea068882a49b1f6c3ec8881249a521c8be524d91024934ab887a30f4a48f2abcc5432af148f691e88671a52220aab8c88d11020df4878957124ea084c44387a51f0243c43d090130f4648f46899320aae31e947c08881111a0df43d1923d20261e8487895711a22582444393219c52360c447847d25ee221444491671bb95826446821324e955c6446837d1c5243c4710888d043e49d2926c7a30f4a3e0491e90130f4243c492687db0fb2521a926c88d06fa223c1f4847d110a493444492f71be2221a7c0c7a1111e22341f3943aa027404c7c0957111053e06809862d1109404e809862d20263e042c388829f031e844478f8110ce22341f487a30f4a4b2480986130c324634b0488829f03404c44185870f461e9496487a1111e0f447c0888d0faa43c493a943b1a42)) (q (ReplayFast.packedGroup 6 0x35b2798d20b1e6158f6a5e888f05fe0e0cac481252c7a3db46de93c91c25457e90588892c56457cb188d8329c158c67ca8f2d25924b3c8c68e231f0a58c49d1933f0c5215442b286330abe159c3b8917f23361a9c34d86a32182226c70d883d1dba47ac71f8e26a88b22142c39444a58f34a4729554faa9e4b1a8afc38322be41049fb54db8b0e18b442b852929b6410c97c847b2c0d5586ab092551f2a3cb480395510f263f0c23c8f3f1c455586aa892552b123e5479692c9297a223cab0939f06060c147d696151c564bdc4445551a4aa56247ca8f2d259252f44478881273e013cab08303060a3eb4b0a92db1c562224aa886cb21d637eaab0c38310ce5624a5e888f024a36f47c581751c25562692a8f951e5a4b24a5e888f024a22146ed957521fa55cc2c3862d10ae22048c68e2308ea3f9c9d18e2722e2562432a866529ba58c430e88670b6616bc6f793c7275d482e1f4920aab134e7c1f495892ac2087c8d650ab9d6e497403890aa9b7b223409293c7070649549be962b1b7a2222a9ac7752a69401e432888f10ce47229f7c7931ccd495644392551f3e221a92ac88f0b22354c92a558987d25622733c881095e399a8dad1b50442223c3d093ef0b2220d44339062a0af49544438363024a0e0c8dc8f8d10ce4332934c77924d14ee6a2b84fb277139962158e64aaaf467caab4eada45e48c2720c35f078a0b4c72053dda21e445c5689566a39f473c9ee52cf90c24b3aaf2c3672bc934b644588870cb22114a1b8f6723d634b26d4d093233e552a68ecd1d27a152fea5f8eb6a33f28bc2818a2ca30359b44454e658a0648c268ecd75285549e657f927915f9347e68f8d1d1cc939266c68d8f2779345e6ca8d972779345668a8d171cc958be44787a12c5d3d9e7b294371ece43c479351ad911a05ec8d64d2fa33234bc72452cf8efa4b3aa3dc46f08b641328ead347197a4752b13c88d0426589ab36c887007e0b3c0f8966d11c651eaa21c2ff1d2536f60928659108a37bc8f581250eea19643658e931b7a37bca2151c1a11a384c9be50cb910a161c23a85e1219554d636595349bbf211432c8ddf0eea1b2c8e091cb230135c611095f4ab4356846b855858d9656128e4d1c9111a467c4468125111a3bd46d451c9ac8e15948e484a11112591c2b286231d5a222ca5e888d05fe415c9c393990ab218728e4c8850b0e215c98591992392401c443888d06fe0bfc0928f65211a3e8c7c7836329fd401eb23888d024a401a756cead1111591e25096469b83223c42793f2ac8f591c6e085650c464cec433888d279e368483583e92769368643386231d4218646d0858d0b1e3e1497353cf87ce4d9c9e7533ba676223277ad3c7237243c477a533bac8e04946e08da927de4f1c99d888ea2ef22142c385e122ee59cab23d647111e16446d1937f0aca188c44683ed1e81591e6d1937f07ce22329f8d56f17e93e065508f809b47368c9f8964726fe22246d1858f23f24dac4405647911e20d442786e90f423d3a8fcc49908ba38ac6e08623111a3c2c092939523f2591c3bf8d5d098e4de48a853f1a6fe222c9f8888ca333221442b9198a88b4794ac350978786425a9f8c12527e1368e6e08da30b1a3e14a22888d2ada508c714937f0b22223c2c388851b823c2c941830327ca3d8aa22d37f1112368c2c8888f0b0e221444594e71119368e2b286231b82368c446812520021dfc250937f11120e0c11093f1286e3d948788f27288a368c446812507064dfc1108f6521e240042508dc10aca188c2ac95fd1d1e187c8b994eaa88b221442b91c92332389ca2292b32751368e445937f111a04949f8537f9b821594311938509421dfc446937f10ce43346d186812846186480483e9111e36ec97a86e12a523cac78091e6a6ff3704446877f0942188c9bf8e2b0b1e4c2c9b586e3024a221444094b71af2222c800948f21e20c0c1828ef3288a45c4afe548f911a0e0c7c58f6526fa4f24709537f8aca3704446937f0b0e049442b948f11161dfc9c88d391b822234a47888b0aca188c9bf858710ae52f4447877f0942154ca1a8fa327924cfc2b085590ad23a3c8a1900922b21994a2290a30a2e58e2a1ac88b0b0e50d269cd1c9233234e47d194ff125a37bc8788dad22e257f26d6cdad26a153fe445877f29fe389c32a96531e4d53fe6d694fe9a73215c2c38565233247246e0888d111604949c883830efe3ea4a1b90f11e4e389c6d6842b205a3cb47c250a390ae161c3bf84a10c465114a759639239e428a9bfd37f1b822234a47888b1a7216349e09427110a52f44478c6309423094444856515124b6411285690ac248348788fad26b65042906c561111a3a9c1c18125241a4e645748885197a223c7c98c93111231d47c592191e8e0d741b39143079e0f2c3328667284610e44408a191c26557474d9041214e5964b158ad114062b6ca188e9d1fe94b666e0948f111634e42c693c1110a52f4447888d094222242b292d91f5243c4181917b1c5238842b085692bfa4d6eae9962b29d54dfea47888b297a3e7c447520b82e640248ac4d398aca2234442948f111652f444784a1272234e49e4920b094237043bf8fa3267e222ca5e888f111a221411283830aca188c092888926fe221444594bd111e22349e482251f460e0c09288891f1e0cf490c8e132c8e) (ReplayFast.packedGroup 6 0x4f9e44688891106188c25093e7110652f476b88811cca2234110888904de0f9caa08e97206e4024834812d1ba60b048d74e9791122234732888711060f9c1378ee91e5a1284311877f281a163c7c28f9520fa463421493b3274652e430b8e970aba45c42d385630a9e504489090f11c4e435433293e2a7cf222ca2f941d281546be7a494389daf220c76b8623094218c48d7859128164f9c2a1941d111620d478d4fab87ce22647d593fe9daf222444688871106517c44584a1235e3cfc958cf9525f641f4a1192b0aa830edc1e58fc4a87350e4aa08898a7ff0b040db93fe9ccb220c73288850b1643bca0e8ed69b6f10ac6db91a921614e2e316938a9ccb2234444945f1116220c4438d9d910a188c2508f2d21fa568c2a1907c9e3b117478e4d2fa6f248c2737c881110a161c7378d2f1b3a39947134d8b9b161b5498c5289a27e4a22a65d4cb20c552ce60091269ccf44f48ab51179736221c854911723a93cde7ca90fd231a22142948857025a12843bf86010c1a3cdc73391711c4e52cc32a8df31d6257748be4e6788564ccc26451b791021e4c8db51b59d9a525a89ed13d2bd9392e1f382f32935374e16d8dd2a42b2ee463a8bb118ca222c8ea921519063214a9683391c95589e6e18eeea71f2234b0693c6a74b223c4338c65111a324c1f393a5184a4e3a9fcd3f91119366e8978eaea047221c1b0821303da097483d4d83a70a15d29fcc37d27f1392e3ff8e4aa0732e6c5d28bb9207136166c28d83093e408ab20c49f2c81374e15d82b89ceb4d8c73a8e249e6b11cc79a5281844209e413b9280a6bf46247345039ab8a54b481c90f8a6c722040729362ac83126c77555178b06545aae5c0a12b9545a650191689abf2a645018a891bf24eda809ca0320254856632888b11122faca538bf5224e301c9279063268e4854a2a8f4b226a304c60a931d22961d046af8eaaa2af31d48ab53b795124eda8b4c881142e4994a6851c9a12643e29dbca032a4647d475493b71b2a3f8aa3acfab28ea42326efd093233e58ea8f4cf9325a54c0e447885326054fce447885327e54c96443803f264935c6784927ca6071b3c82c5285906e162c4289284a8cb441ca9856579826305498e82a10e724a5cb2b9464a5af1e4c36592d69ec353c489f4ff98d964f82b09c6df2c25445e609931d222d4d9e12f82cb047940ce365889b200621346f25157a8aa3e4c8ab50ab911207c416790aaa2af44c48ab521598ca48529d2cc65274a222a9b0c88f10ca4d82970c88101164b8292ad255111640cc446932105e64d9a819d255111622340928363070640cc82b4e6990ce46e296acc2525a94e969d28e691ff238747b08f249abf38746af9302a1433874792565f9c3a3aaa88bd0a9174a449c5dc924f2262452c7558e1d1ff2322ca2a934723c6445c60a8c070e7e597a90acc692429475689191e3249e47528abd14b1916455c75551a3a34642828abcff91c394856632888b274a39a47fc8e1d1d563d867b08f29a26a4b4c7948c74a26731a49d251f1a3e244ca969d2d322654e969698c7ca0c7303460f51279816449a88bcc0b183d3abe7579116a21f443c88b4fef99763fba884ccbb2211441e65d9106a29732f47f74fa7997a442270eccbd220d43ee50c90faaa2743c4a8950c3a186388aa60c729298142068408884a6430bcc9905529893654a270fce1f1c3a1afc2f48f7f1f4d46be31891ae9a13026468450f5a02e43d2720c3e11c8157961ed95e4a9cf539c4475645ac8a22328cbc545232d405e7529016a5074a5c70c4d2f910a215c6975255a4aa2232892cf4d224958261b79608a4ab495494183ef07ce223c2c888352296418a941d283274a485487892551b8a21141108383024a455ca1b8f990a2a35c4440936d23d23e146ef5157a3d2221a90ac2f3111e164490a53a5a74a495444492831ae222048ab91c906060c148d1879322d23eb48b38e471e023f0a9d2d4bd111d4a0e94192549ae335c49d296409c7338e47d553a5a4aa4e948ab81cf01164d7c18183051ba63eb403c95e904420b840278d9b2bc14d7e7d4822124a940d60589034ac83223c3678591108a2194b204d71a4aa22246b894bd111d35c61378d70a2af4954442915707ce4d7a8abd157110a161c92a962726c208841c18125236a399c440936d2886221c8bc95b31f0a221c3ba8d2ca8872204a21964727dd399eb1392551b8a46d40928383044222148ab9361108a0b84733885721963a4c44387751a5a4b04a1b93af23d614547d3957720de109c76391b308c23e12749d1691d26494e1828d76a6c3223c4299360ac4f221492a88891cce2204b13888524aa4d7c0929252ac4f591c9f74e6784424acc9af5157a4aa0fbc442875526be1d2c3ae875f22ae4724733822107064acc4448daf024a589c77a8d2ca2af4954442935f0eaa0fbc44391571e1635dc8e48e66a4ab223492a94bd1e5a3e5444792c92b12482cab092c724aa5584ac48f951e5a4b2444081cf009e457c365877524b23aecaa78e22a2bf49547968f95297a223c96495892ac222048af939f06060c147d696151c56222471186cb24b1457e8af92552ac222040279589039e3e5479692c9297a223c90594db0706049417f810f07a258f485983e307b6056c79893990b1e56847c281ff267e4fd48a6902f05ba))) (q (q (ReplayFast.packedGroup 6 0x494b23804f0ab615549ca919b281e4484a1b91b125f616dc83994131f21369e54c90f51aea4dd46d3822105c23efc1278e2b1a821504ad54d41a70a35026d3cc252a862b4474a4fc7a57e216442b8fc715d2369c13782750dca3af45789375184a4104714804b2a86578ca048f1d16264d2c9115239910e220c8348915111a48e48de886710ca3d0c139827505e64d7e9af888ca37b0bcc3bf8623111211a4ae6903d0d9653648de8ec527c20d8c6e691a127ad3c7eaed8884a0ab2234179886510ce3f3c7a190551cd148e683489151106221c4458f2d1b6e221c44192391116188c83489151e3e3cb488b958517da41145018e8b15123a949ab8eaf256228644338c251e163e4c63a8c63192621945cd93bd1c4e38dc864888b122a4ac44408f2d111a219c09296471ece466c68783052381432654c8df9219251cc88d93e30cca221c445865511061dfc834891510c62184933888d0c4643c4a6e8f27283e11743718f1d209a1a7438990bca83f221c445888321e23c9c40086650efe41a448a886310c2499c44694dd1096216418183050caa4ac44408f2d1f2a3f3c311907d231a38a4a5c941f1d7a388472886b71f8e342444d90bf0c5216ac74753e398024f8c7c28bb12616447c5748f4d15e247549e8942b1aea598c81453e3910e220c7e7906910ce21947a38c011736280c745891515123a949ab8eaf28e6446c6fc86650c461dfc431886124ce3e4c63a8c93184a4f8c5cd8a031d163cb45448ea526ae3abca39911b110e195471b8623222e4ac47c98c93111a1dfc612821f2bba38ac98586e323122ba47c88def17622bc4833911f0d723d347e58d1d23a957764468b9b14063a2c75293571d5e446c79688871f2a3e4c649907d231a57745d88f8b223e04b47a68b1321364754a9b90fb21514f8eb3393e30a522ba4578902d08ba1b8ca36904d1f222ec4701870f223e39cc7a686b923aa538c68e502d910e19547968f951926223483e918d283e57749d98bb10d721adc7c5854d223e538c0968aad1aea2c4c91095429b6f3e543bf862308c652e4a1192fb296e41f288bc8870efe10ac88b8db6a3373e547d190411c5641f4214919a9e17222c4318861110e1dfc442858710ae4c2c7968fe71e163e1483e944f125a10a48164f1f9106221c4458fcf20d2219c432888d05fe3d1c42c9387110a161c989886310c224543bf862327a63e8c6db8e270caa3c2e442930b0b0e221c796907d1fce513ca0f5239a0d2219491c888711063c2c446945f111257343c2846920d20bcc3118867094253647628f1f06c63cdc6988f8a9e6f3a24a384db59b6a3b4291cc8850c5a220c834888d1e16161c179862310ce4a2c250941d0c39576ea0e928b2bb551c66c68d9528e13c2e83488651e1622348348867110e222c4418fcf04de3ba431184a10efe48e444588831e1622348348867110e3f3c1378ee91e5a088479b877f0942188c87883050606578481f875f0eaa1d747ca8db72ce6389c6f988591f8a0a346bd8fad231238a4025909d2c4e388a91cd49b24321d7c3aa875d1f2a36dcb398e270caa37cc91c9067283e1ed4b27917cac4f4de478e5673ace6373cb1352b19e5a4ac279bc8871116220c25088811e5a4ac679f92b09ecf04941c18f669e17220c442888b111a41a4433888728763c2c87e862d1f2a3cdc6df4f0b8442219c44384a12aea2204170877f0c4604941c18f0b009e3d947b38303207e39bc3af86351b6e45dc71350039112400ca7c4f1f91123b643c28469237a389c78f927aa22f3c747c251c187064702703d45f06c60bcc90b908d0562381c7cd55439f2631d45cd8ba5252a550c5d89116aa37222c422888b0d961964a8d93529ccb52cc732522da89a598cabd521597d62ec45cd8887174a42a490a546f9c924112797c5910c461254797946ea627221423a85e1262536767de95e6a69b215c294862d2c71519e4448ed90f0a11a48de8e2704f63a24a334ec59112163476294229e3f3ef4a335069910641a42c886231e3e1284a0e938f0a8a185278fd069110652f44455069910e41a444195cd1e3e362c9a68f1f110e41a444195cd1b3a1e1444683e706c60bcc110945f237241d46988e89094248b436694e0a69b3c7c4439069110657346c5888720d2222c32c8883108a3c7cae686231b3a1e14234888d07ce3f3c13784a129b24d344419069110e1284ae686cd29c14d369a68ff71db2145c99e8da521e258fa6c5c4a1281a53842c78d8aa16b0f9ca1d4f1fa83a221c834888b11062114ae686230f0a11a425094d90d963e549a694230e563c7a6cec88511063674445941d271553e6a7c90b49b3b221c6ce8882a0d3220c83493bf20d2221c9f3888309423e0a9dfc88b283a43ba8e7c5290c6e473a7c1c77f1f0620d43708d85277e581280ac5910c461dfc7c1901528dd41a69f3888d1106221c834903711160bcc250877f267e1a0c34091bb29c14dce578904ea06f2224446903720d2221c9f388831e5a1284311877f219a4f047ca8fa30d06163c22e86e31e3a4134a5b94e129b2504c81d868b0e321c5c3879171025a42f4a6e8e271e8e4dcc28f93e2a0d3221c9f3888d11060fa4250940d0b1a163c9e04db79b6e221a81bc88511064f9c2508623110e568c2a08e97a6164f02732d24f17ea455c76bd4cb268d) (ReplayFast.packedGroup 6 0x43bc446932123753c1e7b9888f1106221cae690692732222c4328f069ee722344418f730c464004444906927321284877904310ce58740bb92b105e650a4139935ea5633dcc5898b9b14063a2c834900117da58745688d9b1d46128444186232732410c43393c927a644bc431886121de221c649888b18c63e549588f2d143236dc88b8a892b923a945d295ff2a6e4dd48548f4d26fa2ba473288831ee64004250862320d24e64821886717da58749e493d3110e222c7ca937d15d22c4c5cd8a031d162b446cd8ea3225e3cb45448ea52bfe54dc9ba8f4d1112572485494b3174a445c6db92b1143222043bf8c6302ee43bc649826f05c21d7c7368125025e151454c8d5f1f5a3a3c93a949b2c4618d41c08377076e0eecaae922d2b8a2fd4a65912d22ae52446c48f60a923220c5cd88871c4610a49d98bb124624e14a48955b29e2300489f913c9cdb221c8008f730942220c31190692c3a4f2444592b111023cb40ba81770efe39b41818fad207e38a4025909d2c4e41f2736d06920022fb47b9961d15a2220c25086232732410c43393c927a6221c4458f9526fa2ba479692b1143205dc0ba8db7222e39b444088670706013c7d481cf06063eb469f903f293a359c9d04e6d9abe2a647a4888904de2c4c5cd8a031d16366c751912f15123a94aff953726ea3d34ae490a929662e944408c6310c621848778c9324ea3e2ca4d962307020d9c1db955d245a57145fa94cb225a455c7b0927923ea145c7368fd9227e17d42f78bb1220a57b2732cc251cca540c68c81251116220c4438a0307063ea47b3908721e24b94713966f289a525c41e8ea9100e3e9268cca891432280c54c8d5f1a3243fa7b0cb9b277a41147438bb11ec14df684d930b2319587625088830c4641a49cc904310ce221c442909b261615142a18541231a4f1c97d8f852c3a222a7b9d001283a222c4419069200205cc0bd8885110e4c2c7b98fad1c523e547968e229ee7400483488d502e605e40bd90411116220c442930b110e1dfc0968889273237bc7b98fa926fa3b347ca88570a52450c9898669269e41a44418173110a222c4438f95261638a47968e22a69f3af49a791a11fc253ec71195d91082490c2158de320de18e431586bd1e75482644086310c1e4822800d0011116223c44190ef20d24e646a981a9237540068349399200139965f68e649e0f223c3c286cf10661964783905909323f5a82cc88f20b24182834c88d20d2223c44388650942220c31191c92cd6568c2a08e96acd72214443966b110641a444788650942472480a88810b2250340e4888b2ce2188c3bf92ef0dc243346a98f2b203a1e441b1812d237649fc0d08ecd109e3614b1b95291e3a52dc22e8831105e3c049bc868b0d2a51b47ac814926c646547c3901b218249648ba954ca3931284834888f10ca59ac4418591281a0fb44458d53237559ae8348883297a223a955d63b23c53dfe1be82ed24e9387e5e28bc7250e387c7bf92ab113536a65018ea515b62bc46ba94071b523aa27a7c88f109e1e8441986cf1e9d555e50c8ae9140637e45689523110a555c74a5059927e41626c2c88f1b0a59aa68cca19110234648e44d1fa7a242a468f8d172a22386292cc77f111e222423486d7106e49649369636a0cb223c36b883720ca4d94799543395d2280c7528a172866405c9b95239a02e2bc2776c88f106a3bb2b0ccf4b2c324a228e7cd950b16473a834cb9b110e280c745888320d2219c31192391b1e4d5c3bf8865122a223464982f328be309460091f51bb6415c82a941d1a164f1caed8a99294a2c4c0978d712cb254dcac7937511122fac7a684692b9a1b2cafd9027151237e470c921507a2435cab196751e31517e44682f310ca1dfc433875d28be222423495cd1c0e34c48288d9d2cea558a6cecd9d20a1484e2c385df0a42484a9abd23924f2220c83488671736221c5018e8b1116318c28b8fcf10ca24544468c9323ea376c54493871d4a4d5c3f992b11d5e220450c951b1e8e0f3c1e58c012c8e09bc13a8273184a46246f78f8b23820d741b38a992aba405c87a94731aea446c9ba954315a23a52aa1d54317da211482e5647910648e46ed888711163f3c834886710ca546c7a38c0107960f3c48a888d270e4ac450c8a031d16188c5448ea526ae3abc5d88f950fe647d4649877f0a2e318c93c8e3517364144b1183bb27362b446c495ff15b646348be911b2b9a10a4a078bed24624e14b238a991bf256046ba9375284e2e6c5018e8b1d4a4d5c75795ff22362b6c6fc95811aea4dd47a68a191102324c446822105c249d41bb955d2a163a547a890a926964024a59903921362fd457494cb180e44e48968e66a84f3094aa194092b36509c6af922515d1546e4438883111641a448a888d10ca219c7e792391bb64e1c9588a191102280c745862315123a949ab8eaf1e5a1fcc8fa8c9310c621843bf851718c649e46c78b9b21e20c14a4b939b2a36201c41e8bed1f4a300474e901728e6446c7e38b9b14063a2c91c88871116220c5448ea526ae3abc8348915111a21944338fcf1bb64e1c9588a1921e2525c403886310c2145c3f9939b107a3e9480b9473223630046c7951b17da46d4181830511023cb48fa8c9318c649e43348da70cd2222c8da85170fe64e6ca4b92b11102147c796877f0c46)) (q (ReplayFast.packedGroup 6 0x467c9018eb317da3dcc8158b9d14063a2c568912f294a57fc7978a1915323faca6f8bb128564f446cd911b26ea2ba444695b507d2223c1f8888307da59343d0888b2c8a31d46328c251512357c907921f2a3a3b5c92794cb2a024d1ca358fef2a0a3c1a8c3d18705924bf2797c88d2b6a0fa444783f1110659343d78f2ea82f2234ada83e9111e0fc4441964d0f5e3cbc44055b5ab6a220c4478f3310ca593276bd21f249e547476b91089bff3dcc44682131c66118c75b8dfeab6b507444695b507063dcc1099416ab6b56d483590f1111a0bfc445852911064c2c7b9821310ae4ce47b98f69292e1f7c3168fdb269956d6442888d20d60bfc63a830521e2222c7c98c632502220c7b995b5236a45a43119493297a3cb47d68ebd1c56344472895cb110a45a4446906b060a4a047b994931d7a3eb46888e5102e60c0c9958fb100f2220c096862304263d24ada83811afa1284a4283691c6241943bf914d2522389484083cb1bba50e4b19907b05ba454c144850324e5572e82295cb0efe52e483e55cb9ee64a04ae58c25110a2b445748a03294a4734745912f2bfe22348158eb317da366c4418b9d2cc2446caa58d7526ea3004add953123c64f445d8942aa2d32b445748a031ee652948e68e8b225e57fc4428173111a04b41098f492b6a0e046be906b21e2222c8da8ecd09420bfc63a8f9318c64a046cd8883110245a43c994071e6a446473e8881094218c4a644e7da08a45c471386651cfa537491e885510963b0c4468f732b6a0e04109812d1e920afc1378e99266a0ae41db82d91f553b0e6128ec30efe3c9c354880110063ab2761ceb317da4a04441888d173a59849ba954b2b3642a489295311802478a835d3c51ee53ace441888d1d660fa41f8906b27693ace4418eb31d853fde3288ff69d8722347b9812d04263b0a759c88d025a22347598f7304264fea759c88d025a3acc44682131ee53ace4468f7306d2220c44588450d961de42349249210e422c76694e521e2525c8d08eb30c463b6425094d8a0cb128431194d8a7f722349fd8f72a5034a044418889111e213c2c890649d87223c4468f731d8616446e0546585e64d22940c88d07d2220c44484691ee604b43bc86cb2b6a4f1c44588451f353a5644092651406285c74a951d1762483a774c3e905fe3ba41be92809a5f44b4884d45525a64422aa4c4971ee622341099549230e552cb19914d1a5d4426893910928c94d6631193589fdf551c89a8fef1e4a441c89390cf22c6481a831cc0720c64d1c7278f4b23e2551c8504d81a3c6597a697c4ed1a5d35f66be8d811afe4024a1c4d5f95d22b4450c8d5f140652948e68a891532220cacd96632aad597e92793472cbd458e7c98c64a21f3bec8874f099e12443a77dd4a51e113e067c08f08acbf5154969965ea443471c91054d184ca55daa39d1e32996409ca394e438f22390a889c5f522255666acc94f6a5134a247a596572a7d564e444872b2b2540665688d9aa14f280c74594a5214e54dcb2c937715123ad2a87ca03294a2ba444291cd2812543ca1e901929a13b6e4448845292e3b6a998d3311df63af48b14eb59532280c6fc94a51c3247d454c8a031bf25294574904f1c323ad491c51119e9a56ec8548c13182a4c748888e189e6b22042758f34a7e33ae49f8514191123b6c76c9140a30f461caa4950729a53b2e5d8920e9ea721147a98eca9ff7515489a914b1e4a387489387f5190942868938fa72141597e8938fa72cbd387e9a38e1f1d5551ce5f6951caa634d1c72791312296387ca98521f9802487ab08cd371f6a58ec13196109c3f51548938e1ca4131844904510d9d2a43e45d3910c9a2f392468b8e1ea39f36348e752d79b22365c96b4f81a94235247c050cf991a433a884cc8b22113e9e6458fa6a24f322c8675295974e4a528a5cc9322953fbe6498feeabab5754893521fa43e449a7a6cf4d224d448eaea9122a02f405ca395527aa4e51caab7d56f1ff554b6a968bf69b0718d40a98d82a8eb51d4446534d8b0e4d3273ace75110149be9379388a5034a044465023a0464b7a924c3e92491484e42b92129eff3dfc4464e4b9c96223a8dac37d2369572e1f595caaa53165ca944d119a2234226c5c29329c94006446888b269204bcac75089a3124222955d2ab268d3c1ea9f9288a59722243bc86cb0942536496555cda70652a2834c86707d24e2a924c2ff249152d644488450daa52d275aceb5203140169c0918920093f3632894e0a5733dcc3c292b8a9d32aac55694e91f99512e24f944aa17304f49a4562d911e162cb165303911e20dc2c59302a7134e2485c52498426492268cca191abe2a645448a031a32467c9164f7391063dcc44390692b9a3c1c80088d510ce22341f38d8aa0033c1c4438f731106573431184690f0a41a49cc9001111a50749e3836305e604bca3888852792459c83a903d1e0e41a44469001278e04bc441941d28e222148b382f3110e3dccae6862308d21e149cc8d3109423a24a6c95e720be3a441de8fb2a07b362c25086cb207a536478c94e51ab25802a38c5452135579e4418469110e1e1431194d920d24e6417d82771d12579ca389466a003221c7b988832b9a188c234878520d24e6444584a129b23a464228e909e0f220c834888f1e0e06a48774f07911e220c83493991e0e) (ReplayFast.packedGroup 6 0x150c78292a711164e3c985966ca50b2224a4f928521e23912804d313111a084c804925f0b22219492a88851da620dc36b949f247612840b981b5007e0da4096941d1be238047228f691e664fa40d8888b11024b3495a863529ca3f046a79271234237f485f87d32af2545c8b88e3326d2119c6998e23059e45348104ed3a4be3b4c4449313111a084c804925f0b2221941b08e412c164c8493f8381036a04b475b4ed3a97a222a9f4d25f26264fa4769543da87a51ac95694d29d6f00fc167888b1d6e582468d8071215603b405e4eb7911607c4b048eb701f6053c0b08d55212e49727c4c38106ee3e2478753cb86c2084c0f393cb0486402a9e5d3cb03ce42da92fc88f111a497c7319313042642e4796924902e638049e2d009111a0fa416781b5007e4f146f88d3b007e1e4c1098e2925d24e141238fc3237658ca69dcfad00de34ec72351bb88f241f2924d57524bd42e685c9574a4bf4c4c92f888f249222328ffd24d23fd497e440888f111a380492f50b9911a223c44582f32171497e989888d111e0fa492a888521fa161c6ec888f283a222a731c88f262622341f48e630426497a731c88f2626398c7668df09cc749544468e63111e38044408631095e4c4c1b4803f025a06d40a38dfd111246ec422930321e20bcc7648df10d961e4ca67949729ca46849d790bf24521cbca0a8e77241238543b35303911a0fa49e24dab8a5236aa8ddc88f283a222a731ce63111937d62d9926e9cc7398c989888f07d222142c3888924aa4cbc9248dd9910a18b4294885704264f147b490f1228637646fa4e63911e222c17983e9278a4c4a69dcd3b0179408e8d09562a74f47d490193a6a293452444453bb955647d4901877908d205048a050b9911e0fa444590b920013c3e787943d28d64eec8114ff99ff222229f4cdfd27d14c4e44393131cc622248dd86d72606222c8c28659111a04b492b86831f0a3b8c8a7937b07d24b34b1a5257a4ae221c8dd93031116398c4449185262643b497984b52589495e4428e6323764c0c443888b111a461444486d72626495c86e84b5110238047715303911a46ec73188890dae221c98993032a4a220470093b4a607398c4449313110a507498151bb911a223c8dd88871cc622249898e012a4a22028ddc88723764c4ca2251bb911e0bcc1f491baa5eb22249019393107e3d5a731d3131736221c61292551532398c37092f5201216444408a1929423e04784965d109e52f4721888d21a651e4b1b888b18ca354c3d887af17da3ef4418882f1c824b2481d90eb0f1a2ec49c9812d23760d8c1f28f431ac647bc60095011e2631d45448fe52a4e446c56891c720524dd476b930b254a36145748f8d2a52548c1bb8f012b364c3407092fc9e87221487e8fe70c5a46342d9861eacbb398ca5e941d1115398e446888f1cc605cc989888707d259747a186e528ee3804440565d9cc6223c989888711163e5479692c91c022204a3b87930dc65972731c88f2626221ca22888d07d2398aa22c88510ae161c7f385291c8643f43168ddb11163e549678f2d231a3e1483e92c92b464cfc8e285b30b5e1dc49a694450caa20049d75239951248e2955cf2d20f94c4e432888d26264aac443888f1c02220430695dea5ef4db497b55df9e5a3cfcaef5313910a4aac989888926c2222444387750cb22114a1787290d96573c6ed947f1002200c442852910ae18b430690d110c64792731c88d05e646eaa3fc88711121964422947f283a14549d75313a6262194447531390ca376c446931305fe5794096888510ce221c9e98f8b044a087c1ae8e631e8e21641e683c910c21824306860f10c640249618f3d1102070c94794751c760b742948f74a627221429493132556221c48a86090c1a183c7968f9510ae43f471193392c723e148e25313a5564934431860f0c1a18244308915110a4aac44385290f4a215c87e9587262645f47c2944f238a389caeb86651ce6201c39994449eeb220472d94451e023dd47738e0b1b054b0e42c93d31f46221496185231fb936ae6d595d6a9db4beca3d907ca2931dd48a4547f910e22248c2947f0eea1964a7651098eea118438155cf908a1dd432c95cea4c7498ca5054f3a40653cca545657a68e478ca65965727e14aae432888f283a222a931d2631431345681395b8a1bb1b5c86e549f911e1b5ca4f530b911e1b849858d84ac5b223c429962c9daf2234a1594a7241e3d3476b924f1a2a39249559108ab6b22347b988832b6a0fa41f8888f2c9a43c43d0888b04260d8493f8383111a56d41f4888307e2593444796410f5e59142c5930b26b1591644695b507d2223c1f8888307da59343d0888b1ee6591463a8a031d162b4489794a52bfe3194b2086e1109e30947598bed1b36221457494171e5e2864940877f1b0a40ec3b1845d0b2e54a43c8870f17621a6426695f91512357c6008c15106236a4a5391e327724464b2d93472b7634ba940ca031d162b4489794a52bfe366c5ce911b15d24734442888d2b6a0fa444783f111060fb4b2687a111163dccb228c7521e25904109836124fe0ddc815928103e231943708c2507c20f947598bed1fd2461c6ba937529be58ec7ef8bb128564f44892924f22124d1c60091e2a9bf3dcc4419281111a56d41f4888f07e259343d0888b2c820d8437081f11fd2)))) (q (q (q (ReplayFast.packedGroup 6 0x3ca48a58eab1c3a449c8678c83240a481a9aac0b921b158961f396249b8f2234443902b2482434c9788b9d24aa2a6458982132cda00fc95196331116318c8d082930516097c7968f931826371c50b94a126aa223caf294592732161c2c795411f8a35c442c83d1079e54dc6008c7529d24dd45d8942b22462a247f28e19241e36cca39912d2262452cacc88672c023aac8788e1d25524b52accc8810f26434c257863111163cb442291a11a5256648be9345267a532476c54599b8e220486994592b8d4b5696a9126a8b3221c10992a3248259b41679459007e58cc6e39161110218c414996012342222c42290f1267a12bc79682650a86395cacc874723965324abb5161a1a62204257863111163cb442291a106d200fc694861922c246443128147295a37f471994cf0f2653dc73b8da4a6ab59b4a5e888a9b8f221c109803f2c66098412f924125460a54145829303ca0b3c869939f0c46371c447962b2bca459c9aa954107c64c9494790d9038a06eca5f4dc790ca4a82920d24111193b2e765965ea483221c109902b11120b3c5f690d325e22e7492a8a99162645bc4478a892cda00fc1b494592bca222cb198f9304be49044408a1729423f946e3886707c623dc1f38d13184a1514b078bb106fa447c63a96212732161caa08d7129d24c94a9b8e19037650ac854920f2526547490f91d31802418a6e3d0d324aa2a645449241142e3f947c094a11102221c10988892cda222c7968f93254646841678dc706d250f4631916f111e40ac5f692f1173a2c4c9e98c75244243c4b2b94ab0b0e163c5748d712a6e2ec49ba942b25523094b2f920f28122b448e654aba1a6221c44482cf042645bc44792411102495450b94a115323e045448fe524420c1487893d318ea18c401f96332cda222c7968f93254607946318dc706d240ac5f692f1173a2c4ca558c25272e150c8cb92fb292e2ec488f8e1ea72f434c92095c71101588686996211101597e9e8951d243e532cb2f52a9910212bc3af875d2552430c9cb84c124ed387e6008e1f1ae254dca15911127a2493c898914b1d5638748939455268e478ca39931d2506483a70fc85723f552ae1b4821321a63d5412290870c4615147475657a1a6221c44482cf042645bc44792411102495450b94a115323e045448fe524420c1401f963304be59b44458f932546079463195e528b20da48158bed25e22e745898d130a8a465c8438381048a3d545d88c25223e595c9cc85872a8235c4a5594e92a6e06ec70c9293295a42a490791d31c6644949278e1eacaf434cb108880a443223c443821327a631d486992550c62222401f963304be59b44458f932546079463195e520564bc45ce8b132cca599c7db949b24ea0edc1c0824515a23004a748f55176257fc9108c25223e54dcb2b8587242636aa920c8871112084c95181e5007e58cc86982cf22de223caf294592c564e7cb0a918922ce5504920886707c64c940e281bb295a4b4403b81911a8a4e2c7e4524183ca223c9cf91672a8258ac7d6918904c2097caf2803f042649049aa838129560a1c14890a0a97f221c1b48f9d297e41fab2bcbed21522ba44449111249e44c48a58eab1c3a449cb2b9454a2df2224443859110ca52f4370888b03e20d84990916f1a85387e4478bed21e20bfca4b8c75277a44c4a8e914b2996387a8e7cfad2b3d428686c81bb295947a6631888b29964d1c7fdcffb28aa320c8f490a0a4bf547c9f894f52a3947ee44084af23f540d6af480792069434e869925f111a08841f6809710ae473c71a85df036a04b42c38fe724264b848f788811c4a492c7009047203e223c0b891ab2c91473e86988570a52497c446822107da473c4478ef925662224365812d28765074700862d1116396c4228dc508ea3dc4446822124960fb492990de9ee3221c3ba8f710e22450c766943728fd3be68e7888f24be223411083ed24aa2204aba8ef91dd204b47a4941d111648fc95590d324be223492a8587025a18dc294822107da3da497195172bad473e92f888d0442434c1f6858b239e492c799962d283a342c9f98ebeac5b434c446812d24aa497c1f6862d1e661b842c585290442222cb16943b1c024acc77b958711124b346ec888ca59b221c96687751bde3c342da94cc9d7f3afc44451cfa4be22341f686e121a6215c92a85290442220431b91cf278a4a7c096941d1e663dbc82d860f2a294a7e44093c521a649548e786370dc2162c42b8529111620d43d0929f1eee389c21b84a10c1e4ccc8e153c5a1a6497c44683ed0dc208847bf888d07da222c926943b2c594d2644682192691434e92a888d21a62214700941d278a497c1f6812d04423d24445923f11024aae444936d111621144438f2d1f2a12bc36587752b9e4aac7c2918d1a5a471476694631ead48fe92f822102e606d41f68097025a06c40e581c104de48fca5e82d92a823eaa9e2d0d3283a222c796925f111a22140b981b507da04b4700888121be43c49e2888926da21146e292af1bfa3e64a4586a90d2e53bc9cb548b9112497ca4586cb0ef257ca9e2d41d11164f1444050d3a4be22341f6888f1e6616448695541aa82223aa32d465111951be8f1946f28e53afe75f95f4a4bf497c2c88865262622341099009250a2234989925f10ca40241b493e9025a214425086232b46) (ReplayFast.packedGroup 6 0x483a7e8d241111a22144408d7707b60f8c47b839b21b22224422888706d2084c7e894490dca434c92a8a1929422a645898a891fca49bc70c93832a2149be920888d110a22046bb83db07c623dc1cd90d91112409c5ce90d3110e4bc45899255143252846b8953726ea2fac60095bb11da3094815886717623f447c9884506d2084c1c6839d0dca00fc8f88c7506fa11a4250877924de57cc75d873127da4674a86936725324d5492d4fd1a482223444288811aee0f6c1f188f707364364476839d24aa2a6450c888b18c62a247f28f93111221145f58c25173a434c44392f11626495450c94a11ae254dc9ba92410dca2204815888d1802409cadd8bb1249e50ac9e891e3268e4b4c8a58eab1c3a449ca2a913318ea3d2c7e88c072a3a483c70c93832a2143669cf888706d200fc1098275059e09cc9518ebd2c664624140827d04be098486c947d1f3935de5ce90d3110e4bc4589925515322864a508d712a6e4dd49208881111a4e7c1b48213205634847db8c751aee3af4612888917d6300481395bb1e4a222c6329449263e493c5448fe51dda434c8774eed976250ac9e891e3268e51549028f291e96452c6038eab2a3a387490791271c32320c64287fd2a213c964468881273e490444382131f6e3af44449027173a434c9788b1324aa2864a508d712a6e4dd45f58c012b7635dc6128d2118ea2ba4442902b1f2652f47928c63263e3e245d891f128122b448e64f25a1a649544438881111a4e7c92082131f6e3af44448d2116262864a508d712a6e2e748158beb1802409c6bb8c2518ea3e4ca5e92f126ea56ec927913122963aac70e912728aa4d1c8f193d1176250aa8f8d0a9241e478ca8e9347180e47c291dd1e32475459613f8275050a09cc8b25005911a0a0c13a827320094d2644682f31a624d228f8cf4b23e1371e8968c071d0f44c47438dc6a2c7452c8b18f24a483490444285871dda4904b12957511013bb6a3c8eed230222227dbc88d060a3edab12d241110a14a4443888d04260da401f862d0b0e58948b78867122a42344439241110a45bc4338d21122a22341099625273e14a41b48f2d1e9e15142a193df2326465c8438fad24d638ac8d095bd21854236445908d05e6576c8b69198a2df434c920938b11095896869925524822224b36888b1f26221c44682132546079463182cf17da5894612939f20564bc45ce8a99162655d48b7957314323c047c095652a6e4dd4adc88671a4231d45d8942b2cbe483cae4939d239d56e68699241271622127a7d0d32482221431685870c463a3a6facc07268e4e928ccd1990d96561c76c85b11be9390e4318e42a11b222c44682f3110e434c44283610c5a161c0f8926b0c463a3c2a29069211947c6727954723e23d3a9dad24f24774d1c8988dc7a8aa3d3e8a58f24a953483cb2f5241a4822232792d1271c3a3aae75588671e49490692090d32952220494e888f1e9e219c1f3943e9e9f221c869924104261b2c7a794a911024a7444782f31b8e4c7c74494e523424bfaa54c8872482434ca54929d111e589491d8867287d48ee44390d3248252a494e888f1e9e0bcc10986cb1b8e4c7c74494e523424bfa94ed36d095e1b2c2c88865106e34a494e54a9951249043659027110e40ac6e38beb21a64bc45ce925515322c4c50c94a11fca52a4433923b276a5894612938b17622ba46b8911f2a6e50ac9e891252b72221c92086cb2952219c9da962509424c8c3bc846907b60f8c7a78dc7108a43947d092ff0e161c343e187bd257d56e6632924f15a24734827920f2a3a56e49a393a51802301a872c2f3273e221c01f836104260f441be90e52112459c03c808521ee0ed418893ed20224a3cad854a99e9e490436588870426371ca548f4f1a164e7c44383612482084c869859110ca20dc95084a1293e56349909371263e51948c9837707024f2c8c49191201e459c03c95e90c6a3d6490d80e101be02c49479327268152a644782f3263e3a24a7291a125fd3d3e920888b1e9e52a443383e72b2a49044458f4f29520f9c433943f17623004ace5595a87e2202aced24111163d3ca5488f7108a1b2c44382131b8e567498b95bf23424bfaaceca1909424904869888b1e9e52a41f38c2518c6409c6e38beb110e4bc4815911f2b76493c92a8a9915123f94a508867297a3e4c42286cb173a2c4cace8d712a6e50ac9e891e3268e4b4c8a58f251c3a449ca2a913318ea3d2c7e88c072a3a483caca8e18a95349046e394a92482434c4458f4f110e084c9e98c7515120da401f94bd1f2649544228c630d96409c8158dc717d64bc45ce8a99162658949cf8c2527020c0c7d691672bd247847288ad124de1cbca97945925ae559c75391832bfe54dc9e88bb128554b5e892924f2262452c7558e1d224e51549a38c0123c54e06443924111163d3c10988450d96371c93a938123424bfaa54c8870426222c4408bb121a62c4c92a8a99173a4bc48158f4f27a6285ca50945915123f947c08793095e31d4a5e8f9318c61b2c8138beb180255fca5495bb25ae43c418183052a6e360492a88810c62221c1b4803f1116211410982c51b8a3d5483b933d04ca0914abb9087086e15146da8e5c9b0350ac61293d11b0152a64438f4f04261b2c42292752702468497f52d7aa4e35c496b94a8a8b32ec488f5205a266)) (q (ReplayFast.packedGroup 6 0x3e4c7ca862321363a3c57493990b1e508c7a38f851e7e471421483cf1762286469a8d49294259646b895372cb637ec49b8ad1239a38f45f690052ad6535493a92111bdd38f68698b1324aa2864a508d712a6e56ec92791311c7937ee8698b1324aa2864a508d712a6e59b45748c251bf62fb4add924f15a244c48e68e3da2963aac70e912728aa4d1c8f18e3d294d34d669a90450bde147c3f9857722413ff60e88ffca21324dc32c88452211522669b94891a6938e669b8e391a6937ee3658dfaaad755aca7252e19b9659b486993cca7ab4f547d351899e5a41f29ead51f29e955be600956ea27f44fc896556faade222c1b182f327aa2224365966d0eea434c92a863114325284316863515322c4c8c4886710ca218473492e115123f948ef8e19155647d4901814129e6119c8a05189acda434c48f91892799477e612956f18ca4f54444902717d6434c58992550c5a18c450c94a11ae254dc6a496592cda596cadd924f1116342c1b182f30d961dd431a91df18ea0f447bf8e79279241040a08ecf08d20c8c4459091204642528efc889176230948138beb294e477c4448bb1184a1b2c8138beb0c6618a4a2a8f2922963aac70e9127219e320c64295a7240e1fecb018f4b2a423b84a0d8c070d2647ca73ccd0b06c60bcc73c83d11efe087c9e4904126024b6c8ed90d700f23b3c87593c3257a0ee47ac81091c4a438494752e190ce0bcc73c822105c2022c970955f1a6249d49e195c32c020ddc15e9035076a4c9c9af928f037656a483f8e249d0f497c6035189aade222c17993d5111218d473c891f0c6259b411083e705c2022c970955f1a6249d490b93c32b863a241bb82bd206a4624ad48e251c6a452474388890d961dd42c884a1109e20b49d1952b1dd53a1ea4d83b5264e4a3c0dd907f831e41fa896d12d1d0d55be9ea8fcf2cd953d66d994f52add4f569ea888b05e64e7cae788672475573e869966d123e372c9e6523b90ca563a9eacc0121a64f54433966d259e52f47c992551b963094b158b130c5a2a643188a19294235c4a9b8d492cb248ec5f690270d96573c5d8965b273e4e1c7d68c752b1e318c5448fe5200a2e6c89186330c5239249439521277a45c4b019112a24750ac891924f2262452c7558e1d224e51549a391e31b66483c70c91f52406561291dd0d327aa219c92a966d259e52f46e58c252c5618d473c8b130c5a18c450c94a11ae254dc6a4965915d218cc314939f2bca4e1c7d68c752b1e318c69a923b1c7a2b448e651139096444a802c86706d2084c80290751b1658027d3d1e3268e51548938e1d1d563e9c898924f243e4944aea4e3da1a62c4c92a8a99143252848278a891fc948eea5e8f9326ee56ec5d8924f294e48ea69ad66d1826305498e8d371f6a34d439a87390e7e1cf471e88070fda2004b218e27251e2264b1d8e352ba205940238039211d563e685958ea7ab434cb36891f1b964f32884ce710e1e442273cc3e3070239e2a43c37d0426521a8f9d1f32a39484610f9188a11f423c90890c0a79b43349e6868327a94e1e1be82ff270e4f2493a4d3187ce34c490b5135a26a458c7fd54c3910210dca6191c2acdb59b47e8888f0b2251e2b36c8892cda222c9208fd1111e1bacb174fd19fa2223483492f1111a0bcc8698fd12516426a978cfd1111a41a4631888b1802490437290d324aa3f443168587110e2234109902b25e22e745898d211f6e31d442b94bd1c863e4c5d8911f23f64e7c75e8edf11122fac612932f204e56ec927913122963aac70e912728aa4d1c8f193d1285654dc6938e852c26484c6f285dd201a46346d5872910c2201c8194d279112211492a8a89153228646938f811fca4e9ca9351fb90ae220490991fa9fa33f4492090792cda2224753886711da50fa753d24115123a9c8698fd120f259b444490270da62fac443888d06d2084c1798c01110a40ac9788b9d24aa2a649e39349263e30947c494e5253a48148d0966d11124904369884525fd48166328bb1223e56ec92792052776460a902cae921a62c4c6b8953728564f448f19347240a3d2c603951d241e502456891cca0f33f44920907910ce23b4a1f90d3110e4bc4815888d0426495483c88f706d2219c7e8924111da344cb07803f0dca1e4c2578eff229a2ec488f837d11163e4c63a909f1d9a2a246948c2507360f8c1ed839d180218c44428b9d15322c4c4448bed21b209f450b9621182652847f2858f2b7635c48be953723e2386455685472ba541e6631888b18023f44443888d06d200fc109902b2482434c9788b9d24aa2c4c6908fb718ea3e4c37294bd15123a9c83c957f204e21149518bb117d6447cadd95cd1ae254dca1593d123c644b4898914b1d5638748939455268e3094ab882c504f209dc76f921d20ee091c70b5079a4822a244438d211116434ca5e86e51f2631d444682131f6e318c01f888520564bc45ce925515322c4c4448bed04de09d416782731d7a309483c96152b3e385c8c48e59142e43c4a2c8bb11fca46d470f55cd953257348c152a385064a8a7e8cfd118ca221c4469241110a22046bb83db07c623dc1cd90d917d622244768c25073a2e7486992f11626495454c8a19294235c4a9b937515d240ac60090272b76493c5448fe52892413c56891cca893409c85491e3268e4e94603951d1762) (ReplayFast.packedGroup 6 0x51947c984970f26218443186311cee532431190131a4231d4a52836920563a2c58994b12b8e5964a9b943315d24ddca31906d20e2468428b89170b5652eca469045256e469456884f110962e749c990a91762443474a9101224a3004a37912ca0e349945018f731b163e7c54c8efb202e54dc44688672aea46e46318f931a4231d41b48213205641c4836883d0b5a16a48d08ad115fe523460093b709e248bc9169393100e4a54886949727a2487ca8e946f208a371a706ce0d217942be90790ae9e7f3cfc8c45277910218c493b8439245e383c768546394063dcc6c58f9f294a3a2c3118881092e52c4589965924ca285c54c8efb202e54dca1993772b8e163c5749575111a219c43291b918c6084ca328f930c6253248098d2118ea40ac878917d2cce3cfca318b9d208a3004568955922224edc916952ca3730bcc8dc54a997625564a54531b911a222c17988891ee6280c4408a192af628b498d90932a7203a40758e250e564c9c9a18e5ea3b33dcc6c5888d0426476463a8b9d1112409c5f593f11a2a44b46008c069f7336546c98fb91ae5508e3d187a522fa508c97d94b6a1b709bc86d50af984a597aa96cc01173a3ae46d99473225a301ca9f952ca8cb22347b9888b05e60d84a3281f1077a42bc6a390009b1756d4877888ea16b219c11090b50eba49d463a8d8b225a2fb47435255911a4954b1588852cda561c44582f3259e41a49454df5a3c637d2967d62b110a434c84d5587910a18b42c385292b0e177487e957310ae390c6ed92cf1e5a3e548c4944f1f0a463496491c5269a199473987090e1e47fcb2a8f5ea3ff47fc6d551859b663e9a9dad29527a23ae49f8921f29964ed2b15c88d2cda434cb158881095e46142c6858f1f0a4b1ca1693fd230a4b1c365966d0b1a58ac44084af0f264bdc9808d3124aa59b4b158881230a16442c6858f1f0a4b1c25792f727fa539c17986cb0f264c0494586311c9646fc8a49399284a59b486984af0b1a4bdc3c9928b1a261dd4717864d1de2558c7808e511a16468c9af5149a846471421c91492cce375a963d3fd05e6434c8c2858d0b2258ac44084af2cda2224a7391b910ce4b1a9fed62b110259b444591850b1a163c79f907ca30b434c92a962b2cda46149fe888121ce18c4257836305e61dd43c986cb26023bfc90b9275231646e48c88ecd29ca3a3ca61886110c646843108ff90a3e5302a16c86707ce34a4a1653fdacda222cb1595df11014616869962b110212bcb368889230a0bcc87394e72372219c69493fd1ca546e68dc812f2b1d439e17986312c1a4a2c873513fa99644fa8c2d66d2c562204aef888aac5759b4b1588890eea1b2c8c2888b05e60d8cab785411cd23e8c3408f852316583c9648e712b7e3bfc3878d6a9cd355bc2a2918511160bccb36928b1cd20f9c866556fa1a64954b36956f2c5646144458e4306c60bcc44486cb0eea4b8443388611a1656b47d186830d0258a4a118e8f29ca1884a6085251f0a38ac2308ef31f36356474455ada1a64954b36962b230a222c97088671a160bcc430891510ca2224ad68bb1184a390c1b18c650d96409c3ba8beb1626498c7c8953521d61e3450c92f51a9230049cf85872cb235c4a9b965b2b76493c234941b273e4e64b36962b11121dd4ad686cb1f2243aca9a918511164b844338d0b122a0f447bf8f53043e4bfc96d864d284651046cc93852b5e4772a0dcc752836434c5899255153235c4a9b8a19204e59b439793b92262452c7558e1d224e51549a391e3294e38645448fe4a837506c7bc91a12846503c214938523ba539407196291ea2021482053b99eb64ee421591dca73f434cab786231d1d530644486cb2cce49d42b994c129c94b86ad6966d21a64f3297ad1f525e956b6b36962b230a222c17988890d961dd41f382211b9649d474484691f3553068d094c1283536be8fa90f8a30b58acb3691851b5e150c2a0907c9b5f58ac444966d0d961964a0d87291b5e4614ad692cf0eea55bc92a8e431e5a3e548c48f85259247147fc91710a3e57442b99121100e17bc44d50f995322c4c54490f89b970ac4698562bac5659b48698dcb25c215142a1939f1f5a40ec4458e69219a128434094e0a077434c92a92e1151215042a192fb1b963094600956f2cda2a6458992cf1c8652f47ca907d2592508c81d90eb0f261e348848a1917622fb4a508fe52bca4c446b855e5aa6e579443394e0abcb58ac9cf8fad0a8a579494596651f163ff46318b9b06ba52248698f0916263a8c9c38c751f264dd4a158f472b92345a81dd0d324aa4b842a1966d1f2a508c2a092c920fa3e4ca5e8e43259e58ac9cf8fad15124bec2a28dcb184a3004af28a99162640ec4338e69270e59947c58c6318ea2e6c1ae8e391f4656445d8838129362fb498895df27ba286475194a11fca35c4a9b93752856444468f924f2262452c7558e1d224e51549a3948923c5345e8548fa6a9133ed4a44549b9b165394141949a9c734b842a0966d0a864bec6e5877f1f213d1e8698b131e123a8c9ba938718ea3e4cb15939f1f5a5794b368f4724320f3c1e58e392b76493c898914b1d5638748939455268e478c68f93d10a5211ec68b85daa5c3372c6128c012bca58acab7966d21a64954589939f1f5a4b844338865122a2184431958f270e222c6318c751e5a))) (q (q (ReplayFast.packedGroup 6 0x285c80992652b8e13c491c858d15123e6c827883f1d1216a460093772726372c57f8ad12b7655ec97b910d252a53d48ec5315911a0bcc444846910ce3dcc9a48e891f353b6644486cb0ef211a44468ed9262a42ea702d0871f2d59de44084952ced3e5e44488451f9e3dcc6c5862310ce3484234888d06d2084c48a87790d9657eca34886110c64b2caf994d925fe3e5c702872d0a3e528cae88265224217bc80188071db61ecc8605087ab6a245478f908708d2188c3bc94d91ee6362c4338d21111a0da41098ddb122a3c7c84384690c461de4a6c8f7329ae21944338d8b111a084c8dc92b92c6653241328d6f2aed53265898a031ee6362c7cf8a991df6529493e95372992245478f90872aea28648538ae9111a219c43291b918c611a4311877929b2535c8138f931a4231d4109902b173a554cb198c2504ba0994abb8d9723ea54e47f58e192ab22a24abd8eb91b662ec46008fa69bb722146ed88572136518495b52b988d2188c3bc94d9108a4ae48f69584aaeb245478f908708d2188c3bc94d9108a1b2c7b994d71b163cb443294c910ce223410987932aea4db48dc8f3f2aa658cca25826529ee45f4abb933d8ca24cf278fc91510ca188c7b98d8b10ce2234109888b28ca0bcc78f5087ab6a2fb4432862329923dcc6c5888d0426219c7db8b13210e2c4c7b98d8b1f3e3e4c5f6891510ca188ca648a031532443c77d88671a4231d4a52888d04263edc81587932aea18c48dc8c6322e2480c21b961b09da2e742748ea308fa516493e95371b22599454483031bf2436c70c8c252ab2597c5d8920e9b23280c54c8efb294a49f4a9b8437240636446c788671da22a246d88df91e7238643a58bb12ab242ba8b8c88d1b16219c4328f731f3e55d48dc8c6316263e4c5f694c914062a648878efb1a4231d4a5282131f6e0da481591712962182cb329461232e2a24aef8303282237e45ce90db0a52151c7518c2524fa2ab4a2c95371c3252a2a58c88d1b16219c4328f732aea2c4c5f689150c46280c77d94a504260da474594b12b8e2ba493e96590b1e54dc79f8b9d28b64dd4b1d954b173a3dcc44691b918c63e4c6908c75140652948158c0115a256ec8e694092152478c8968c072a3a2ec490750879432421c901919f1512549c2a296650a864f1c1818c6321b6309480b877f1ced549e5018f731b163e7c54c8efb240652948cf8feb2a4e443c58995372232585c9bb8f93122a21943118867111a426c4428ae9237255ec63193b50efe4e8c73b508796263e4c432862329923dcc6c588671a4222341b4821322e2421c2a2854328c2465c9e394972822318c71385291a321dfc79391890d523c7268cca031ee6362c7cf94a51d16596477d927d2a6e28645448eb526ee2ba44428867276a2b4468c5087a2e228645898f9310c6218448a88652992280c7b98d8b1f3e2a6477d88671a4231d4a52888d04263edc1b4902b1d16426c4428ae924fa59648dc953718c6421c93c91f515123ad49bb95ef21e249d48458377070204bc75e96232c020edc1dd8ad11b1255746d7917d221a4a549da8429281e36cc90f965f0efe48c49c28c252a16584485a55ef9ee6362c7cf91f50a2e223443391b918c63e4c6908c751532084c7db902b140646d4a4b9275100e0c0c5d890db2bde3094b2f920f2a3e2e74abd939b107a3e92843c88d1b16219c4328f731f3e426c44291b918c62c4c5018efb294a49f4a9b8e8b2cb22ba450c8f932992348463a82131f6e0da48159045210e43c4845812f1d7a5804568950f26ee346494a93d1224a42d4612965f1762547a843ce270cca22346c5886710ca3dcc84d888523722c4c79689150c46532469082131f6e4adc843877f1e4e1aa434b869f1dfa3c746fb8e731c521c1c7be870d1d7a451c7c890a503ca436a843ca031ee6362c7cf94a51d16596477d927d2a6e28645448eb526ee22344338865110a46e46318f931a4231d48158b9d2aa65564612965f1762483a80bca031ee63e7c54c8efb294a3faca93910f2a6e4464b0b93771f26348463a902b173a5564b2f8bb1241d39de2158f1d231142d64468c0123c62ec485a53b59ee6348463a902b173a554c61293b4aaa73dcc44682131f6e09bc15f90db0606554c93a54c99ee6362c44095750f26125c4338d21111a084c311886510c2218c3189465299239dc8dc90171102125c7b98d8b0f26218443186311cee53244338d21111a0da410985450c1e182ca309197210e4daca4c91b52ba6199c71392b70aae192c4258fc3238641b43898e0d245d405e80b846929ae1b2cafd900526da21148788f3f2c660994abb9497267a201c3799113245d405eada8f731b163e7c440957517da499450b8a0315323bec5449017111a219c43291b918c6084ca328f93092e18c4a6486231a4231d4a5283691d162c4ca5895c72cb254dca198ae90b1e4ddc79f8b9d28b642a4b1d912528c647d45d8957b24be54fc89f54638c46220424b94b11ee6362c7cf8a8924ca2c4ca198a1714063bec80b9537111a084c433957510ca5194ae3858f1e7e2e74aac94a51d1659649bb8bed28c641c48dc8c631e5a3e4c31894c910c621846908c752056389c95b884b24ee37dc5d8875f215d41c6ada8f731b163e7c440957524ca285c5018a991df62a2480b888d10ce21948dc8c630426) (ReplayFast.packedGroup 6 0x3dcc109902b294a35c4a9b93752cc2409c23487790d9649a4a6b932329b24cfc6cf963317623d6ca708261285637b46f49165210e53843338f73111a084cb1982650d961de4aaa93991b1621147fb95772afa4cf438683bd22b64afc13f8e10a2cb222c6329165230e44ac600920f18ea4612b30ca031d16362c446949520d240641f48b13210e0f9caaa858f0b1a4f045ce8ea31ee63e7ca528a991ae254dc9ba966115d2221461288f72c1a0da48158bed1ffe2fb45018e8b1b162234a4a906920320fa4589908707ce55542c7858d27822e747518f731f3e529454c8d712a6e4dd45748c2511ee5834109902b1d424c5c2a18a891d9a0df48be8df918ea2ec4a1593d12a3a2ab490185471e45547670c920f2a3a487ca6593471c9e300460391352a8e2b449444fff911631947ff8ad101f630048e691d32b76493c5d8942b27a2478c9a393a5180e5474907904f2812404c93c95491432543a750cbed14063a2c6c5888d20d240641f48b13210e0f9caaa858f0b1a4f045ce8ea31ee63e7ca528a991ae254dc9ba8ae9184a5834250902b2276220450c8ea1249a31d45d8942b27a230047a6947315123ad2a39cf7320562e745d8942b27a23e4c8438a03241e47c4a8e94731826305498e8ddf180e4d1c73092971c9e2a2489a957b2a8e54fcb0c4ea1a10e362c44683e9094244ec50c88810c463a847c98bed14063a2c834901916260f9caaa858f0b1a4f045ce8ea31ee63e7ca528a991ae254dc9ba939915d22214612960d205647a46009145025204bc75e912b18ea55cc8548f4d1762483c8f8951d28e6377c60393471fd6393c89a8ad12512551a8a2cd8b111a41a4b06908707d255549cc84a10b1a163c1f393c10c463a848f48c011ee644ec50c88811f26280c745901916262e7475194a51ae254dc9ba9661184a23dc1f183db042640ac8a293f91d9a0ddc8da8c751762521c6c583bd1ee607c431a8885111a0da48438d371f6a474c44c947d01f6063c18f96691a9a442c7e4923d00f219a433393311c525382a43d5bb23e22b44a8751879ee6280ca528d8b111a0fa458983e307b6084c8c3940915a247328f4d0871b1622341f4913b110218d47c98a031d1641a480c8b13173a3a8c7b98f9f294a35c4a9b93752cc255549cc888507ce309447b902b18c62ec4a1593d12ae6483ca8e921f23d2532c63a9347290e4b4c76a810923a555ce50c888116262a2475a51e99ee640ac9e88c63111a0f9c612960d2a3a487c92791e8a92b421ca4a84a12ae61de4311846929b23dcca6b8d8b111a084ca10941d27b6222c95c90f12c6646d4a685495a71622146c584a10c46421ca4a95730ef211a4a6c8f7329ae49a4365888d04264a84aaa91b928ca16342c792b92c660994abb933d1a52150c6cf88810c2e3edc930533d908a45f499e94e0aae73dcc44683690942188c8438d8b04263484ab98bed21fa56d47b9888d04260da42a294611b16485c44594bd1f26280c83e8a99151237e463191970a8659946908c75294a1284843902b1d162c4c9c594e12cb235c43338f952a6e2e74b3093752a263864aac8ecb2aa622049328ae9297a3e4c544891f18ea12845018a172cee574ca19963b0a8e42a455691252af630046e350fdab6a4f32ab9c8852ae643f429488572b46161c316935921a251848cb8667295d3b2e6128ecaaa27223455692030a8e544a9e6ca0320fa529484386230942568c6b88d8b292a3dcc6908c75111a084c5f6902b1d162c4ca0595552276185cb2c9537237251942c6858f110228646318f931f6e30949e68b9d26ea2ec4a15965f241e2a2475a4fb79ee6348444682131f6e09bcaa990db1f0a4ecc18181e523ae158c2ae9219228541f67b98f9f1b154ece9d9907ca5a722341f38c252c1a493c969914b1d56387489391331e9630046034dc7a3c64fc46e350878c46421c2318e331ee622341b48d8b04262454796872f0ef21b2c93494d71f2e421c6c68d9525ca364c7b98d8b1f3e4d344428867122a46dcada8b131fc62ba450186231e5a1de48d38a192472502485388632bf613ec430945708c6535ca528a991ae254dc4328d2118ea2234109904523723c7c6e78c63257230945ce96332ab20974a888a892af62ec460093d49f2f3e5ca3490bb11163ef48d086a505e6427c86294a29e5b280c7b98d8b294a421c6c68d951b264d346b8888510ce2454ada8b132a6e3a2cb2c88651a4231d44468623208a118c815888917da46e478f8c631f263cb46e78c2529722e74a2c8c012b76493c898914b1d5638748939455268e478c9e88bb1285552e631184630efe52e4a7651b7910218c48db4dcf8e961d543ae84cb1b9e370c7775087a10e222423486231c0a24543bc94d89c0b3d6c8438f731b163e7cada8b131406529454c8867111a084c702888b242e51c46b8953715d2221498f838106ee0bccb33928b18ca188c6908c75111211a48138beb2056219448a87790d9657ecae38ed923ea4c546128c0129ca18c426b8dd6a9cb286485395bb249e44c48a58eab1c3a449ca2a934723c64f4454494e51d6a07b498d9294ab8f421c7b98d8b1f3e56d443188610c46245444495fb0d961de423488651626280ca528a9910ce22341098e051116485ca388d712a6e3a2cb2c8ae9110a0bcc945931f18ca409c5f583691102)) (q (ReplayFast.packedGroup 4 0x502ca328a03294a3a2c589965920562a6469095550b1a52e45ce94592aa646e46318f931df649f4a9b8c7517da4f3448f8a891bf22ec4a158ecb1d6a386450c8aad0f2615247dc557d8e5e1de436592692afa4cfc6cf8fcca8f71b8ca3d5495a92a222436584a1210e362c4468f732b6a5554afd888b05e64e2c6e886810c9a4a9497f83e7269246fa9c5cf731b163e7cafd8c6511165254ada8b1314065294843938b1ae254dc5748e8b2cb2188c44492a109421de423494d929ae49a4365902717d62234109902b173a54cc9ba8f5b07ce3094a1f933f1762220450c8d9f285653849e89593224a4b947139539249e48e456894091b5e30049f88df49eb7280c7b98d8b1f3e52947459087292a56d49c58b132cb235c4a9b8b9d26ea188c444846929ae223410995fb111654cc1798c6515d24a84250877929b23d6c8138beb06d249d48c58ed92276365c93c91f51102286460095392b7648e4a0490a923b22b4487c55fba10e5254ada938b110a55542c7862309422224afd8f7308d2535c93486cb0ef222341b482131f9e52d442295f329c2463496594a328a634a46cf86171c6a09748e8933f0c6a542473a549594063a2c6c5888d292a41a480c83e91626421c1f395550b1e16349e08b9d1d464e645748885184a23dcb0684a10c46) (q (ReplayFast.packedGroup 3 0x16349e08d511d421284abe4ea19d423e7c1be93169f3f31d45448623094252544468d8b1b2a23dc84383e728f60fa47b98f9f2aaa16349e08d511f26280ca528e8b162641a4b2c8efb24fa54dc5ce93751c8646dc612960d1b263634822821320562fb47509317123e150c8c68ecd2846199c5d8942b27a2449475a84eb234e1e4c7dc85570a92431c3f24eb594323ad460091f09aa3362c4468f7311160d840f883bd1aa237fa6cad4951b2a36346c984a10c46421c6c58f73111a084c8db934d110a56d4aaa940b0b1a5194a5c95532afa3dcc6c58f9f111a084ca4a8d8d1b2636549a688850942188c84391b72b6a) (ReplayFast.packedGroup 2 0x1106495486990ef111d434e869947aa4ab4954a3dd47b292a118c7198d8b1ee6223410988890e5e1de4365926928d2560c7d093791f7a4684352888b05e64aeaa3dc4a1292a51ec31190871b163dcc44682131b2a0fa41f388f72aaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000080090002000000000000000004080000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000080090002000000000000000004080000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000080090002000000000000000004080000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 79, 86, 157, 172, 175, 187, 206, 215, 219, 231, 234] 0x48008804000080090002000000000000000004080000010200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

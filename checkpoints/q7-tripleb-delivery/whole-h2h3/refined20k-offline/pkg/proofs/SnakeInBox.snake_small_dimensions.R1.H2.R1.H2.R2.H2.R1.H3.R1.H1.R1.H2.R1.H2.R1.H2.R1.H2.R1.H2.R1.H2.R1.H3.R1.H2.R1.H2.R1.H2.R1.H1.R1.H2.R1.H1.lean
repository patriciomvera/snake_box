import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3646a895)) (.fork (leaf 0x108175) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1111f7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4e89b) (leaf 0x13583a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11518d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f891) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a899)) (.fork (leaf 0x18628c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14227c4b88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb6d66234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xd5da4346)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc728e3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16629c51883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xced96242)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x73066)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbfd782ee)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xdcdb224a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10d18f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844e891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xcad8e240)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x11e23445883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5602c)) (.fork (leaf 0x1622b448831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbbd702de)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xd9dac248)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb2d5e2ba)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625449883) (leaf 0x105603262))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd259d338)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xc357f2fc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644a889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d89d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b736c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120810)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x19224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4781f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xb8d6a236)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45a899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xd7da8248)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021f43a86d) (leaf 0x129822))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ea1b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1378be))) (.fork (.fork (leaf 0x10915f) (leaf 0xb0d5a2b2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x116a2b)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xd0d9a244)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11e80c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12681c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10f1dd)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1101ef)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x121892)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235464859)) (.fork (leaf 0x19623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbdd742e6)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0xdbdb024a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822c4578a9) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1101e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb4d62234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12222408809)) (.fork (leaf 0x1722d4598a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11f80e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe05b9370)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d459895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c48821) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c457831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xb7d68236)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x124818)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c54869)) (.fork (leaf 0x13a2544681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x122814)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b324a)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b875) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11218f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14227448821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xcbd9031e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5a034)) (.fork (leaf 0x10e1b1) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbcd722e2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x133836))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x12589a)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x138840))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11a804)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a626c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x123816)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc4581300)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1722844c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb836e)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394668c5)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4780f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x17a2d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844e899) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc9d8c240)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c64859)) (.fork (leaf 0x19226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda14426845) (leaf 0x87)) (.fork (leaf 0x1822c456891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xb9d6c236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a839) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xd8daa248)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021f43685d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x12e25449883) (leaf 0x131832))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd1d9c244)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xc2d7e23c)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644b889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdedb624c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc758db)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16629451883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xcdd94242)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d88a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x142854))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0xdc5b124a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14624c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc54831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14227c4d88f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb5d64234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc658523e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xe0dba372)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11718d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xc758730c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c6a859)) (.fork (leaf 0x112a23) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63b47586b)) (.fork (leaf 0x17e2844f897) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x11b806)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61cc3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744681d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcf597242)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xc05792f0)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xdcdb2362)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746689d)) (.fork (leaf 0x11018f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xcb58f240)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5702e)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbc5712e0)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023e440879)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x12581a)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3785f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1622bc56891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb355f2bc)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd2d9e33a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e891) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc3d802fe)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b22644a889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x143856))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb824c)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba35462855)) (.fork (leaf 0xee1cc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x107145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e899) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x120890)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x1622b454831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb956b236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x20238440861)) (.fork (leaf 0x1722d44c839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141852))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xd85a9248)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be35c69897)) (.fork (leaf 0x1021f43a85d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb155b2b4)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd159b244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e88c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x134838))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12689c)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1121ef)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xcd593242)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x19626c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6604c)) (.fork (leaf 0x16e2d459893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11d80a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xdbdb035e)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14227c4d897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb5563234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10a16f) (leaf 0xd4da2246)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1722d459895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11f88e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235462855)) (.fork (leaf 0xfe1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746689d)) (.fork (leaf 0x15e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x1822844f821) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xc8589310)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x15224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x1822c4568a9) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xb8569236)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d454839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x124898)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 2 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c698c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17a2744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc758e3)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122894)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xdd5b3364)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a869) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10d1ef)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x121812)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13623c45883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbd5732e4)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xdb5af24a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x12622c41803) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb4561234)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x123896)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc4d82302)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b924c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622bc4782f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422744c821) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xca58d240)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xba56d236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0xd95ab248)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb255d2b8)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x13625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xd1d9c336)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc357f23c)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdf5b724c)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac728e3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c629451883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xce595242)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2444688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbf57723a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xdc5b1360)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 4 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822c457891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb6565234)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2644a893) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2684b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd5da4246)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10f18d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x19222424809)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc6d8623e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12781e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b5c0df8ed886ff1fbc1bf438396121ba21c0c5cb02d90dfe3f6816c81cf039c0bd437d8bfa2942077c0ef02d9074667581d119d90ca61948a5e84fb297413e8abb04f109f613e8a5c86f70c7c52e437994a21bec528847112ea17f2119c233045a05a2046c08d09a2297a1bbca53025a0e8c0c04151905a05444194375825a0d520c2c18514a50dce2998a4e86a70cc41a8c40b07d50d3e20789fd14ad0d2641e8348869b0c24177834b85460a940b443298652205c1a4c84102f50d0e29b8a4e866f295c20580938126070a07ac40b081a1ab206fc4d1099a293c06f80f381e603d40ba432f93c627441f9432d8fb21f740b6432b8612293a194ca5f1026055440b432787fa1a4a14dc29b052e05a2192c283051205d218ccef91e11087610e8d4e861f08746a64303843a352a175c21d1a910b8e10e8d4683cf079c63042e183ce317a16fc1e718b90b5e0f38c5a85a3079c62c41338266314a166c13318a10b1e0998c4e858b04cc62642c18266312a0f9c1f318690afe0f98c32857307cc61842b183e630ba157c1f318590aae0058c24854308245e7427384122f32136c209179509ae1048bc884cf07c45d641f783ee2e7212cc1f7173507e60fc8b8e841707e45c641eb96fe082c0f58b708493082c5b6423b949a1db2115ca4d0bb508a6526848e844f292423e4225949211ea111c30105dd088631785b50c05087e2c0858314dd08766a180011a89086e35a86b70d721aec0bd87cd0fa229ba0c0c18114a50866528860315b21802101cba5174e07d62678a5483e730a40ce8c2a8267311c62481318262174c52b813314c104c6529813114c107be61b8aa31871079e62a81b518ad074e2888a58839330546098be9153e2faa070c0e117fd002e0058c0f17fe073400582050412303c0e48bbf179e2f84005820903e2303c0e48c1117ee2fe45f48beb17ba2f3410c8bbc839b2f4c54e8bd483932ffc5da8a93176d002e10d81d304122f441028bc304062ecc0fb8ba303ea07340f381ef03e607240058f071e0a2cca005c00b168107260e48b4e83e707cc5ac41ef83de2d9a0f3c1e716ed07360e68b8683eb07d45ca41d3841208140f881f703f22f945f38bd5179e2efc5e08bb7175e2e745c7821d03d6074c5b78b7116d62d7c04d8b5c843b2dfc2a78b7a8437082410281f117f62ff45f48beb042a2f845e78bc104332eb45d28a8f174d08565f58be917a62a645ea420b84162d6c0bf8b5c8417074c5af4209978a06c45e3420583e2080c5d841f1840a08240f881eb03a62e045c18b7b16de2dc45b58b5f01322d72104c1f9172108160fb8b9e8407080c0fc81f51725080e0fb8ba083f32e240018b8a83ef2e5c0c58b9883eb07340f88b84839b079c0e68b7483cf07bc0f38b6483df07cc0f78b5683e707cc0fa8f051e062cc20fac00b167d07ce0e48b4c83e307340f58b72839b079c0e68b6283cf07bc0f38b5483df07bc0f88f031e022cba0f8c00b167907be0e48b4a83d707340e98b60839b079c0e68b5283cf079c0f58f011dfe2cb20f5c00b1675079e0e48b4883a707345a881d303ce3bf477d8b2883cf002c59b41d383922d120e6c1cd03a63bfc77e8b2a83a7002c59c41cd968e07265258b428017291c59a400980122b5c00541c580122b5400541bf80122b4c00541bd80122b4400541bb80122b2c005400780122adc0054005800a29fc00341b5800a29f400341b1800a29ec0034003800a29e40034001800229dc001419d800229d4001418b800229cc001417f800229c4001417b949a292453541759496291c534416d949229345334169948e292c53241679466002a0b1ca2f0015057e4d1800a82bb2674005415b8f02001a0acc77f000d055e3be800682ab1dec00341538eee001a0a8c775000d05063b98006827f1dc4003413d8e8a000a09dc73f000504e6399800a826f1cc400541358e5e002a097c5f1000d04862f78006823b17b4003411b8bd6001a08ac5e9000d044e2f3800682231794003410f8bc6001a086c5e1000d042e2ef800681ff168c00140ef8b3e000a076c59b0005039e27b800681c713d400340d389e6001a068c4f1000d033e2778006819b13ac00340cb89d2001a064c4e7000d031e25a8002818b12bc00140c38952001a060c4a7000d02fe2528006817b128c00340a98942001a053c49f000d029624e80068147126c00340a18932001a04fc497000d027622b80028137114c001409988a2000a04bc007089e001204ac007089a0012048c00708960012047c00708920012043c007088e0012042c007088a0012041c00308820002040c003087e000203fc0030876000203ec0030872000203dc003086e000203cc417001101de1de800880e708a40024071844a0012037c21f000901b610d800480d707e4000406983de0002033c13f0009019609a800480c70454000406182220002028c10f0001013e0858000808b027400240398132001201bc083000100d60408000806701fc000402f80fa0002016c071000900ae03680048053019c002402780c60012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x964105824908a512462de8a5488e711cc0248a4e829b38c41858e2e824f1e2c3c8837b05d9045e0ce814d024e045a21ec30509210efe528863308790ef60ce83bc84430884528435386a6298a1b1c63d03423054609857f0af211e40808a4e851b0e740de8363051a0efa27cca4f0a622b8c1a144f794aa1a6c572869887e7132c0d886c910b613ea1f7ca6307e62b241f743838706296227ac62714a513ce3168a5289e30fcc53143eb87d6298a1fac3f514c50d561aa8a6089df1abc52b44ed8d56295a275c69714a913a634a8a5489cf1ab452b44d58d52295a269c62b14a513463028a50857b0af452f442f80021d1a0dfc1bf141507160e2842e81b7036c52744cf8a5e293a25fc531149d12f60d884fa8977206452f44b9902a297a115c131045507ee00081fa896f205c52f44b58f86296a259c7c114b512c60ce811685870b0c52f40d581aa293a06bc0d7149d036606c8a4e81bb0374527425584aa296a257c17f0061061e0c38a5284a7094c52d435786ae29821afc35f14c10d761ae8a6086b70d6c53044ad837a0efa0c1c18314a505e60bc8a5082e705cc5284075800601d20b7c16f14a105de0bb8a5083db06742d341c7838e295a003c00703d9072e0e58a5684ef09dc52e425d84ba296a12dc25b14b5095e12b8a5a89571804528449d8c06294223bc7b914b510d62fe8a5087db1eec52d43698f7e296a13fc27f14b909d613a8a5c85731a4c52a426d87da298a0fcc18b097107363748a588013002421a404b86c60da453640498096012452d847714a102be15c80af183a307c60a8c13039207340578c1d182615e460a41cd949e03ec5ff8c0317de07e45e980b517a902be24e826d17fe07341368bff0956127405781f917e22f5c135843f04060964105845304922da45428b6a895709b45ff849d149e2fac5f780af03f107365f48bef039a07e2057cbd3015e2f521ebce0707ae38220b8c17114a112a611f824702d1129e05c80b702d1129652786f5099a0dca251c30d10ee0bc2250cc970c6e3262229c45316f909b61368c06888f111c766449f888e3b2a24ec26d1811080e1018ba8887f10fc5dc449b94be1d64446881289331ef452d449794aa1ae434b44959d4e3aa41d78a608923297c184830d14b61d6440d448f9b6a0a2c6db448399d61af4676447d9c0e210c704447b94a61c74244862c88f3190c0d2817b08c300140ba445f9a52099c693445d99f233ec6758ced19be2ad466b445b8d4e295a22cc2ed152e0bda22bca4f01ae2a5406a4455825a0d720c4c18914a50e9e095812914ae1c5c529435985e62afc176405394ba08bc18f805286a320fc41d8a6e86431f6c3ef82cf86a2298a155c2fb06360bda13dc3a7028e0e22139c78f08d21eea133c72314b1085618f83210413138c2b24205859e210c52f41f3891a07c613d8a5c83df0d6453041e782fe1172099ca550d362bdc34b40e18b661a4a05dcdb5052a36da005c1ef08aa079c09981f7188a07cc1398267001607c41028209184a304c6138bd3042a03845ea8bd3182a304c5d28ba70176147c52740e1975a2f040708bd5182a14ec5db40e1979e2ef45e68be317ee0384605426784ce2f7415581c917e509ce15581c904e62fdc606800b184d11566318c6c83df320463f845518de07bc638445583ee310416682e1057f318c63541f7857e11541368c0d03ee09cc5fc4455984609b46038bff184230545508c1284db07dc5fa8bf3042a07e60f58bd883ef07ac1338bde83d709b422a845703ee07e422981ea88af080c5d54455887e2eea229ca5d08a62dec2468b7888a7294c5bd805f16f1114669a80071a6d113e6b780051ae1113652e8d7d048a35fa225ce3b114e38f2224c4491d3e260474e444994b6112474e89831d3d11265288e9d07363a7a223cec908123b1a222cee9038a3baa150cef100123bca139c26717c60a8421f8205177d099e13984450406099a222c43f1779080e5d28a55174e080c0468a4e888729746b18d61042e29820e1c1c314ad11062dd8692887f2ed42728bb6887b11ac302443b82a604fc46e44399112220c5374437881226a41fa443382b605ea218c69914a90f3e527830b06020f3c1b9442d92de257a1b3ce8106ce3a0a215c8e3161e2392214c81114bd10763488a54834f069c536410d94a60f940868626883333ac67686cd14a90fc61f88a62882f146420ac71d0ac9014e52e832502ea014c13e4411918623140b6440f8bfe2942206c05904e910264f08a54880b15a406584018ae605ea1ffc535149d0d061a0833f02d10e361c6839114d90ff63e587d502f50fde52f8817161e2062065c569019615921f4c81314bd0f9e42c885d02f50f963118a5283b333ac0ec8cec87c3165c2cc8a6e87bf193c3268a6e87a7296437d83d287b718ac56f862887af214c426817a87a72964280871d07050f465528186879f132452f427984f229721e6cc9d19650f2e41b8ae710610f1e3748a58878b206c52f43c3906e2ba441a43c18b961a9a1dec5b10b4d0eee75881bd1d650ee60bd875310350ede4dd8b08876b0bc456282ec876737646f741bb9c8e06ec724413d9da604f21d8c33107d50ea656383f2874b1ac452b4387870e3b7209ec3871db503be09e80ee873f15ac56f856c871f29741d0827a871718c431a8a6e870f) (ReplayFast.packedGroup 6 0x19a664b819f1931199e2508c850885082e52a86ff0d6a13da0f5cde71bf638420e4c1eb0392082a32ec3190092080a32dcdbf0cab36546d4464b992e192c64c46539d0224d4741464f992e065c64c464d86920f2a0f7ca6103de2aec1ae463190821364419462d9cc639d2315cc970c863262314ccc119910f9e70383e71c11040e08181748c4f139c087845a8c4b0f1406983e88c471d644b785d48c3b090c11e81688c37325c31e8c988c2f35443ad8d528c2738bc18b8e308c231d64474460b99d61b1c67646058d6a18120b1c4c502d904d609a816314dd182604684cd01ad041660a8c13020204140ba411b823610c2302c6bb14dd180e6ff8e148c0335441038d528bff016c2c745fd814e027c2b345fb8222134a2fcc349106517de18282ee8beb16cc0b645f3886a02a424e45f195e6103a2f7ce670bdb39e474445eb863e11622f4c20502e9179e2b1844b070e149c15f813d0541179635c817a8bc704c41aa45e185e62b0c17745df9992337a24cc49916160da22eec4c503f1039e271883302a2039c2b545db8d72139a2ecc4cb1039175e234816c8bab237c08d88e688c7118c0f345d394ae171435b84ee8ba304bc08884ee8b9f15bc57385688b9b0b3c53045c994b625bc3ac80bd87da02f425a43b994be0ca41a484cb0771171e1a4817b0ea612ea2e1c57109b215aa2dfca5f0eb2277c1f440d18572034421845bd949e15c42638372879f297c4ef849a86570cac1848571079d16c637983c68b5702c40598168840f1d741038a5e84ab296c1c9804704a916a605880b3031d169e0f3816c821316e449a88dc820f04240838a6c8b4b277c52a45a388ce079a2d0c14902d1167e2fa85f711bd0cf646d8a63067a29822cec1290961166e0a184b08b330334071856a8b2f239c47287550b7205ea0abc8e502ae237a2cac5b909d10f460fa8a4e830b294c1e88184807b08dc059803c8b2707840f28a6c8b2308040fd458f807602cc0a284ae8b1b06ac0d48168831f0cec19c816882df05bc5558170829f063c0c98174807b00f40a784ae8b17144c0fc4317862e223452f452b918e23240b6428b8f960a2c52d451f9cc239ca175ce571c660baa28ece0d1c3d146e6f18dfc8a33378c6fb45159b763742288c2591b49143e6c88da488a336446d5444d88a21132286ccf11a0d14266788d0c8a0b331466d4503998a3382168c2d1196508ce1198c8e88bf31d4647444f84663222221cc7519110b8e171851d1c410b8e171851b1c1d0b8e17185191bf10b8e17185151bc90b8e16285111ba50b16162845f1b790b1612c844f1b4d09662218259058a0b8c6ac44438886364a12cc50304b2143c68f450389fa143468444fd89f6142467944fb8926141466e44938926140c663449385a213f465a42d1855e13ec64f42af84660b44645423385820abc63b4031801e00340bf8059046600c223cc63d034211e2240c8a90901112650185dc888b28ac3b742cd9456124a0f5c1eb0599082e0f58c030416112460d42c183d60b042228c04888f147c22343bb877614aa2b1c51f0a55158673f8e8e8abb39f4747455b9cfe3a322acce7d1d19155e72e8e6c8aa7397473545519c560c3a2a7ce051c3515367018e1a8a97381470c45499c0638622a2cdd91be1150e6ed8dee8a8336c46e3453f9b66371a29ecdb31b9114ee16f8d9c843b344c10e45379a2a087229acce919f914ce6738cfc8a6333a467f452f99763342005c00b19550b860058ca8859b300c16041eb859a07ac5ed42cd97ae2fc2150cedf05410afe76f8ee4815f02bc6494249815e3242005c0af001632520fbc24918f102be29782bf05c20b3405781f7188514be1248c7c8a5b092463d42a19dc60a821c3ced5070d111e76284468a573b0c223449f9d82127a293cebf093d0eee74d83ba8a3f3a641dd44539d2e114a225ce9508a510fe749843e861f38e418743039c6e0c0a0ddce350376112c72041bb8376393228ece0b0a3737d428ccde10a2b373c288cdb908bf368c227c4431b1d0b7e6af82de85af357416b42c79ab60b1a226cd570589110e171844d089e35542218d64889f113c6b9444d889a360210ecd2504390ac669182b084d7348413544519a3a0962171c50f05c6114468d845f1a5511462288d388a1f3414286ccef0a133364282ccc30a0732c427ecc9b09f7321c168c2af18e50b0660c820a855f112427d82d1058230ec60b82ae89f7318c6324449980211165eb8bec84072dac101431996d2080a150c3190542111477742a185423bda18cc31908921114776444985423bd21ddc3bb1d5e112475243bb87763ae2229c4531d5a1124751445387763ada21fc43f1d561124750443f87763ad2187c30f08963912187c1bb1ca10c0e181844b1c850c0e0dd8e4e85d70bac2258e3e85d706ec72542df85be0bac2218d6c85d7113c6bd42df889a362216bc2d705be110c6b542df889e35e216bc44d1b0d0b1e16382d7088635a216bc44f1aed0b1e2268d84858b0b1416384431acd0b1e2278d74858b11346c1421d843a0b1422f8d32858b11446a042b1861e0ac422f8d308563114469f426b860609ac22f8d2e84d7114469e425985d6096422f8d2c84b3114469d424984920b7c0578c3f058d09266318c688417082c16b82c5056230f2105cc6318cd080e135843f0406))) (q (ReplayFast.packedGroup 6 0x9d22abc7570bcd154e05186e2860f0c1c536453586020bda298c5350a6233ac6768ce319ae2ad466a438387061094531449593be2952171cdb51b6e123c3e98a5a829b0534171430f861e0b8a163c30f0aa509ae13582c68493092465242eb815e329a171c6ef0aad0b7e3778e68837706ec7068e2484070bac3008203092a0b8a16bc2d70c020b7c6cf470585ae366a378c2d71b3106ee0dd86f0860738a418143af875e2982209c9fd0826295a1d7c3af14b9077e3828a550e0e077c527470594a21c1452a475b88221d72384c0150eb510be040842e8d8f0464384461394b21c7430940ab810e1b1a02cc0ab00b119ee33d8a548b6316c452c47618cc213142c5427384e6296a22aca610816115211fc23f0ec113fe3c784fe8077015c01d40f9867203e239bce811d060d9c39b46e58dca297a24cc49914b51dc632f85af03d9117e296845e8d871b0c52b476f8eb225bc1f6476d868207ea3b5c75913be20723b4c5af05711d9e1988a608ecb1d6452d4761866619ca3afce2706051d760b685cb0cb217ea3adc18f0ce51d4e52d897508e20fb23a7c7db14c5119652884650dbd17ee2d981ec89ff122c27f42f98b72237c470893b024217ea0e9c31f05f102d605a81d3149d0a4e0a68552807702ac0a2803a85230a441498a6c891b0abc16883cd0c9e320a16ac2d508fa297a02fc05f091a294a3a6ce110e971bc471181ba8e9324ac74140cf8c66033a3a3c66d0cd605b23a2c12102f50b5670382d51c111d0e010801f020a15e452742939b6a0a4c6db442f88221d4421742919b6e36d41488a5c85270a4c52e451d8a3a0baa0bbca5102f22a1c0bb474189ce2be427640db81b6293a39fc5bb12e2237a122c24514b91cf652b8cd509061cee66f8cf481f7293c5f580fa8bdf1bbc2f7406f86aa01bc1ae473994a618bc2e284d2853f261c4c78350845b295c347862701cd03e614f80f7840208b4339404b81ee03e402580f288bb33ec22e8cd519bd1cde1b68a6c842f33ac06e8cec805b085c530402b805600b406a47359c2a3a24399ce271cf20c0c398c6ef1ccd1c8e52881490e451cbe09581ee8e5b13240bd472b94c20e8c1aa436f86de2982394c49111b9081e103875b14b5116e38c845a87a31bd426684ce811b02341e8472394a20e4c39147278d46000c0ba4723808e05c2390c9d105711c7e52b81cb1522071a0c4ca53030e2a240c4471581a21a8a389c1e303011c2608f814909611c0625a80bd02b205ea022c0d7008a03620d0cc97193206840d28174880315c420046ff81ee03e453646df94a216ec4b8843480bf017c52e4217842e297207dc1c9058203ec5ff467d853617da2f3ca5f0cfa12e218cc3191cf6158436f85e68c2714040e641f7892a32145298a5118e2193c0fb8c8d1941154618c85e6888f0c64223414d829a1542175c613029a0baa21fc319087d06ee0a681ba8a5b1254296444d8c02113212cc4950c02080c12c8daa858f180416344fd892a080c27e8d0c85af180416b453b8c0214ea124c49504911bf624a81f68467080c24a8232815f1254057451184061254300851089f7125410184fa858b080c24a8601058a3742227c203092a113a37cc203092a13f468342d1892a080c16842af892a080c15742c1892a080c16041c9892a080c0e44493892a080c2498ce08a5f002c29745638632158a1ddc3190775114e18c845288970c6422545578c26155a2a9c6130aa50c0e0a68302861f0534716830e8de3184c72c46ef8c26396a375c5070a1605b2374c12b09611b9e09681ca89ff13fc2d146e188ba32fc66446c7811e122420243bf94a20efc23586330dc1037636586c702f5036e06e8a8101b51b9625c8b0b096d1b8e52884d10dc32bd4207404394b60a24021825a811b023452a4235846a08e40b44579982a15e460946df9d1639c473a46db94a2119438184348daf3a043518e828da7080c24a82af079a0b442508c84850b0a141438a6c8d9f0c94108827e8d9b368452e8dc31b8a1b262478da91b163652362cdbf1b82123c6c5850e8d87135457f845a8d830bdc2f0823d0b551afe2128a63143e2962357c37114c119763798a5485c31d4446f400b892a0b8432e8c830c2e1abc005465d8492002a30bc64f18dd184e729833d1ca9125661b849118710c6624a8a5c8407184c10184730631184e52886130406197452784750631184e52d8319009a080a300c6010c2e296a0a6ce311c5e1ac40a6861314b51ac61898a4e8d5f07dc05745c78b8e297a356c3a107111aae2508c708d530e841aa46a79b4236a2351c935126605ea07dcc1501f6304a34dca5b0eaa12d40ad88dc8d3316e43a788de818b031404d816c80b3016401d469793e227f41fa403b807612ba34ac0a3017e159a348c09b01321592347c56b01421592161ca5b02f6165c3aa815b096907d60fa84cd05851a1657084be8bb7295c26b85da8aeb15d42bb8a6e8d07296c3e48969096919f657183c48cf719d457085948cef295404380910b72165c09784308b2b295435b85948ceb295435b85b908610df6528897f0b760df208ac2b9022a13aa339c21303f50c4e33988950626296a339c89114bd15f601f84ae8af715f42bd8a6e8ce30a3c0ba466f94a218bc2da822115ba1342066c0cd01c6159a067c62f02f5032606780c90acd) (q (ReplayFast.packedGroup 6 0x3a0a3c8c79114a521e665087fe90eb11e464c48739b7e200a438c1b50afd21be22183cc853b1bc4135829c90db012402383ec90d7153c423ce1505261d7c42347359b8615243fe82931bd615646ff87348f9f0f34665449f85fa097221fc3cd0a090b8e6da8db705c61f3c537413d887e127c09e48699b2e36a2433c74b1b2a38446d488639bf621866df88031bcd217e6da828f1b6d1b16362880290b71d643d64859992e32640d081b10c791fae66587ea8e6b1cd428a47eb99aa1cf466f87ea90ab37ec3a6484f9a1609aa425c3cd1996337a12ec25d14b5196e32d880284bb0974543825a908f156439885ed8bda1452422ce810fde3a0a0b9ca6107422972081c1db02e503f607e8102905f1d644b7882e90870d2c17643cf861225bc4ef83cf087a13143d780d2907305b426fc4df0ec114463ac896f13be237a175c511058a0bac41bc48f1b1520be2dc88e89057143c175482790821b92412c2f1076a1dda220ca5513be110240fc30905e11af667586bd19d913e6235857309f11c1e52889710e0d207645388a308b1206e3ac842883f319b40fc481994b2288a159ca510c6611ac20742a985520acc3fd4809990620245294373814e0dca40bc4cd01c3277c070481587d21d44375465b9b42297452d8d8d091e196a409c5cb0f4507e627081f89013113c4044811862621ec17845bf899a16fa406c6bd02e9202e52c8a1e90130f34355848c8d8b368452e8d971b521b12403c5570e59201609887f88c7b18f4321817a8157100405584890fcb2b9c2b747d399d633d205fc0a1017e13d23dfc1b102f51e6e13482f08a87144417545278a4e04f214ec29d0fca150a18cc7e505be1e6c18c448d8fa61efc2464203853a1efc3e98202843b0a743f2821c8da71f9418c45518fa61efc36945158fca1542175c29d0a2909663e987bf05d6096227ec7bf0fa613f22a2c29d0a890ece14e83b284671efc11945118f7e1f4c28844fb8f7e1f4c27d444f8f7e113a37cc7bf0fa61be2168c7bf0fa60b42157c7bf055d07263df81c8879b1f4c1e644938fa61efc249452f8fa614ba005c7d3001632ec66943878fca0e1a09ec7e50279200e14e8dd490031f4c65c47ff8fa632da3fec29d1bad16fe44585be8ff7298c1fa8ab304d9045608a83288ff3294c38e87f589160f922f2c2ef15360bda01fc6b70bc900c601f80b90061015e01f80568fe7129c176425594b60c2412a42c58fa60a743df8da105891fbe3d081b10d451fb624888e1163e1ca23f5ccf7198214123f4c17b0fcf121423145098a1209aa08fc06702e9046608f811909611f965308ecf08263b4214ecdcb053a372c3ef8dcc853b297c14e8dcc8fc7339422e423b805a04ec11d47e18262104c0f747d586e62b6c1a1411b825e046a35ec6bd03ae295a25bca5f0fae21ec25b47d3995a1e0c65746e194ae335c67186e0851736d41458db68fa30c2417a45a18e6239e2286c14b0b4111ce286844c809b11cc0268a508f9b33ac0ea8cec8f97075c65f8ced19921cea2c4c0ad17fd161e60a8c130b12161c53747c3863e02b417842f5863e02b417a47c1854e0bb2160c7bf17fe15e415740fb8f7e0b0407d47bf97a602d45ea47bd9996337c3ce47838f0629623ddc31306e51ee63788dac8f67297c44584cd08510bce18280ad05e51ebe3c4878f02d91eb64b788e68f57197c330816c8ef7297c2148b1909710b062bc82c08ee70d2441088250d1d0bfe18d82ff05e10c1e0a5814906950bf617e8306892f09ac67a8d0a8563125c3b9426b85d609aa101c2eb04050876175853119ca087467c853b1a1e150415883b30de215246d682931b8615646eb877b0aa11136175844c8f530bac158453785d614da3d3c2eb043914461758510858b0bac162439b93020e6c52d44af8e3a13d202bc0b900ae12ba3d2c3f907f606520e2c3fb03891cae3c28157025e05ea366c02f006a070a1b0c12d06c117be09885cb0e56294a2a1cd951b5e1b3429e8dd70a8637ac2a48dff052638542ac875f0bde1542366cdaf0d991e8e46285fa8c5333e422e84830c51034e069880510021c023d0c36f0d5e05d2285c48b0a15037606e8a548ca3325c3288c988f3f182c52a479d99ee32fc282479b9cbe398a393c6af0e4d1d162f9874509390e561ca898114b502ee6da8db7017619c2268c4d115ba1272396c72d14bd1e66002817a8f2f033c2dd82188e4f0dbc393406594c21aa41d0806506bd1cb639683288aaf297c41e85568d531aa453047959b6a0ff46db479394ba0eb402e82748f1b1e345304791875a29723c6c3ad06e90e6e1cd897114a10bae68c81df1a2d02be17580af0b463232057c0af1949168e64b8c99190a2ac4641450b8a16168a2c2c2990bed15fe2bf858502f51996271868e841f083c0fd43b18cae198c3328a5714c6102c14c842307611e1e52886f30dbd0dd6530840b06e901660a580588f0b238458688e48f07199452a47818a26145c0b644c394ba017418f8274832b06540c88a6c83f3130c0fc477f94de1aec4eb84ea8efb20b458b882e8ef737ac7448dff1cf238543af87308ef331c422f8a511942328c3278c8308851dde25b86e50eeb0c2c52d4535845e14d23b9c11502f51d7638c85010ad5154e528846b0aa51c1e528862f0b6e1272377c8a30dc7229c1784601805a) (ReplayFast.packedGroup 6 0x38543af87310ce6379c4398da91b2a213c67a8cdf197e3322449ca51084a296c053830914b2288c3cd8a5c902f295432f86f5102d1ef653087bd075a29723dec7bd09fa296438c8c7117fe072422f8a5114b6029c023830900ee287c75e8a231c3a363423e8a611d22109437e80af0016294c64184430ffe333c2988a5d0756123c13481d10f3637746f980b51a0236841c3854114aa32fc3ea8cc917d6339422e889110fa140c3788cf5109e36542e047bd94c21ef41d68a5c902b163c1a647bd99aa31c427e8bff0392117c52c8a1f1d7a288c70e8a5b1b1a11f474884250dfa02bc0058a511906110c3ff8ccf0a62338c314853b14aa32fc664873d0f521bc452e848f04d214fc6ee8df31a023684158479b94b608bc3cd476181f62fac396c6f50c2513f652c8a2314b6029c3e88a5c80ef296c1cb8076894b0724221430b9b862002053ca61014e0eb452e40a7949e029c52a878314b21bd43098a5285bf37cc28c42b1909e2202053c0a714b90a761a582ce814f296450f8a51084a0a741348ddd1c3a363463886fd015e002c5f480fb08be29841d68c8308861ffc6678531014e07646658ce508ba14ec52d848f073a0eac23e8e9105be029c53083ad14a6296438e8a4f0a022944212829d04d229544ef84cd0dea195c27e867b01560ac216fca5719ae07443de87a91be61bc46d0853f1b5a0ecc6e18549100237fc70a875f061e32fc28285091b2a36a44398de71bf638443a582df1cbe19ca16cc8931bcd09a652d822f11720c04134429d94462962053cc710dfa02bc0058be901f6117c53083ad1906110c3ff8ccf0a62294c52d822f149e363423e8e91084a294418f88f31c3a22e46ee8a59143e3af40538339068a0cec7388e5f1d02129c1858df31a020e1c14e8a53102a295214ec29d079a295430d862b11e9029e50f8ebd14b60c7c45c8ddd1c3a0eb4529822f091e0e741d58a4f1b1a11f41d78e91014e0eb45298a4f0e2e0b6405a87d514a90b6652d831f11720eb4529822f0616205452a40a794ae335c37081d1092a0b3c29d85571be6340443e86f10a7e0ecc2a480a705b209741418da110b236b41e68cbf1b861ef42828801109e11cc6ff8d9508a2226c70a88730a321d7c464851d061e1d82053ca4f14b60c7c45c84950aae08bc1d6830b14aa133437a83e901c21d4437583d1094a029c39681150db223343d548f593be201a40ac71713be133432c88150fa923ce5118a58910336542e0cdad1b8615142a488808b5b30540838c1281c3295432f80e083db231433585ad0b8207b2478c303061d22066d4880110e637fc44048d18e960c6245dce5f0a3d22be7008e148d4f1a9c43941a3992e068c64c489988a2200c6d0850e8f97295c02b8169066f06ac19b44bb95ca12ea3cec84110690cde52b81e3066d141e66b8a5711321f2c3ce41f98a0e07e243ac875192d1ff674087271d0518f664b863d19310d6618f834b06b10c2e52d830b04d220423cdc79b04b91d86708874b05be1d82134c26904b919ce75e86d311a2398a29bc2a30ce50b5e29b82d68f4f1e9c16b453b8a6e14ea1c3c7a70a750afe1c382be8a8b1ff42a248138ffa37b2400c7fd1bd509261248800815f02bc40047a99a221ea23ffcca30ffd1f564578a5889f313e452744af895e294a217c07f085d1c2600887088e17077c38546598cb2204a2dfc5bf14bd1b1e3ea8a4e866b0cd4363422980be08a2226c8bb08990bce14c82f2853b335c37087bd1a1e342c3d4829c890f121c231426f84c209a422c41fb816202cc54b85ab0c3a0d2c0fd826f0d8122a660a8c1311520412477c299060a178222dc719039908e652b84e308b5083610681fa80af08e402b40e181c22952476c1a9035608d2475c7190d1d177627085dc91a323443a548e1828a050c0b446f98df211323e8c22f06121f4446dcac90f85015e0a2805691b3227c30248d79a02213a01cc1c30072072a46accf50a1122ce45987bc91a71d2c468ce11119f37cc6fd48cd81320432055c08f0155088e14c822289fb277c2ab426b89fa09aa1e8c3d1149d22be32b88ae919725bc3ac88de908f37fc42344b389662c4c23b48c99bd237cc6fd48c789b212f23f2c4010fca10122f6c5590bd922fe42084ba917b0f3428148bb997e1be245cc2990a6922de24583e4916b12242b341f783ee1ffa3bcc7790ffd200e6e08802900b25bc34688dd0d4629741d783ad100a07ba449cd95112522ce4558cf484bf0c2412f457d94a6321432782c484a708d42be41eb9c2a36a43af8dbf061e07ac18c407780ee094a458c4890add1f2e1e680050f960682448c3cd11223262438cc15182621c408247619cca1b4a26ec4dd0ec122be37a81cc8eff1dfc52a48ad836a02ea2bac5750fa922ae2418cd6912331c44488a50915300142bf480d82f2124446f449f99d633b40ea880c83b32fa45278c7114a22ffc2bc848c83a3296c11781d103b2228424f41eb900607ac3a5489999ae33d43ce8899042d075e6758ced042e075c0ea8460914333ac67681d703aa0c92081c1910205227616f8e789137363452d8a5d1b42123c41548998c560f321b9c373099d225e1178a5c912b31c45288a53190a193c43748939b5221ca448c3cd091a0d8c64b48819c2a379c3af8dfb061e1d3418c487d9a1e1ea243dce810f42)))) (q (q (ReplayFast.packedGroup 6 0x2ffc2274671884617aa14ac2950ce1226e44d851880db09e403682748c2b099c30a459f8ea2167a0f4c3b30a9100260f4800885030844141828092071a3c073418d829e06322e8c12f074a1742480c5ab05dd23fe262844091f31bcc2dd849c91eb132c10e43518e220d42255c633095523ce4798a1f14c523ce51188f306622982479c8f9149e09043f588f5104e254c52a88f313be23ea47eca570e8e08e247dc7510e7d23e652a86f311ea1f4412087eb104e25c42dd8953086a29544ef842b11be055c3a8874509b2034426586d90dba1eac20e809901c615ba47bc21102e916d652a85b5093a047427b48f594b61d644ba8a5513be16ec4a988de91e7295426686f3088211943d548d1899a110236dc6db02d915b63a288e48acf15b45778566919b0c6c13e48c9833205d2049c1e3012522fe02a827890c71d2c4318e108c9b00b432648b7839e0a123b4c65f0ed112ee1dc8349097520e619688389163195c38c81cc8c2b04c430a8180915b199c455c61710f1135626a84ed160a295a3a4c7491d0117ae12085ea91270c74178489184e61042353c2651b6a1a9a440c68f0b321a8a2b2c05f00ba15920e1ca57081604b40e146e794ae102c373484799921cec4274827872609ea333c45f10f2199c3ff48058e3208223f9c31f0fe51fe604880970b6e1d1446e403d80b600f21acccbf19920d6452a47eb884a287c53147d399ea1ea2076c0ed11bd1f1604385b9043912fe453877c88db293c2368573097d031e28087d48137031c04d841081b3011c18480d88f672c5c3d947b19b861512158cdfb05611d96239848314a90fb63b283ec8f371d643e2476b80be09f2093c7af024e06742534761899610a239ec0bb03621e5227fc4ff17d51c06664873c8d83138c41940ab815605ea216c7af085919061a4864106a114de11e85368ce72ffc44846458ec2296231dc549108d18e63c1866307d5189652b87170cae0742284c9df0bb9097e1c9825e84d71424455826a84bf011c12f45dd8996209a2ecc6250e020f122e0c087015514fe70883028a0f02b40e944af94a61c7445b44878e0a36b222ec8ad0f2907160ee81c483a3295c2e286b703a1115e42085d8874b2ba41d243d1894e074a1d5c4c9117d05ce60a83e1182501de0b98076873b195c01f84f686b3140c45942bf8cea16540ef808d08ad0aee0ef8106855316541a442a183520d4a134c1ab06a5095652d823704a9087632b803f0d3907ee15f82a08063129c0188358820f296432b8717039903a607481c280ef29742128e9114c201dc52c8a23143e041c10e83af12de257c19e8a5514ae0aec14c82a90bc20b3c05a81a903f609a426f8410857731c437e83ad190632345298a231186231452a849519ae3af470e847d075e02bc0058a511bba16fc5f580fb08861ffc66786e10a6232fc6648cdf04c21ea416b84df0f021c740b687e7091604342d383b90f6e1ec46c58db70de214fc680884f1b2a36846f985c085633854708875f11a1098628387d2843b01dc52c895114aa08744ef85b31195087626f87ae820f041c52e41d1874a2ba42e9417982422372083c42514c201dc4b78a591432287c5088a2303a20ebc4af833d1186231431c8d011c3a3a4463886fd015e002c1d583ad073a294c6418717191a29544ef8657020e23144618a230fa2362c6808c710dfa02bc00583ad190632344b787590c762fac07d84430ffe333c2988387063e0bcc6ee84830cae294c38b8e711d7a387423e83af14a237cc65f8cc919ca117443e86f10f0217740b684870f3609846da8da10a7e17046ca884f19ea140c1e68c971932069472f821c820f2ffc27184df0f0219cc0e483d102da07345f584430ff2122c6d081df0dda22443ff85c5095e169c10a85650ade332c66783490092227c672845d0a6210f443e82d7020e05e41d68a530cae277c38b875909961a2407a880482f31dac37282990d8201840d4804f02f219143f58438820f012466581df1d7a11f46f98cbf0a0622cc42787051b5a14f4158829904da0fe415d83fb020e03523f5c60513d2139a158cddd07721edc3d882b08f7b1cf4427421d908a08723cdc0ad063e1d644b787c309460f3c46683ec8f2330542bf8c128ce707e427f816c8c77222c0fc83ed08ce05b231cca4f03f205b452e83ad09fe294a0e8ca5900ee298452a84df03a107ee2d481fa89fb18e431d8a6e87a3294c05f88b08563362c6db888084d3293c445846707a107463c787890eb61e42053cacd04d901de5308425014e296451180770ce601dc52c8a23014e298421281d10b5229741d681fb035236340e88d01084a296c52c8a1f14aa120c63886fd015e32fc6668cd519c633e443e86f1001614c41c380b509fa1c643ea8beb17fe072422f8ebd1446387423e8e9114a2294c6418a5d0886123c1348da10ffe22442a08ddd1be61fac158467394ae06a433985a903f62972339ca5114b60c243cd8a5c83a329645118a5b014e0c242128a510f36297203bc4fd14a2296c0538047061201dc52c8a231c3a287c23e8a611d2210943de88930b52340472f81d1075a29720e8ca57059e0a646ee8df319ae31c45ff81c908be363452d86fd015e002c5288c8314ba110c1d5848f03a21ffc2998da1199e1b841c3854110fa0ecc37885491b5a0a4c6e188011bfe) (q (ReplayFast.packedGroup 6 0x29720e0c41303810bb6528806312f200341768a5303ee0d6444a81c901f62ffc5f4803b0c3a29721ecca53025a1c4a1bdc6f10a8236b41d9873485db29644bc8011001a0f8c1ec806305da1de40e48bff14460dec4bb42ed92f20bb41218a5c85db018c4bc801106b229843a0896b0c1a296c3a0801102fe003452a83d907c60bb419887830e5a191452785f714be10144ef84df0f1217d4358496b894e16ac0ec460d92f2004400683e307b2018c3c1896b17d203ec3068a54908f335c65f8d01108d0986130884e92f325e419c8a6092f31e0c46b8a550ef219140fb4977894e0bb430e8a5c91af235c2c6870092e7323443c496d97d61232306ca4f0e5a2252202ca5d13be018c0b48895114e0cf46388a510e8216ac123831f0bc2320c18484430e3a296c1e6867312de326430d8beb12be101404a808f012e0c3418482c2880b1834280840492d708d439dc309120106e6680887c835f06e40d78cd719d61cea1acc3591a02213a06bca5f078a00cc06b491f8c3a247a4b4ca590e3a0f1a4b3ca63143d259652c87190399199e6718cf88c6f03ec29686670c6e31bc119811902090826392820892c701ec52a86f50f5613042dc82b88f7f19443df4539899a14e249fc4010dea24fa4b0c15b10111e4e52e82130f25070609881c1047125664ac8a5292bb287c531495b94ae1c6427186268cf7195c33d4959875a06022c8c0dd08390a76531840b07510a6e14d80f6841b0a74531420194b608bc180829b0402164429a826504b907fe0ff820c917f1d540bd46cf94ba0c941d688bf0d9d231e26488c692ab0b3411448e794ba368405d854091c7239c57b88e2928b16ec3034849909238224a0c7cd115111863e68461042d24fe26386c68337066c536408b8202022c06a48c78ae2210446348b3882627c427847698ed229523aec4670edd1bfe45384e30eb91b2e4bf88dc84630cc4118437d94a21bcc1be436b94aa1bcc459404b80960d941b586fe88f3326464b8ceb19da1af43658478927b16ec21a40038d7a000a3d6c7a10f5922d605f88b483ab075427b490788d2241a001c483042e295c00187cd02e924ee3618a588f7f192c3df81a0927329645114893845e224a380ca55197e1c02495c7830cc60b3a42bca570b961c5c01f83a4837f277c35d8857125a06fa484c3d7000617a2118c39304611dd620989f1075108c611886ac8ee30c143ba46a18ee216bc35084f681ff08dc48440ed81fe03b2456c40913560fd22f3c299084622b2272c5bb12e2055a06bc4b90bce023406b41c789ca138c0e346cf8d9e05d248ac8f3062a294228acde71c02153c1498559122a1452488c74b05bf0b7c70948918846090440640a794c6029c1f8480d853220323baca4f01e61dd40ba480994b624ac25a404d809a296a2a8c0fb101112362a8848d14a1104e2098a6090df025404887908b4f05b424585a68493092464b80af0dfa31c46378aaf1931089652780490449089e5278049044d12ee1848910879f0f3c52f426b84d62952249c4bb14bd0afe33d82be85a30b44249406794c2295c092871f00ce07ba3e3c2d10f8d16d62da8a50905f2c7c44847f98ff229423e2c0970f890e761ce8a5488b702d422d482793be20ba2e8c1110ba1036606c8a4e8e5b1cb452c43158462209a0e2c315038909a61348a6284bf08dc12f42a18542298a1d5c3ab14bd17762ee8a5e8a13142452f474194462962374c3af132917fe19d81a90dd10ea653183a907d513be3a08a56876f0edc53143a594ae0e942774247848617fa02cc24700b114de19c853683f31f740fc44df8fba137a2f4c5e91c0d18de43786368ccf199c3bc44eb803a00640d044378046007c0d042758d621152066c0cb019a1b5436e84ea805309fc014827482df05bc528434f869e10da181c3031c22384c23e8ddf0a3121460da83d690132024428493794c20d7c554835a8cff1a0433f86c6857b081c15e45e99c120b542f4442188420c7417b44158916145c20a4935828e29420a0ca510e061b7a09fc13f02820da2107c1ff041d24ae56d8368833f05d40a7819f04312496100823e818f031c52c4917922e2982491c61512432aac0c1491f860a0bd248ec97112de29440238a5a8c6f18dc3bc43bf94a21bec1df476d8eda05a2352c6a50861246e3f58a58923329840c7891784221e3248ace891cf21cc43af88ff919e385a459c8ff14a922b620489cf0ff521be43c84a10ef121466418a5314a231bc250886e909321244288a6e8e5f2984205872e911b0d3c4f883ea8f9311f46ef47c78926213a32ec08d0cba0ae2390c72114a91dd604580da8113022406d46c394ae1c64361411b81a2046c0bd421b8f921f1c10d46378a5a294c6428c8d115918a666486e119ca18a20ccc6370332294a019c88d0ee900be017803305d9124e07d852d191a21e4665849311662952081c10314a1244e238897f0c0d20361828506832729440c980411019244644683050bb1058e2d98162919334041c3426b89f609aa451ccd70df11b061dd85270fd607ea358c33d11950c3618686b08cd3228c36041a1992e32640d08a510942294c33488c8921f0d3c2058a5709c6240a486c8a7063e170a485c7af085e05b245dc8bb1d0d24262868393071117e631385f88f9318143e4821a920f296c4bf83ec920b) (ReplayFast.packedGroup 6 0x277c25c460b920e296a1e9c83f09fa19020acca5112fe0f4a0aac15502b20da2289c8f914a112a643e853c88e31a84370440d94ba12a4206816888d322540578e5f1bbe335c0d2845f0a0a1b8466f884f10fa121c6ca830b1b5237fc439854f1bce0a4c47f8dfb0ebe1cc4322874b05be384441583d70f3e11ca1f0c04b087d0f4e234891e8393337c3e94075944601d20d2c1c910f21ffc2d184a480eb25f44bd85a311d6298c52e87d117fe260c4758a6314ba1f444bd8c850e3a320c4bb8d0117fe225428185310f4e21f432887eb07a636346378c71008e193c3798879143228444ba8075016a145c28988ef14be16ec4c04075820e16c466b866719da106430588a10f9a19e4454823317d611c42e0860703ae0694307863500aa01d41f085ce9307072443c498193be1044465497b91d6298c52e87d117fe2254646897b12fa21e43ff864f18de12924becd0112ee32fc1e6497b92ee34044758a6314ba1f445ff8979197e0f324bcc895191a1ffc1ee8c71094925de4758a6314ba1f445ff8895197e02ba4b6c7b314bd25ae52887870e7e258e23484108f671d644ef87b30b7d2506296893d90922faa1e6c52f0799228e28186a10a621b844514233912a08ca400cdc51001204e6e288128a8b37142a247059b86204a034c70500d124ee3828dae8de31bc403449398de236ba3d4ccf70f51213e67b884e8493092466648578492333a005c249001502be0578ccc8d4302bc6674503815e002a246c48d0a051416246850488bf123466540fb81f6117a296c0fb0a5907260e4845e879f19ac35040cd860a0f3a064c0c90199022600a808886c30d84531429b802e0a6a2d3c65f10ad0b463c085a684d70b4413548d191a229523edc7db14bd141e1178506926b02044b1423d825208f237fc31f0dfd248e50f8a628ad3287c52c44bd89b612f2075c05f04ce03ac2b443ff87fe293a2e8c5d114ad1836043860c8f6f20f43b183c28f6b11bc3db87b5092524860678944923f2944379893c91d7296450f43cd8a620f32451c87d0f4d0f361e687a6912b072429643d394ba34041c3889514b202bc12486fd0a5a321463881c901f62ffc5f583d314c6288c3e8465194ae3354241866688c31af4275865108c122560058531197e3332432c21505e1214652c88498e32031a3b2c8f312690f0638b83c08e432954266872089f713ec3b244d189a22942421c2410f85206e52982670262248a401c8a710ca0c2411b82f08ecb1d9445147f3846e0d32259c4b314b51fc63c088ea87b3294c1d6812d07b2078c02e89208fb7277c40d477b88521dec18682f684ab081c3ac8254876f298c3ed89f1076d15462a88a628f8b11cc37c879f12810b7e6ef851b05bd022652785ab01111e4e245871d0b9d12f626586b9108212f2321c4e312750dbe7408e8312660dbc64b8c9909d61efc4228a510c86193c52947798baa17623b7c71914ad1d063f88a628e6b0ce453047139186295420887ab06d5143e4018da10a1d141e184850687b3294c02e83ad07b11c0653082130f191b4e52c83d311e6294a342c7ab14b119ce4e780a68c8b397c73187eb0da50e2611b842307110ffe34283fe8c571e0c3968a54886b29444bf84690869183604b80dc843329444b88218830324840c045f794b21bd452a455186620a7229ecda114ba01a42a088370de1110e52a86f514b1107e3b78a5a88370c2411787c2880b297418f879287bb294c64184a112e50f36314887c874f0c342f043618b1a0b3a1a8ca57074a1c6c1a84359833a1eba176c5510a0908f609883a707c9076642885e8835f21247034145860a2402034c53d1b4236b2018ca5500622ffc0e4877906b2076444a8c710f060d840188bff03921de41ac889514b207646388a51028a2fac3398443190629741238a5d00622ffc0e487790bea235c00a861d00622ffc0e4877911ae31c41ac82ed14b222540a28beb0ce6110c6418a5d047a340442781af00d21e34380436194ae211c3cf87cd0e5a22a44b6423d80622ffc0e487790546235a0d7c70914c1051638e80c681e3172c47e4061997e18a2018ca6100622972025c0fb088500c63c18a5500621de432281f680633404427803114a21c04306823d0e8202b452a878300621914680884f0e0232fc66481af03560d6411e806105da31c452887d1063e187452d83cd063e06ac2058061028a01741d681e3080a1634078841b083e084c0258360879b320c22183cd0c3618ac2fb871314be0f7415384a313be0ee2389c45908491836529805d075a04b40f189208bef0a6448f423d94aa1e0c5278be901f61de41ac872d112900c652a803101f62fac3c1823d14ae296428086f514ba0734133871d14a60174121c12d12b108f601880fb17d61e0c11e8a590a02259211ec03101f62fac37a8a5880771bd426689df0f8900c63bc8359112a31c401d8c8308860f345288939006208f41218a5c847b235c11e8a5c806329542fa85f7084a129c315861b0c1a0a641538a5f00620c7c52e403185e20c3452e803114b6277c1dc460d8fe629722fbc783054610942fb872d149d17de22c831f14b917d6007801711ad00ee3bc803b1a021c0442744058c3a091c421403b8ef20d6444a878314aa1cb45288a4f0e8206a40d584250076187452e403b835200ec1a58459063e))) (q (ReplayFast.packedGroup 6 0x323443c8471114621f42a083b3144638741938be9089e11a4243830b00a6362c6ca8da910e614547408e830ca61cdc499819708020bec3fe86c70cfe0b2446f820703e9014e52b81e103ca0fe41fd829914ba0eb4096840b119a0a140e785930f4a0d1c1cb84ac801300242668d8d14b60a0c3318ebd0dea046c3d48a611ce229746d0848f045e37cc23e825d1bba288c70e818506620ce419d8e911cbe277c263805317fe024c5ff88951c3a363452d8ebd14ae04b4205805f11c20a9468080a70a8e170c12981e503c205f46428c8d0f4e0dec74083670dae01e417e84c10141094e44a8e1d1b1a296c01c86cd0ffa20541bd89970f4d024e6808093054a094a049cbff112a38742a385c30e7602844cb8092830b295c141800904ba288c70e8ddd14c2296c52e83ad08fa37cc2478da1099a36343318ebd0cc2197c37a811b0f52102c66b8e7106420cbc1f589170e0224541528e91030a1bd447083d114a106162ab80031cbe34042638053030a2ffc44a85030a660e1c2a083b30a920a4c12985ff092232fc057866710fa1ee41858dff1c2a1d7c39883190bda1d2c3298e111bf6379c32d849719be33240d287a718e2265c4b886070a52027c1944253912a017c52e8df3045e123c6d0816904a602cc16e80a1132e09f43d38289108a0dea0c6c0390319131e330865f0dea29441e8c9710b761b7c23285130db60c06208859e84bb288c52d8a5d14c203e414c822f0506198c37a811b14ae1ea420583a906760c041e880a707f20fec00482b708120cf41d684cd025a017c45c81cf0a8e099412e86f514a211d42dd84c70b321072260c8f9120111d652889710b7613942b6400994c21bd408d8a570f520a0c3318a5f197e14bc14c80a707f20fec20583a906760ce41d88e911cbe377c6c68a5b1d7a04b466b8e7100be29746d08009075a123c5ff88951be602bc2988d01070e15041d98a231c3a0c9c0e7899704220d1c3d38e8108e233241bd887d19be381c70487b9109a0c2c00184750a290a0e37a811b039909e6260842c81271b5c3d3837a80a7295c096840b03c6005427680930f96015c01c8053031e238408c400994ba08bc1d68a57025a102c0f184ed063e002438f803900a622dc13c41cf94ba08bc29a82ab03e20c74141828705120a142c981cb0072073c0ba48cd94ba08bc14288cc9327017c0988619030d24fe45e884e90ff21fc1d348d18a1e379a307cc8d0f4d065e04a893e830b017c3078197030911a666b84688f77117c30b87ce8a8f229c2a382f708b21eea1bdc471114621f41bd47a98f0607323b7c24309061f4a3b2c60f0939090e3e782428c3f298c198842304190b4e66f82d28237046c36c455f93221e941fa455381320cb213dc24104f50e166ef830a868721cc409411b94ba046c30f826700be298438c8a5703020de215ec8e308120af2193c5ab11dd046e08d8a63143d046e3f587190c3e295c133805f14ba046c0c08a608237046c52f86f511a22942121ccd719be26643d4411b8c3e297452b826700be046c0c08a608237287c52d8a5d091e363440c822f04460a6470e811b1d221bd45288c6f0aa61b7c53085bb1b42187c642800b0abe225464687a710ae14c4238853b0a822974680887d0f721ec452b8df304ce1bd402f8243025a102c46880250d9a063c193432386860f5a004c407064600221bbc48713290b4e24b8461109d0b2e6ca87fe82371bd44a989430596051c1c28a51014616ec08d876514b9046e52f811b0edd028e051809f081d0b2e30f826700be1c6452b837714c1046e2f388e502ae046a0cdce071c12076416982cb033511a63e78992864f3af452f8da10abe1bd452b87fb0af20c9c65f852517d211a2324c7cf11790d0e32481ae814302841a1455f8abe2ffa0c0c12d075a06021bcca510b760de24cfc00110711ffe49d87fe933b335c66f8a570fa61ea42308999997e10fa28acddf0a2914e6050809f0a710d0e04f834292ab255423f4363926e320c5298bff149e2fa42bc844f06c5265e5278be90af208ca478cdf308fa37ec70a8e1111e123ae4758e62932b0c2c36488009327337c4274991880e100c53640938126295a4c6c7af083d0ba61748e1c931719446608628903f08bc40f49399b2a24e229cc6f50a7119be52886f30cdd1c8652a86630e41262618682f0930b2964331872c822f003c2c68116927f24fc527498388e6118422644519b2e11424c0c09f06d10d5e5308357159a0d6a4bec4231201199638c866492f723cc1238a509037141421f874310e919ce204867285030eb402e831f050113b6010802314ba08bc18f86ce89ab139c277881b09d90d8e3e78c99192e2ffc1b184d492f33a044988e8287130e4c1c447958f2a296c2478a5c817702ec52e49778d56151233ec0b10cf90f7607d83dd18e124de64189788fff2004355cda11b51185627d882a8b4721f43dc44d58f9e1aac22f440589ce185426a401594ba005c00a861d080911d624b865a809b11d402640fb81f621e43ff85a30095241e1178a5c8303060452948f9845e2972427ccbf14aa125c427848319ae10fa1f8c409139e0fc2475c74b12123842450cbff0af2113a3d3c8790c2e06922bac575149d1e7621f86170a090cce19982130d5119e653083a1126d191626c879c8c2325fc308464194be) (q (ReplayFast.packedGroup 6 0x1b5c126c9310af507161cc81c4846b37cc3ff8de71bfe23c4158420d854a0d2c11a858e83eb10fc3a1844e83a3381c70483d710a617442cb408b8116293a0b5c9e909a9040e0c787010b19028e051820d1ce2298452780a314b6040c511828717fe387403a8d8d17d614b40498e9114ba36842478247075a37cc23e816b14ae335c6808e5f143e3af40e8801302860cec48c8cbf053a115431b80af0c5233246ee887d19be0dec0fa81ea841b294437985bb12e217cc11241f59d06125c499800283a30c241a5811b041905be184834b098105ae081805f144629840518a5b14ba08bc23e8df3149e091c2478da101263a44023864f050e2ffc1848e1d13be01d46c68beb0a5a120c32b8719143e3af40b78013028604a419d81190b3632fc057816b075a0a6415583a9014e07d420387a5132505ae6ee816b18e203ec66481d1123218a40828d01091a21f424b81ea83a32fac07d8cc90a5a02bc66a865103a222f421f87d3063505be5308a5d045e138c38c8657075a091c02383090696205417b8901016a0bf42d488a70e12084c0ef86f307d6081c0f881c101ea09341ad88810fda05ba18dc8d503d505ae32b86f3088205ac17e860883a32fac52784a5055e32140e888a8850f1f4452e422594a21bcc2dd89710eca08943c34239886e22a2116cbeb0096293c21f87c4844b02644aa82248207040c52e411b86720cec260409387460cc4049410394c2297c0518a5b01f20eb45278311144622e43e888ef045e0a6439d88a706360c7405a85a90252046c1cd8971123a095c5288265050e050c0e283550206264208dca6102520a641d6805f02360264245891f0286061c3d28a1f014d046e5308299075a046c14e8a1e823704a40ce805f14ae195c38c84e312ca1dd4379822d047229441bf86190286046c053435d813e02943e8831f015a06142598351848a128a051c0a314c10cbe3dd8cde85fb195c22d42c990de1e52129c6f312fe25120c2c0a51301028e05182c90eb2277c0c2896f149e232c39f85d5092216cc52882fd067616a452e82470696288c26f85e1074e1ebc12942fd94ae04b42cd8a5d14ae091c1068a1e8147061452b840b067a23041f5829105920c8428488c511861d6452780a314ba0a8c15288e113be295c096840b048e07bc1a584b10fda1a8c2428838859306145278a5d14be0b2419c833b064e288a17dc6a30b2d0b2652b840b0752287a148c33d11820ea210ec435082213140e7883d04390a0e52786570de6116c3ac896f144617841d38309045612d42fd82450d3e12fc22c41eb9b2a15041d987b9132a15246ff81ea84570c243ac89df12de1ebc20f8099065a12ec115882684bb294437984350e2508ae088892f12521adc3ac89df0cae1744388871b08720f145088350839f13143ee86e4830b073c0c288c511860cf45278a1f14ba0eb412e822a81471d644ef896f14a21bcc05187f912d60d24262864084bb0a64153850905460a943ac89df0cae1c6426f88390f021ebc0bf87e702b20d2c470812909621fb4351845506ba0d5c2e884130c9908ae46288c3067a0fac167888d1446195c38c84e309be20e43c0895b0bb603d43d780990fce1aec35a834902f608ac3ac89df12de097432b829911de16a422d83eb0d0e03d212ec8dd1432249c0ad84390f3508ae11586b50d761d644ef865712de116c3438689143223743ed8927087108ae2f083a70612107a0e7c185149e287c32b8a5f05320c1452e81cf14a21bcc22d88190bc1073e3278da114ba2fac2968a5f197e02bc241833d053a335433385030a660ea414c87751bbe39c446288c31d7a397c32b8a4f0e32138c0fa878112b6176c07a86190f2a321464688791992337c3e982d70a7a0ecc5118e1d039e23bc748845b015a340437986f70f7a31c4243804b061610fc23986c50a2a3a047418749143223644404185949e287c0c289df10b625bc3ac85d5119612442d9873f14a22974123822b054a0a8c1a5818f11c21672115ca5d09be1ebc511896f039e257c310815d14321ba44cd8449045607d42d485e1074e094e18480cd0aa6107a0fac4e3059e223436141cf875a0cc41a98147048209ec1f5888d0c8611641c88403080e264c18d8194830b288c5278a5f030a02b44778a5c830b293c50f8a5f0cae0a64339817d030a3a442718719144638745088a190c9e2fac2968503197e02bc2988ddf1d7a397c4b78bff14ba23bc05a85a908b634041f58775053a1bcc07a895b0d86176c66a865118e21a1c30c887d01f6055c3958c8505ae14f466487910d1e1be41d987bd1ce2227c6cb86c50c0a1ffc3a48514830b138c5118299014e0e8c1988353028e0fac3ba84070d8629744c9824105561e920beca510de616ec068847482371e940c34093828e0e2203cc57b0ad5014e19784db01e90026280800902361f52004c501001201e43d9800914c2295c37a811b0f520a0c52e8079111614e41bc896f0cc6024c19886610cbe1ebc19e895f0c42017c0c089df0eb2175419d83390532288c053832700a616f41614093853a1eca03ccda114ba0a0c330865f00121ebc3318ebd0dea046c52b87a914c2102c738805f14be377c14c83b10752029c72f8e91067a0ce419d840907f60fe44b7837912be193c3108c8507b206045ff81e503c215e444a8d010522) (ReplayFast.packedGroup 6 0x1dcc320422b80c20c1438c82410532161417b80b5109200d410a42298482109c20d80ad063e17ac4218a5b076a0c5c52f89df0fbe1d644b7895712a61de2060c0c10bfa1262112c5b90ba223720b2c09511e905860b2816101a9083602e8a5703c629841068a57025a0cda106c91914ae29840e8812d08160eb40a181a903190746530818f0e0205a20e7c2bd11c9072652b8cd5090607220e2c05b030106e60058531197e09220cdc74912f2087c143413391061d244bc860508721bb409941979d023a0c3298371115101162968c8d008a113c3dd82d28327293c2808091032d06463558812803f008400f8019149e02b43b84187882223ea0a3c147089905de3c0896482b71e040f3415399be117c11c87ce828f02940908870824f33b43068cea8243008c01080ba820702140438794814b025404b87948147006400d80ba813f297c1a481ce813b14ac1db4035806a01865318a1e808b22ac07d403594ba00d452886f30b7625c43c380990be6028c3c18a4f008a06ac0d48a230c3a08940308a5112e21bcc2dd85f313be1c4c068861114c21a8c1d6827480c3297c14c81450e6a1c02022ca5d149e00d45288787013225c437985bb093a17cc051878314ae288c17e88ef14be277c02284df08221844090834914be277c2dd84df0822184452b86f309ee0e740a9815b00c21f7c19683cf0505018620886f312160f3c1e5404594a21bcc4b885bb0be6089201ac0a3149e298452e8247006a06ac081403580be028c5118a6114ba0eb46d08e1d1ce21e0c5f5852d0a06293c52b8cd5090614cc38c803514b6362c4b784e3008a297c6ef829911de02d405685a91a020bf45ff83870de61bb437b8df318e200c407d8d9502ee24ec6d487ff0de237fc4bb854f1432287c0b58ebd10e632fc6f388ff1bf61d7c18780511d2209044a98e5f08b21cc44538e790cca15ac2b082871d121b042298e851cea398c3a58e1103a20f5c1a7895a80a3377c6ca87ff12762fac29685030a660e1c37889771bfe153c6d488731bce23fc3af830f149e0c640f5874b1c0e382416f8205109a0144415404594ae017c0518a2309c600d452d896f1b161c645f5852d0a063354241853314c229741d68da11c3a193c3c18a4f13be1d6426f847d143e3af402285a91a020bf41c381df0de61bb437b8c71006203ec6ca8177127636a437889771be6152465f8a1902d621cc3828dff1c2a1d7c187814709063a4418c874b1c2237ec6f4882b08e610fc0258c850c42122c32c8184808b028c51184df006a296c3ac8a57149e29743278beb0a5a23bc02285e1074e018452d875913be00c4417873e80c301840bb80fb10f231c4646882f190a196411540618146288c01a8a5b0eb2293c52e88ef008a0e9c4b7809f014a377452b8a1f1d7a11f42718d8b0e322fac296850319aa120c2998a61075a368470e8e710f06365416580611b520cc41208df31cbe11646ff8e150ebe232439886f11cf20ecc744854b0526158436084531d0a39d4731874b1c2237ec6f388730d4e0272030ca2314ba01141d3803509be296c3ac89df00c231c42dd882f1195018665f8a2308fa293c52e88ef1bba00d46c582cb17d614b42818cd514ae120c29980fb0d42018429d86f10766152c7488d9514c201141d3818709be296c3ac896f14ae1c6452e80a30f06293c2aa8015024e0d744b283ed096a1bcc37b8a190132089c10d847f074a0b3430c8228830f2ffc50f8ebd1b4238746808df3046a07ac362828b10be01420c2c4110859051e0a3895312ae216c4658193030a1fbc34383a50fc213520b5ca571b6e0b8c10d816a82ef1a8403081b8814b277c32986d706921d8204fc0a5013e11da04ec28b007e0e9407a85e280a311cc4388504808b028c3c1805f1446295c01a84df149e29744778ddd143e3af423e8a5b0eb2138c4b78d8b17d614b42818cd5090614cc1238a61075a368470e82a505460a9c1ea83e3069637cc470819d00a2340465f87af00de0d541c380af005a1944485887d01320274245841f06d225940c38a1114320c5c10d81df0de61bb40a78405006201144f4816505c609ec74881ea82e31d8c0bd80638ba2209a01aca5714c2297451180a317d614b4527805f00ea011c3e8822f0336017c5118a6114ba0eb40498e91045e293c023807514ae1c641238da10c9e028c5f5852d09be11f450f8ebd00c600d42d482fd142228640ef86f318e203ec3508061037208346ee8299038a03e445c81450556238418e804f02e205dc1cb819080c711f44ef8a5709c6293c3e88bff1be608bc24783091c3a1e0c5f5852d11de0d3440f85e11bba06740318051114e0a9c1ea8d01197e01bc1aa80af005a19443be883510fa20f4438823310f217d40f58d8d121602744b2877303be18242ca419b94be377c14c88ef038a03e445c8145197e02d401a8d0105fa2384453831d009e02bc5088a19143e077c379866502e205dc3288ebd072e066c43e820c832306442af420d94c229746f9848f1b42150401884870f62152405a84e301263a4411787d10e32387473881eb061636346ff8e150ebe0c3c18d803514ba08bc02382a3041a0b74470804f04fa09440b8431b88b2229c332856b050e17b472f8730856334045f5852d191a21e4527884708d21f343cf88a9089d0a1e7408e830e92))))) (q (q (q (ReplayFast.packedGroup 6 0x387452b8719048a287c75e86570eb225bc6c5847d13be018c2ec87951a0232fc1228a570cae25bc4ef8e9112be36840f587bd1992031c37985bb0c22082c27b815d0d7610e2046ca5d045e123c03a8a61075a032c1238beb0a5a014423e803d00c23a4435f8a1f1446106c75e8e1d17fe37cc26f8da101920a0c205812d031203cc6ee8d0103de01bc1aa816f06c2163465f802d033a050c2ff87df0c6e046405786291992124443e808d19ae337c06d82dd0d9e06c435e80d9092e36340f540db811a032c01e8a2314ba091c06480610d7e06240b7814314c217fc2488beb01e6106c5ff812d075a102c037858d0c6e014450f83610fbe397c0ce8355005a07bc68082831bba368426f822f1be6387475e8047091e0c24296847d1ce23a4444982ff05e2229c13882650c8a06340f080d91b1a095c1bd83990e6d03664ef896f0eb21ebc48581cf0212145c3f4408d807a018406580c91a022fac2968a61144629741238a1f0d7e32fc05780f3031205bc20d8bff025a0eb4205806f0286163431b862910fa046408285ff0922332402883610fbe397c1aa802d00ea123c01a8da10a820a0c6ee83b3045e37cc70e8ebd14322844023830908fa277c7388e910906195c38c84e301b202d417e82dd100a173c0ef86f30d9e227c6388101091a035424b808d06ee13a46ff86050e9221aa06cc2f110ca229c36a86a51059032603a8a5d091e1afc01e8a1f144600d46d08541045e01846f9841b1c3a3af450c8a1117d614b4028847d1ce23a4452b8719045637741d980c9016a0bf468085cf0de6031c3508651197e397c43e8cc90f7a0ddc6ff819b10d5032652e86bf14ae00d401e8a23045e018420d87190456377432b8a1f1b42014426f8df317fe387475e8a191422123c03a83090196091c5f5852d08fa277c530864f1d22178444982ff069a0bc443287df033a04a419d88a70a2e1b543c08cbf0192057c2088d010cea1edc05787910afe05ec328823301b2036c2c1858110fa21e40ed81dd011a33243bf87bd037a07ac4c88a6d1b1a07bc1b6885a823b3af47388df31bfe397c43540f386720cec0b740898766152a028c0511445007e00f8305029e03cc08e808902d1014652e80508313298419c870080a329841d680cb1c3a00f40308a5f05320c1474886bf1422287c50c82830bc23af452b8cd5015a340417e84830cae25045ff86f30dda1bd43688da109c637cc63880c7006a08ac350822f0ca2296c6c5887d197e33243de805102d736d4131816a818f31c40fb80fb0e2e031a0bec93d0095031e0638bea82bf138c2b3411d828604a40c440cb80c210945118e1d14c20af401e806104aa04746ee828b08fa277c52e83ad1ce229444b886f30b7617cc63786fd1d22284450f8a191d7a08746f980cb067a230c4628455122e097452d8d8d00ea1f445ff84df0f02069436d86a10dc22fac72f81cf0f7e21c422f82af133a1bc41d982511a021b6423485cf05960a1c31d40cb8516287c0be87df1432284453082bd00c2095408e89df14ba0eb452889710a261bcc2dd85f3059a08a40ea86dd0db2173c06585a908aa10ac23a815f0499032e36c86dd14b608bc1848a510de60bc445380cb08e9075652e806114a225c437985bb0be629841d6828b023a0af40be87df0452296c1178309059a0a8c10e812d081609544ef827505e202cc05a858d039a099c373803903aa1b3a12eca510b76097213aca510de6229c13d84748453277c2dd82750a1208a2166c9df14c20eb42dd80ad0fa2296c11a827504531a8c308417d80c2298415e840b0516277c52e8a510b7608a42f0830914b61ac431c825d02f9087608e828b13be297452889710de616ec2f98165043a11d215eca230516295c08e8a5d043a294437989710b7617cc4ef8a5702ca11d210eca510de6195c22d878700c2230c462821d14b60c243e8822f05e2138c38c8839114e1a4210ec9df14a225c437985bb0be60872145c06114be109408ec06114ba047452b82838532287c51188ef0453298405985a90e020d8208ec06114ba2944379865708b6288c4774117861a0c2430540d187ae191c191403d807a108c030403d80c200f41988a60807b00f4068822914c20e8c4b78a5d12f601841ba84550e0200b450f80610b1a0c8412a875909be277c14e861f0a12067408b87af12161ca428b84630d4503460308a610452297c14c80d114ba091c3808361143d034601e80d114a21d6426f89df0de616ec21a897f0822237a068ca5f007a08a40308a61076229444bf85bb0de6179c21880d109a217cc08e88bf14c20e8c2dd85e708aa1c54365403d94b600f448a8a5c84f7132c26c869d01c6159a0e7c7571266237201eca5b007a0c5452e403d80c208a452f85e7053229442dd86f314b60c2453083a3081624ac22a89710cba17cc06886a3039e297407b803d0b1a0a4212ac009006909462f980d10b6a05ea11ac841099614243ed87df074d08ae18282990b0a0bdc05a82148453288c2138a5714ba08ac52f89df04a2295c2138a2314c22974114822b14be23cc528825509be277c38c84e30482195c049894314b6255c4a9851112da17542d98035046a02d428b8781065a242c28484bb0ec60bc40bd88a70182159a128ca6311820eda11aca5f14ae138c10a84590fbe2594343868d09ce) (q (ReplayFast.packedGroup 6 0x146c4884245919e053a11acdf3028505e605b80b9031d044e0898178844b297c4208224846718bc2db89128457296c44588c3118a05b43d7875c8453293c2bc8bff17d2332400a8362844b1324214421f84821ab20cccbe917fe07ac3ce401b8e86014200cc01900361b3a091c1230332060a10ec0af0251082e26c839e82cb226c0b241f78c2a14620eacc8303aa294a0edcbe903b6293a0f5cbe91142293a0f3c5010e3a17dc1c141dd8242029442c41db97fe15e4176409d939a02720eaca5118de12841f041d38aba39c20e7c52d07b9072642b86e0837b087c0bd417182e203ea03cc4d700f106ee748844a83231cf4430417d93be1d640be418d91860b820b7c45302dd06262d681bd0b0d060672f862c82fb294439f89630dbd05be08c816e82ef1d7c01e8602823f2984096840b08aa01bc08f41699be639c46fd814f0ebe16842ae81691ce229847448e8b1d023a0c3298e7506e223aa0b8c61712e505a608d816882df04040fd416b9bf6040c4304015834a185c00a416983f6112c080415b9cc6056a0b2ce110375057e28f8e8682bb1cc42ad415b8e6239ea0a7ce011c2d050e6ff854c826737fc70b41298a0614c2005c00b0a610476297853082373af42b141199d7a0eea080cebd0a4d03d611a8a5e81e70ac452b40df8de6248206dc08502c9036641d83d281af004c33e40cb82fa2962064ca1f14b1031e0c08a52818b08bc14040c180220a6a046ca2314b1018e1998a6080a300d4246403d86ee297201ac0fb08bd005611988788013236c17a400380c21094511803d00c2014426f808d006a298400a80cb1092140452e806314b601d46d0848f0a82091c1068bff112a36340c4858d19ae002468086f508fa277c738864f1d223874079816f1be6245c19081430bfe397c65f8491015e1c8475e829d1bba155c1d980030cce21f43dc81eb0616125c6ff8cdf10d6332432988790fca323438e8c84811b288c03080cb14ba091c01a8015109208342808051031216340468a5b0012133437a89df14c205bc07981430bfe1e341908491005a0ae421787ab03ce148c36c85ce8137046c17788ed059d023601a801500c225b452e8282806b00544248a56802b018450f842500a2023452d84df00c600d4065806114c2005452e82470312163402884df011a296c1d680b10b5216ac470878d08aa0a74190819d0bfe00b4284849101b1018e3c787af082216cc2884035811a296c02880610196297400a8a2311de08d412381890b1a1d644b78a61075a277c01a830d0b92007c19e84550642042425d4035811a296c02880610196297400a8a2309be06241238a6111de08d42f087df054a0d2c0c788e1033a1cbc2ff878d092200b406c401f8baa0b0a00ac061084a00540468a5b00a2137c0318a5d13be00d4064801f0f1e1ebc20885b31195007e52d8a23152e0c1411a830d14ae138c38c84df0cae1d644b789df00c2107c2e484b5003e2c5c3ec87c10852229c10a8691018a026c0b181ed086623a200fca5709c61c643ac896f0976256c3ac896f087a12ec410882303da1a44485401580c2109400a8a570e32023452d80511446137c03180cb14ba091c030803504560304031803d00c229740468a5b00a2288c6f98a570e3200d41158ddd1c3a287c75e8beb0a5a140c2418cd50a66195c6c5847d1d2202d468082fd100a08541c386f30dda1bdc6d088a508b2031c3ef86a10a12194465f887d19921ef40f5801f0f29030617780d714ae138c38c8a5b1446137c32b896f00c20bc4177823510ca229c3ef834b0a2e057c0ce8839082203040b8890a81af0d641a5401f85c627a44ad401580c203245648a5d00ba0c7c0318a570cae01440468a5b0eb225bc53083ad0196091c4ef82f50fae21dc3c5845704fa005425a886d07fa06d4312801e8193297418f80ad00c6295c32b8051011a296c3ac896f0196091c4ef8a6100c2203425180c9144611643e080d706960fa4436819d098a1eba06bc0ad063e296c251880d0eb20eb412389df08b21f041a583e9033a03340da86750986077c10880de819302b418f8a5b094620343ac896f03a60bc43ef878b10da0afc2ec401f94b61d644b789df0b92115c064801f057e1e62064c2bf0bb1018e52e8245007a014452b8a1f1d7a2fac2968503090633542998657011a296c6c58a61075a11f406580611d22288c38c84e31c3a109401a8063015a02d468082fd100a0e1c37986ed0dee28646d0889f1be632fc06380af199218a40e487bd0de21ee46ca89771b5203240b581eb10e637740c8880f02660472064ca5714b61d644b789df0b9212d410d84e713d220a4537822508ae1a0c0bd406380c2023452d8a57048a0144212875912de032c52e824700c6296c5118245061a0c1416d82350b92295c38c865714b61d644b789df044a0b0c0bd83491186231434d84290d1a05da031c063009221b4444824514b625bc24c84e30e32288c26f865714c20eb403080350bc21f7c152834b031e067409480c9005a0d5407a821b14310326217815b1215018e01e808d14b6014451184df048a2fac296850314ae120c66a85330cae1d646c58a5d0196091c4ef80610d7e286447785e1046a1f7c1a58df3033a32fc05786510a76340443e8063118610440bb87810fce077c30482a901ad018e6ee8a5b1446) (ReplayFast.packedGroup 6 0x2ffc5f48cd7149e15e452880450a5a005435086e110fa29641bc8d8d1272228c03489710dea16ec2f9849d050231bc0648501058a02bc52e8da1091e19541a18cbf021e260c2128a11143203440ed816914be13344ef8817083a0cb42ab80dc818b0a5c52785010dea0e0c53080af053222e448680c482d302bc2478e1d14c20a5c15c8a57081639c414c829107e237cc13c8ddf030104f61a18183048a1d7c2d0825b046637ec1498559049a07ec09e8e8502d218b2166ca6114ae294c096840b038a1b342f04025804a2562162ca5914450b0e00a832e858300fc0bd85c50d65019e2088066857f3a1414542bd9be608ca033c74700cd098e149855904c50ae6527885114a90606128830b0c061d7c187886910c237ec3a6889d0aba046c0c081fa856721840a742b18b42096a0c0c101030206ea014ce81068a00a2154c72d149d09ae301826382361d7c0fd85a104b604020a7cdfb029e1d7c2d081d3023607ec080825b03761ff4131862c84b309ac27d8d9704b10a7e3f58a5881af003406b41718a5a05c40e7429b926e225430741199d1604620ddce8b03750a2e745845284f73a2408c425b9d1206ea129ce651ce909466cb893a827b3a4409e411b9d22046a126ce91088d050e3d88142846715140a1420d8766050a100c7b10a91078e2a2854883b71ec42a541a78a8a152a01ac0350fc5067e3e787e28333143c409418390e637a2090c1210af905e61758a5c82df0c2426041239036094a08ac24d14c5027604e8a62802f004400b8200821f06640ed40e98df608ca072c79d05d903163398474809b29740268297015e2964062831f1172288a070c50d0461031614b8424809b29540268851149d02e614f84f4816f39c47328e751d1622ec0b7406784a205b2026ca59009a297202bca5114be25c44ef828a809b293c02b829714c2295c52f80af009a0eb40f1805d018a29540338a550fd6015c5308297063e02bc1178a4f14be133452886fb14ae25c414089df0b7603a413d870706921a4c25b87ab01c20262033ca57025a060c2668a510df6102c4b885bb01d2144c01c8123033d013602b8a53149e0efc0728a51063e02bc11786fb14be0a5c5308a5708162954266896d13be03a43838a230dbe0d240708825009a12e43bb8557016e02e4103817b031e096c0d88067064903a63c1844081cb0a5c21240998ea2190202bc297015e026402b820c8133298452b83d9149e18ac52b81a714c202bc511831f14aa08bc5088a1907b2298414b8a5f14ae0384527840b01320c4c40885e501720d2c09580e501d1038619081790f81026652786f514be133407089df07ee0fa441f883b0ea21bac2678373100e04542dc84fd0db21a1420e8099021e13ca0f3c231060e0d4a0d3ca4f14ae29840f383d88347325c64c81a3034d0a5e0308a5882430484162427b8e0609ea145ca5f099a08841598328850f368401e4283891608220faccd714ae127c0ba81f508e50a06528870308c9005600a81ce84f718cc235894484f3293c26685bb09ca13e42c8427594ae33542418542815f02bc52e426d84ce14043d4425394a63214129426385aa1d320e2ca5314c207140e840af94b2098c5278a550dea02bc3c1861284c7296452a8a5b149e0de40578a55149e2964131885114ae1bd43c18501039a099c53081a90356294c063805b03a1098e52c806084a7193c1f042518b960ef2057c0af00c2296211ac98d14b500a652e8e810dae21141a3890d005108a614b823e8243048441541dd8a5a03ec35080350fc621f4165830b03ba1f1a0c9ccd717d203ec5278bff058200d41284173806a337a0b4c74d0f92091a057ca5b149e29544b6816914b2109414c80af025e05ca057ca5b149e29544b6829902d229642128173015e0cc4530412f949e25b4530833d053216e437a84250ce61e144b7812f0d3210c449a865f0f561ebc2854173943e09b42048a61053a064a057ca4f14b2140452e8e9114aa05a42dc833d14b614446ef896f14b228645088a53149e25b414c86f5084a298433987850d3219dc494892f1a02195c3d5817314ae335c23380af110e15dc1ff41938cf6295a0b4ca59143e05a2055ca4f03261c740554169845205a452d8a4f14aa25b414c842506a62982114ca57149e214452a416984f60a6413a8a59143e10940b4833d0b9905a652e8a61149e295452c827504f6140414c8a1f084a0a7419d83390ce608a452d896f1432284452786f503261c7413c887f094e05a4396422994a62954212827b053219cc13a8a59143e0a7419c833b149e140452d896f1432284474886f50af2064c13c888b15b6221c43f8ddf1a02214466b80af094e1cb438e81698cbe19842e087af04c502be5278a5514b629641bc864f17d214b450f8425197e087405782990ce6397c5118e1d143228446c58c8507b205c45ff81eb045218a445e853b0ede1bc41d9893f1b2a0b2c11a8199052605a46f38899089a11cc6388ceb19da106412984e507be037213cca5b12de293c23682c302f6165c4a58157124e24b42d982790ae909ee5278a5b12da295213aca5514ae2144527415588f211ca09fc155027e0f2a131ca5b0b2e05ec3aa8960803f02f400f425d94ae136c35c84ee84ab293c28085748243048442c425199be0982126c18f053905a672f8168848f))) (q (ReplayFast.packedGroup 6 0x54e66b8152837b296450f40d7811a297452d856914be298448d8a6301f208bc18885e101ae1cec05981a9022906ae48d82ee834f1fd4529402f90d200bc41b8860833f1a4411a419594a6196406641659cbe36347388a6119ae368432a88611bf614fc2d0855d023607ec080825b0376065c316844d02c9015e294805681b716ec37980da80a7297c35c80530bb9051e5ff8cd710c2051c46841938af606f20b9c7450be606c43f78a6103de19e409288f680a3066c10586d68037125c00d8051092d05564308246825b335c0918a571906294c0aa87c480a303740968050803337740c08e090526377401e8a5f10d2060443080191c0d05ae09e817a817b296c05e84928267377416586551bba297c301813302d60f9a09eca5108de18cc2f8813d14a105a623780de82a7025c1304141833e00d421b861b115104b643788748247320c25282ed10de048a04bc12d0c36212a014c2cb0c061d7c2d0855d023607ec080825b03760dbc316874d087e00a2043c0970122021c39282c0827b11bc255404589f6011202ec05d04ed04de3d088dc81cb113c072412f97fe12945f5822d0c9611840728472825b2ffc0d2815281cb2ffc21f823901c900a6239802880170924005412990ae002a08fc17110ad03ae14d885681bb192442740d18c06091423e80d081b3060c1228dfb0605026604c8a5e818f32fc10e40c59b420152049c20909161d6a02dc2b71bbd01361ed8a52805f1144468402588d2219a00ac015052e108c00a82b914c2013452c8a57005e29542b488190aa2009452e404d805e298400a8a5514b20ec4154402f852e00542118a4f009a0ae452c8a61052e00541988a5f015e297448a8a5314ae102c049862b09e2102416782a703ce155c52a8a5114be1c0c2dd802f0282015c10c84d90ae2231c44788850a4204dc31a83f300b60e7a049c09314a2005452f8a4f0da62972049ca55015e298400a82970126294c4c28a4e81430d2431f80d8808b1d34014c45111a237ea00cc85d029d005652a801905722fa42968a4f009a15e45ff80150d421b840948e71015e29746d0848f008a00a452f8ddd12da11f46c6853b0a82023470e8a590e3a140437a83830b82340443e87b90616076c05080af091e3774527896d1b1a2fa4296804d0af22ffc00a86a105721b84680887d0f720c2c52f847d1be6180a050c75f018a0c3c2ac811b03f60404050825a818b02bc52e822f009a29845278e811d06194c36b884512661f9448682890ed502ae29680150d421b8466b82af02e6090c23c87d28143397c2d0405b914a29ba017ca5112e21e5a014c045015e2974117848f1b42295400c8a61052e0ae452b840b17d214b4527804d0af22ffc00a86a10dc2335c7388299011a387452c871d0a02016c37a87a90b820e0c148829d0a6a0fc472f8029197e24346808df30bbe1cb443e88a31422286429e802f00aa36344b7812f0b2e02ac4938157125a1a0412a405b949e0a5c00c8a5d011a2964280871d14aa298415c8a5708162944381862b018a0e0c14840558f7219541a1814300720a4c6ef855908fa09aa017c0190572293c0268579032600bc24b4045943e296201cc861057a09141314019949e0ae452b829714b2295437a80190f0606a40d5826d0072006452a8a59058a009452e403994be13342208a51038a2972012c0af0572295c14b88ed149e294c37a826d035606a4530812d03a2109402d8025044500be63884e5042d00660178267149e296452a86f50a020e0c15c8be9009a2ffc527857914a6335c64281eb05863404022864f109e14b400a86a10dc221f46d08487015e2974247802f04ce228c03480c914b2295437a8501058a38747388a6100320ae452b8be9009a2ffc527857914a6335c64281eb05863404022864f109e14b400a86a10dc221f46d08487015e0b1452e822f14c20eb4247802f03ca078413388a300d2032452c8a550dea140470e812d052e102c7388299075222e405382ab1cbe32fc6f988a707f60fe439b8593032a0a141cb828d095a0d1c1b281f101d6159402a8573038e07d40ec81d710d2080409e816918e205e200cca5f1bba25b423e84cd061602246c6865510c222bc3af830f0072157408d81fb0202096c7408e830ca6006449980a10fc900e670e88d3113900660578a5d045e293c36b8845121a0062017ca61052e0ae452b840b14a604b401c81cb17d2293c026857917fe00542968d0111461a84370887d19ae32140f582c3008a193c42780690192296452a86f50a020b1470e80af14ba368424783ad018e121c02d8055023e0cec0c78e5f0d9a37cc06e89710b7600bc21240dd98e21134434834304660a4c2128a5314c2295c063805b069608bc2478e1d1ce20b34111832b1bba0aca068cddf10c100be5298a6114ae031c02d83ad025a102c0e5803900aa047c19d834b031e0cf411781c3005e0fc4166827111ca0cac3938356808b032452c8a4f14aa1bd415c8be9009a15e45ff80150a5a340445186a10dc221f428082c5190a294c66b8a5714a231bc14089710b76011424e85f300d2037413381cd1422286433080d1082232fc0878983149e140437a838306f2363449c8e1d1ce202bc52e8da1091e19541a181a7018a37746f9818081bb0a5c15c8a6114a6295c205812d039629546808c85009a) (q (ReplayFast.packedGroup 6 0x42c31881510692033c2fe840e838702740358a5111e6294c38b85b114a9062e4a687388223296414c8966813b297c14c8a5912cd01ae52c809d00d6259c15280e114c1027618a8a53046e0c2404687c309c6027414c81e114b1027652f81c303de062c058800d0222296420a809c83df08dc1c9850d0d5a29820e1c2a303c22962005ccbf14aa000c641800a820332fc52a800319060922000c0010029039e0088100810f004452e8a63084608dc1848a5903861c6452a8003011a195c529800d0bc20bdc1a080b5114e06f427186650b62021c52880e703de137c3ec8157059e29820f7c42314be298449280e0808700440214045802201120f5c9f114c5079e50f8a628053004401440198022006208cc011023106060088180816f004405b411b8022046a02ac01100a9053e008814e822b004408a41e5802215420f1c01106c1078650f8a6283bb004414e40a78022029a0edc01104d1076600882a083a300443fd41cb80220fba0e3c01107d5070600883f4828b0d4c00840599be611f442a401194b2287a007c00f0022092c0a2401380b20d2a006c015001a004c05887f2837b1d9c44640e597fe03920cfc07d033d06ae27187f10e8e17e20ccc49906a211da0cac7dd0fb205ce033807d02cb1ebc0b24169854e1f5c2f040f194ae020c07841658bae0b42088c309022101160f48e5f0c060b1c3af804514c1044644b86ee8217138c33486e3106501162d081d302360714080825b03760dbc0cb80450c59013608985d512920134088810b11b9055e52b84e302ae10541c0415794ae138c20a88fc825b1254311412190ee0e9a07fc1c106b5000e001801481bf0bdc2f288a71205036e186830514be296c3ac877881af03ec2ef884b1982012c0018c82803731c400d8a508007000c52c40438b42010a064c08f12fe05a204cce831d0224cc04c40a59056029409040c5892e32fc2ef409b800229640018194813325fc06f846f0dad025e4ba813c812721a41a188370331015e10086c903c5010e13d862d012500965298489017e173a000ca591246298452d8a5d00022b2415282a3053237cc04b804314ae015c0708ddd14be11f452c885117d62ffc50f8da10049015e000829914be296452d8003012e010c52b865714a61894046871d054e2b2452e822f0612294437983c708b6145c17888a714a2138c26f871d0f0e277c3ad85fd01b61edc0bd4043812e000414c8df305460a941538ac914b62974530804300ae03846ee8a5f08fa363452c8a5b00ea34040018bff126e320c42881c910fa1bc40f48a530e3a14042e08a191422133439680c9011a38747388a5d091e36843dc830b0c061d7c187809b14be194c0cd83490f2602643d5409b8ab2046c0e2810104b6397c2d0405780020a6402182a700ad010e52c8a1f14b600045648a6105460a9452e8beb0086038404b8bff0532297c23e8ddd1be63684012ca5914b601d452e848f0a8207a40018a53011a387464180eb126e39c45308d8d1a02397c149809b1cbe29640018a530942009432c80d6804b2964001808d1c3a296c03a8a5d091e15040f48293126e39c45308d8d190634040e4887d0f720c2c301875f0b42157408d81c50202096c0dd81970c5a113c012409b98e212940a0887d0f720c2c301875f0b42157408d81c50202096c0dd819706de18b43e388668087296404b8bff18de00046f982991bba297c23e8a510de62b244b885bb0be6026c52c8a510b7625c4000829914be277c3798a610816297419889530085026e4ef8d8d14b2296c03a8d010006294c64180eb126e12940a0887d0de207a452e848f1b421ee41858603011a38743af830f0ad212847388a611cbe16842ae811b038a040412d81970dae1f1c06d81648087296c117830911be055c4728207008605ca04bca5b00022b2452e808d0835024e15f81c680af29640018a530f0e29443798056808f29442dd89df044217cc1a4817b08760f0a00bcc7114b2000c641804b023e073c5288a531a0205042d181dc800329640238001002d011e5318a1e802f2974046809314ae296c117830905ea026c0de8e711cbe120c6808a590006294c66a8c71190621445f5804b17fe24dc04b84971b1a01d4075865110fa1bc470e848f0e2e138c48d8a111432178417b80b51be6229c34780510189000652d809314ae2974046822f06120bd404d8a51008e29640018a530726108c12b85e105ee09bc05a80b10166229c141834101fe000400b8a5f0cb220e206bc9df14b21c5c32b85b112e216ec0c687808137296432b86f308b606aa049ca590126298c50f40939ce2298452c800314a6072c52d808d0612387406b807519063404205809b1236287c0e88a5118e2241c17785e505ee02cc2d48bff114e24ac1f58361126e03ac3968031197e000452e801717d618a472f848f1b4237cc6ee887d0a8211f426f81e9012604b400c41d194ba296437983090006294c2f085a9125625a204dca6114b6023418480b503a2246c04d418793be061a0ebca5113be1e1c4b883010a25074652c8a1e8397072c52c800314c2023452d82370612035c211833108160bbc31c80b310160d844a6800114ba018c09884af0f4620e20e5ca631015071e08081c583f6246a0a9ca590006320c6388bff094a24dc5288a531a02054a0e1c4230a0d) (ReplayFast.packedGroup 6 0x288c6808e1d1ce229846f9874305aa06c400a8e5f12de1d6407687af00d22974204833d067602fc19c83c902de007a034c12b1bba05ac5f581cf0bbe125c03481e90526368401e8603029e1d7c017811108e619540a182ec8053288c70e82931a02073c2ef8497190639c46f9874305aa00540568bff05da113c23980291b16123c6d081808257004400a82b703ba23bc29b80b30b19012e0d887951cbe000c64186bd14ba340470e8df30e860b5400a8ddd02d607a45f58293039e012c2ef812b003200a423980e51b15007e1d3801e81db197c07687a281cb1f44072415f80022952044c2cb011102c66f980b08287362c3e88bfe82831c5c269413b89fe03ea091c21510ca00dc22c411589c61c5c28b848b082a219401b881c821f397c73881110b421954085836f01b903e652b84e3082a1c5c03e877d065a04ec0a040398e32138c01c40d18006320c0dc40c58686034200dcbff0006320c638804b1a02294c0a98483003502c6100814308fa0e12030c73d1212218a008c01114a6000c52a40119ce232fc058801500c2246c52a80c5022a296405a8783015a1c740e68cbf14ba16c40188d0118e21cb45f58bff0006320c075804b021e21f449b812905ae01a43768a111432023470e8e5f02be377c7038e0905aa06bc4268853040a068422e874910e213ec6d0825110d20042058cdf314ba01840628a5f14b2045405a8a550f060054056871d0b6200c46808c710e5a2fac5ff8003190603ac025810f10fa24dc09482d700d2284450c80b30162023470e891b0532377c0228d8b045e20741438e5f1bbe07a41498a5f0c0629843af818f01f216840f1810b14ae199402840458596011208ac061011a246c52f8299002a0c142f08a5c818b0184046891b14be0a6400a83050332040465f806114aa023470e80031236297c52c8e5f1a020a6400a8ddf016202cc05a80ad17fe24dc314887d14c239c408a818f1be6295c66a86570906028c42881c3018a368403b825d18e22fac01e8123041a11cc149802f029d06662f08a5c80c3018452c415f80022952095cd01092d01be530840b025601ba067c253019e397c0af828a808b011400a40af815e066452d408180fe02040eb40cd8002033400a40c980020214064418780fe02040c341198c722962067c0cf0231046e067811a835721dc4c440398826102c27340119002004401c41418356295a097c12f0029036e18480da821f06940a040f581ea0002072c0e5021d05a60b4874e8247048c0ea40ab815629520f0c2fb000107163da800081e30ee4000407d80fa03c20dec1bd03d5026604c800080af015c52e417d82fa000204fc09f0001070e44681ea82a7054c00a41a99122005209ec13d000106762888000832f0df40004193843600020c8c5dd0001062e28480008127024c52e402f805e29720bbc197002905ae4b6800082b319bc000415182b2000207fc5bf000102fe2d4801480eb01d400a409d854e1d0203bc629079a12a2035ca53107a20fc1a48193130e02fa029c0ff06bd00de01b82a314b2079a01bc037053201aa01bc06b006d011e16c8058806f0b9c52c80b505d20b9416e8095006e29740238053002a02d405685ab14ba296438c8df31b4202745308a590e32067452f80b500be09f41278a550006137432b8a530b62122c03b8601121502762e78805114a295472f848f1ce2296400a80ad0e322ffc52f847d1a02377405a80030cae25b403a8a53190624dc4b28beb0a8216c407586f703d231c40cd829302a2032c08581410b4221f40bb40538002295201bca5d05ce025401b82e9013a014c52880b5014629520a6c86f032e04b622e80e78ab20c2c08d8603038a1d7c15880e6822339c45308ddd14be397c2d0855d02360714073825b03763a0474186530c5a0dc40c880588147296437988b080a700540598a61031e2964056871917fe16ac68080b5014a294c641893701d60544029887d0c52330432b87d50b622fac63884a50281014e6c58d0117fe029449b8c8302520e1c52f847d1be6377403481e91b42362c52d8e7114c2297c23e8df31bba00f432a86030ebe05340298a5f0146040c72f884502220cd439e812d12a5014e4308059113a157444e8a59014a294c52d8719033a297c72f875912de18b4021811912f21d240e280e70376295426e865700a6041c37689df0f5e28644a98439003d054652c8015014a294c64180ad0e322ffc68080b514aa120c32b87d50b622fac63884a5197e006a088c5a10217156408d825b019f039c0e240a58006295204ec2e7016a0ba401b878300d60a8c14c8a591a0200542d58df314be377405680b3035211f45ff8a55197e04040058cd50ca21c64001848310fa294c641893705ae18942d888d714ba368429e8a611ce22944638803d03d2180c3ea875f17d605340918473005e016444e855d016e147428c809d01c2123c0c0409d9b1620ac16480a480d729644ae4047802a01ac02387190f0607343798a54808f011c00a406b80d6294204ac2a70e81011e023865714a9011e0e1895d046e250c36a8309011a1f0c27180b510060a9c0358a51013a23cc52987170316033c0358a51013a23cc529871712ba062c4a186d5016a200c1538111021602540238a548217298419888b3081229444798a5314aa00042ee816a819f)))) (q (q (ReplayFast.packedGroup 6 0x297418f84df14ae011457488a7082a189432b8a610662104c01a8717116a0d241e1802d0d5204c41d2803f0ec61d6a022c023006a297452c8a570e2e295432b8a11009e229c18f84e300fa13bc20a86b5065a20cc02285f8809f297452c842314aa02341208a57002a116404a803705e2012e52b86250135011624486950171008e01a8c8314ba09046f98cd514ae108c6808a59002a297c6ef8305053206a46d08bff09c6207444a893701d6008c063898b091221f416b853d008a27dc4f481bd14c239c43c18a55197e397c1988001011a120c31285df0d2e38742c282ab0842125c1eb872d07f60fe405a848700ae26545f5810701460a4c30186ed0dee2944638875f05c601440c481a30ab2010c13a825902a9011652e8a5f0352108c52b824109c60a6400a881d0046122452c871714aa000404686570bb6161427780b5020e250c343868b12a61caa01ac00314a9008e52c8717002a105c00685848043296452a86f314be0904211801509b2132c0c88769012a0cb4338881d08290076529871d034e20e2009c015002619c2006c0b5152e048a002c01508462974120800d14b6011415282a3000a0a6452f8759063e02b40d5801c802f030c00b401d94ba0c7c52d824114b229841d0821112de01b413f840d00be0a3c03984b506ae253c11e4017815202ba002c08d002a29746f9801d004617a402282991bba0084680800d1b1600d46418bff126e04a41c388e703d2296c52f8759012a368443d8a531c3a001452c8a5502d6062c4ef8beb0c7a25bc7388e5f009a0a4c454817b0ab2032463880170f8e180c32a875f00c2010a024ca530e3a012a022ca5514ba298410883a10662005404686710482108c22c88a7006a294c52c804f14ba09045308331006a296421183a104220054046867108b2229c0068a5b000a008400e875909be277c02480450092277c0068a5b0eb2297453082110662005404686710482108c22c88a7006a294c0028021003a296404284d9082a20e42d985a70cf225bc09b404580aa19e403781db12de01c43d080450a6e1db446e88e312fa05fc0b180ef09350156529871d14ae18940ab84e302f6104c3f886950bde11ea027ca5f001e161410783b1016a078c52b8053100a01cc0f9404b8d2a11ea024c9df14b2005452e808d0ce2137c0068a5b0eb229841d083310482108c22c88a7006a294c041807f0fb201244ef800d14b616e44b7818c809329841088a590e3a008400e84110f5a03341af85e1016a243a022c00f064e0d040ff400d94aa29740468423001a00d45298a590092025414c80450546108c0708a608093012c01a8a5314b2297404680150e3a108c00680490f06008c0108325061209042f080b50b62073452881df04be07f439d804f0e45012e52e808d002a108c00683090bc202cc1a08087038e295c2058a608093296404e8299008a0a8c21180e114c10116528819702b2071201ac00314a900be02a891a801729540058a510362004404086f302a2277c23a88c5107100a60088a5b0eb225bc13981f90ea61e24033400b92ba246c0af800b14aa00444b7875913be00f40058a550006294c32c80290022057c511801514ba23bc6ee81b11b4221445f58c8302e2047c26f8d011c3a39c46f9874305aa00843ca802f18e201146c5830900ea1f441178169022a15045ff890b0eb607a401a8763197e21f442c801b09f60602022c15f001629540d88795000600a4511801514ba23bc6d0885117d6320c0b8811f1a02387465f8e5f1be6377416a80d1070e15040f482930006320c5298a5d1ce206c4314887d0f720c2c301875f0b42043c08580cb013231c201ec00314a6171438c803d0226251c0a0403d80060be2017c00314a600440c381728053002c52a800314a6057c05a82bb0022137c0018a530cb21ebc4ef896f14c2195c511801508b61fac65f885117d6320c08f80ad17fe1d0c05a80a318e200d40688d0110fa0b5c29e8da1152e39c40148413081600e44ad8cd50d0e012c0ce818d08220b4401787928053288c70e8e5f1be602d40018a53002a02b46d082d510a22fac641811f17fe1d0c0518c71006a0344680887d05ae14f40b88a61017e00dc3f58cbf0036121c02b82930906297473881b10382071c0148ddd0256335431282ed0f2a11cc4348093018a053c3af81830b4209d41b7810a8053397c008800314a619646f98a23016a00540568da105aa21445f58c83023e2ffc3a180a318e200d40688d0110fa0b5c29e81710fd632fc00d848700ae02cc54b848314ba387473880450052362c66a88ed0b1a04544cf402f8092022a00fc015015a2ffc052893680172954008815f0eb225bc0058a57144639c4530801514ba137c4ef891b01da1ebc00f802f1bba0a6447780bf03a100be0d88da11236000c6418a530d7a297472f8cd71446340470e8e711be61d0c16a80150c5632fc0808beb0cce073c43e884700ee00f40f4860300520a4c3af88ef029e04442d0802f0caa042c2398d8b0ca6039200fcda10006294c00889df14ba1d644b78a570816335c6808743002a072c053833d0676027414c82a50c461cfc06d80ff0c3a31c43e18beb0dfa2ffc0e780ab114632fc29e804a8017057c66b8d011236295465f810100161af4333887d05ae004426f86bd14ba000c2048cd714ae) (q (ReplayFast.packedGroup 6 0x37740468e1d03d20a4c010886f123639c400f8a5514ba02346808015000603d46418cbf015a241406e4021800a29647388a5d011a387400587fd0259007e52c8005011a3874005843706de02ec073401d800a29647388a6114ba023470e800b029a005200dca6112360a6452e8a59011a00544778a55016a02fc0e381190e3a16c401840139b42362c680800f10fa1ee452c8005002211f46f98a5b1ce2298452e808d1c3a005402b82930026006c14c801d123623bc52a80b5017e28440e081190e3a04ac12e81cd1432295c4f486ed097a0b8c0cd802e803b2964002808d1c3a37cc6c580131ce2002c3fe8795005d006e6c586551be6296c738808d1c3a37740998733000a39c452e808d1c3a042c0038e811d06194c31686af00c1004e0028df314b2296c7388d8b14ba023470e800b0122194c22e802e801f040452c80050022296c3ac896f14ba002c00a8013036a049c30d866719ae07b40078beb007603a444581f9198231c411a822b0f5e18a437e813b034a148c216880912e60cb44858bff0dfe0ebc14a8c83005a0172009c101003a006c0098cbf0c51006e52e808d0036005200ecbeb003a073c0018a54803b32fc314401b8dc22954001829f02d624dc2c488ee8027001452c801114b6222c0148c7103f21c5c3ac8a5d011a005409d85010886007c1c1896511de19ac3d78235065a172429283ab0b8d003e52a8003039e32fc3144009892e011a003c55d0376046a002ca5d0046108c52c8015048229841988009012a05140ec81d10f062954001808d14a61c743158005000e0c140078585064e004c05a8213056a16c40e68a5103be010406a802b004e0e3a003c01b002a002404a802314c2102c2118a55011a19c40a280031906294c3158bff000a13ac0798a590e3a07641d08241000e362c0b7828900c6084c0f98131129a0f92002c01b0046298420584230662002404a8a5500060054046867117fe24dc52c800103b222b4002849f108e00740118a610816108c1988009012a29540018a5314b2005404686710e3a00040ec88ad048200142c28327016a018c109896f024a19e40ba81b1129a254c01281e0803b297c00387d91b1605bc031823f0262081c4b7894d01da0072003c007002a002404a802314c2102c211833114aa0234338800314a6368432a8101197e34045ff8937079a18a443e86f1028a18ac5f58e1d1906074401980010f06076c6f98a5914be3774099847d0fb21f74044875f061e008428680630262049439e8e5f007e1e8c0b2402194be11f46ee8015001202540118a610816108c1988a55011a19c40018a530036368466b81450c562fac70e8c8303a200cc65f88ad1ce237cc6808a5118de1284010812f028e1e5441580590a32227428e803480370054004809500462984205842306622954046867104821164453800314a605143c181d903b622b40038a59036e138c3548063082a00b4193850d14be2944196877d0de616bc352400994aa008c5308331084600240e8829914be001c1838a5114b2137c379817c8013023470e80031906294c000802314c2102c1988e71048237cc00284231a02296400a803300120c1414c81a9001e161415581dd07620fec1fc842108b2368472f8bff03c6004c05a8cbf020218ac453871d126e018c07b8045055a16c40e6862900ee2fac09281b7035a362c7038a5118e2006c37b887d03d2041439e8cd719d6195416581a302f20a4c030894d1432080c06c815b004a01440ae80ce801300cc204800314a6000400480f100961024004803301e2297c0018a53004629842058331000e108c52c83070296078c0098a1100c6081c38e848902620f1427983e5131e0282025c09714a100ce204800314a6000453080230662001c2118a5902b20c1c0a581e30026084c103867912de0422004c4090322297c0018a53011a298401183310482001c2118a59002a00cc004871d00960c1c0a483a7120202d41098943129a254c01281e10cf1012e0018a5314b2297c0008b0b1112220c204819114a205644ba813d069205ec2dd851311ba10ec49683cb0716059a022c05b1bb9004e01184230a6e078a003c00700062952003c02314c2001c52f8a55002617fc248819d12a5004e2118a610662295452e821f072a2964529800714be12540228a55000e05ac5f581cf14be00043ac8a610662008c24a842314ba087c1ca8a5914a609040468c830816377468082310026362c72f80ed09be01346d08043007e36d4081873d0f2a0d24032818b0996099404a877a808b294409e81590de6027c0be40438002061c0b2403f94aa023470e847d1be6040465f83cd0c5221f437881e905262ffc7388a6118e2006c16586030ebe16840e9865510c2016405b80430a3a0dbc0bb81f6806b1574067400794ba090414c8015060a008c002842314b200d4529871d007e0cfc0e883f914aa02342c282ab084202d40228783156616c45288a6100c608a410f8125035a06cc3d482b5071a03f431581df02c2001a022c42300460794530403f8532108c011803f03b2298201fca5d08460054193808c806b000c52a40238046294c0018a548047295452b8023002a02342118a5d0482116401b82f1012a012c52c402394b2295c52e804515d2008c453831f082a137c01a87d90eb500d64a68a590046) (ReplayFast.packedGroup 5 0x2984007840b14ae001c32b8a54800f00140038987131e296452d8a61001e102c52b80110eb225bc508894b14aa00e40c98605110612d2003c00714b2001452d8a61001e102c209801100fa122c0c284df14a9001e52c8a5b001e003400988c3118a00843d7816d142228640118d011b16001452c8a5b14c2003c2058cd50022004c010822b17d614b4063838711862864508891b118a05b43d7800d1b42295c38b841308fa37cc3ac896f1ce229740468e1d00160054056831f05e6377452a80030906195c07a81510ba602f464181cf09ea117443a888310ae262c00b854110fa05ec0f487b9037e0c2c1c5860318e2001c06b800880471e043f38a55000a2964530840b14ae138c38b856f082625bc008800313be195c2e9825d0582041c03580390d0e10ec1e54021923600140088a5914b62984007840b14ae104c336871709c2189c2738013001a1d644b78a5d011a0054010800500222964530800f0816295c336836a80430084056831f05e6295400189df09ea005c04f4021802229640fc84e10cda01ec46288c314b625bc26f87810b1628444a8856f039a034c09c870b10621c343878445090208ec0478227027d006e14980208027296c530800f0816104c00980050022296426f8a5480272964002807d085900360028a5914b62984007840b14ae104c00887dd0036009400d8a59000a00443ee891b012a3684530800f0816295c38b847d1be6362c52e808d1a0200544a8822b08222fac29680c7070e00345618013015a0bcc0b48ddd022e31c407d86a1131621f437887b903d2008c07a8a548047001452c8a5b002211f46f98a5d011a3874005845d0616180c3af830f1cbe0082009c0050022296452d8a61001e102c52b87170fba1f6400d841104562fac4a888c51432104c3ac80f9032a1e043f3889f0ade004c0118a5914c2102c52b80e30072195c52a4023804605ec6ee8a550fee041c0df868302690096216866b0781008e6808d8b000a296452d8a61001e102c29680c7070e31c407d86a1131621f43788df3002211f40f48da10f7229740468e1d0016117418586030ebe0c3c72f8020801b296c22c800d114e0c7c090819e80372984007840b09c6295a009c717014a0432003c005011a38743af830f113a397c3168006801f34046c5810100360e1c007887d0de2397c009401b823a034466040139b42362c680800f10fa1ee4002801108fa37cc52d808d1c3a004c00d8ddd03d20a4c0108023004a00140088a5b0eb2222c2d28224804b2fac05281ce8047004c00d802317d605ac52a402394b637cc002801108fa36846c58d01001e21f43dc80130036))) (q (ReplayFast.packedGroup 3 0x2c41498019003a007c226400f91de03d46ee88751b4214f423481e9090e006a006ca61017e0054059800914ae2974003891b053203040f14009800200144b78a5900221d640018a5313be03b40468a5d002a001c3e8822f09be1ebc50c891b14c21c7450883090016195c27181150eb600f4208832d030a10bc42d83af130e00b400480b5017e00dc06f8053103a27a403c87268013001452c8a5d000e08bc0018a53011a00543e883091236045400884df0eb600044b7875913be03b419687af085e1d8c0168185075e104442d803d09c6002c47786ef01ea1c9c0bd835702620122003c00714a6000c52a400794b2) (q (ReplayFast.packedGroup 2 0x320c49b8e5f12de1d644ef891b01da37cc23e84df0086294463884a50012072443e800f001a004c0b58bea802700346ee800714b201d46808003190600140468a5d002a1f445ff89370012072443e800114a614f46d08cd7002225bc3ac89df01da137c0218c7108fa37cc48d8e5f1ce2123c70e8153090e) (ReplayFast.packedGroup 1 0x52c895d14aa2964002808d14ba005400387d117fe387400580111a02000c000807514a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800086000804000000004008000000000000010084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800086000804000000004008000000000000010084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800086000804000000004008000000000000010084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 100, 159, 170, 206, 215, 229, 230, 235, 251] 0x800086000804000000004008000000000000010084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

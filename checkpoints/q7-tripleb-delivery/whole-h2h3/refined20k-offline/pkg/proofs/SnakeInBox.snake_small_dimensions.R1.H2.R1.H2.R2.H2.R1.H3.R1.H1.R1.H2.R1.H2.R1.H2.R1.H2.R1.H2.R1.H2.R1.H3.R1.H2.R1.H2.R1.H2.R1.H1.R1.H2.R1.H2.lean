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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9619883e188160faa1efc40f13fa295a1eac83d07a90f7618482ef07b70a8c152821887af0ef440b83d59082087a1e8c537149d0f3e52b840b079b024c0e143c994a618b457d86268687102c20686ac81eb0d0c4ef83c481e703cc07a821c878f278c4e883f2878b1d5c48e88e087871f643ee821a87830c2452743bd94be204c0e9881685370ff4349429785360a5c10c43bb846e0cba1dcc2a1053e08621dbc283051208721d8cef91e110ba61748d4e875f0ba46a643ab85d2352a1d4c2e91a910e7e1748d4684df09bc630439d84de317a1c3c26f18b90dc61378c5a86df09bc62c42818502314a1b6c28118a10dae1408c4e86d30a0462643678502312a154c2a918690d961548c3286c70aa4618435f855230ba1aec2a918590d6e0058c2486b30b645e7435785b22f321aac2d917950d4e16c8bc886a30a345d642b385662e721a3c2b317350ae615c8b8e85b70ae45c6427796fe0b6c13b8b70868b0b6c5b6433d949a123a19bca4908f50cd65248478865f0c04177432d94a60ea4195c5c70c550ca631785b50c050c9e2c0858314dd0c8e3aa891d11c50bfe3aa891d0f0901a6034821885d735843b58d6285d3350c0008d4485cf1ad435b86b90d76087c172c7cd0fa229ba0c0c18114a50b8e4c58a5300ba2972170c08901090b7e528860315b2180215dcba5174e0abe2678a54855330a41128c2a8503311c624812f8baa294c0978a570bad09c661b8aa3187109be62a822918ad09b62888a5881c330546098be9153e2faa069c0e117fd002e0058c0f17fe099c00582d705b2303c0698bbf179e2f8400582d9051a303c0698c1117ee2fe45f48beb17ba2f3416f8bbc84cf2f4c54e8bd481a72ffc5da8a93176d002e17080d305b22f4416b8bc305762ecc1598ba304de09b413882810552099c0058f071e0a2cca005c00b1681099e1338b4e85530aa45ac428185022d9a138c27116ed09b61368b8684df0abc5ca40d385b20b5c14682b305722f945f38bd5179e2efc5e08bb7175e2e745c782e304ee09bc5b78b7116d62d7c0698b5c85c72dfc2a78b7a85c30b6416b828d17f62ff45f48beb05ba2f845e78bc105bf2eb45d28a8f174d0b765f58be917a62a645ea42db85b62d6c1108b5c85b709bc5af42d9978a089c5e342d7851a0aec5d8428d85ae0b64146827704de2e045c18b7b16de2dc45b58b5f019e2d7216cc2b917210b5e1598b9e85770aec15c82af17250aee1598ba085732e240018b8a85672e5c1118b98855f09b41468b8484db09c41368b7484e30a041388b6485030aa41408b5685530aa41578f051e062cc2157c00b167d0aa61338b4c851b09b413b8b7284db09c41368b6284e30a041388b5485030a041468f031e022cba146c00b16790a061338b4a84ef09b41378b6084db09c41368b5284e309c413b8f011dfe2cb213bc00b167509c61338b4884df09b45a8826f04e23bf477d8b2884e3002c59b426f84ce2d12136c26d04de3bfc77e8b2a84df002c59c426d968e099e5258b428017291c59a400980122b5c005425180122b54005424f80122b4c005424d80122b44005422b80122b2c005400780122adc0054005800a29fc0034229800a29f40034227800a29ec0034003800a29e40034001800229dc0014225800229d40014223800229cc0014221800229c4001421f949a2924535421d9496291c534421b949229345334219948e292c532421780162914004420f8016290c004420b946e002a104ca350015080e519800a83f328b400541f79346002a0fac8ad001507ce455800a83e31e0c00341ef8f02001a0f5c77f000d079e3be800683a71dec00341c58eee001a0ddc775000d06de3b9800683671dc400341b18e76000a0d7c7390005066e39b800282ff1cc4005417d8be2001a0bdc5ef000d05ae2f6800682cf17ac003415d8bd2001a0adc5e7000d054e2f2800682a3178c00341418bc2001a09fc5a5000504f62d080028277167400141398b36000a09bc4f9000d04d627b8006826713d4003413189e6001a092c4f1000d048e2778006822b13b4003411389d6001a088c4e9000d043e2738006821b12dc001410b894e001a081c4a5000d03fe251800681fb128400340f9893e001a07bc49d000d03be24d800681db126400340e7892e001a071c4590005037e22a800281a7114c00140cf88a2000a064c007089e0012062c007089a001205fc00708960012053c00708920012052c007088e0012051c007088a0012050c0030882000204fc003087e000204ec0030876000204dc0030872000204cc003086e000204bc4310011025621580088123105c0044083882a0022040c3bd001101fe196800880fb089c002407b8442001203cc219000901de0fb800080e707d4000407183e60002037c1ef000101b60f5800880d70454000406982260002033c10d00010196085800080c70294002406181460012028c0a10009013e04f80048073027400240378132001201ac097000900ce04a8004805f0204000402d80fa0002015c079000100a60398004804f01840024025805e0002011c02d000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x294a129c25314b50efe12683be8307060c529417982f229420b9c17314a101d6001807482df05bc528417582ea29420bbc17714a1169e11285a6838f071c52b41c98392295a0f6c00703d9072e0e58a5684bb097452d425b84b6296a12bc25714b5178e2fd8a508bc3180c52845df8f72296a2eec5fd14a1176e3dd8a5a8b471efc52d427f84fe297213ac27514b911de4dd8a6287db1a4c52a436387da298a1aac22309710ae63748a5884cf002421a404b92fe13a446f40498096012452d847714a102be1b180af183a307c60a8c1301c2099c0578c1d182615e460a4267949e03ec5ff8c0317de0ae45e980b517a902be2d1835517fe099c1aa8bff0bb6168c05782b917e22f5c1a9852b05760d1c16d855d068a2da45428b6a8bb70d545ff85a3149e2fac5f780af0571099e5f48bef04ce0ae2057cbd3015e2f522ecce07093238220b8c17114a1091e11f82470431175e05c80b70431175652786f5099a0fa22e9c30d10ee0bc22e0ca53029a049c0c04447949e11c422345bf94a604840c7818a8b5b325c31b8c988657294c317832a8b53294c1e484f30c66087a2aec55d16f90d561aa8c068a97152c76645a58a963b2a2d1c35518110aee15d8ba88a5714ac5dc45a194be1d6444688128b3f1ef452d459d94be0c241868a5b0eb2206a2cdcea7131a3aa22cccdb5051636da2cbcceb0d7a33b22cace07108638222c9ca5b04aa01ec12b45918c86069410f858f800a08722c6cd2905ba349a2c5ccf919f633ac6768cdf156a335a2c1c6a714ad16061768a9705ed096612c8a5a8ac7296c12e8a8304b1147e1ed83f683130624529445d85e62afc176405394ba08bc18f805287c320fc41d8a6e86b71f6c3ef835787c2298a1a8c2fb06360bda190c3a7028e0e2216ec72314b10b6618f832105af138c2b242a994a6174424f429594b603e408587b8851b0b3c4218a5e84f709ec52e428184421172138ca550d362bdc34b426f8b661a4a069cdb5052a36da005c2710ac609bc14082b3188a0aa41ab835100160a3416b82d9184a304c6138bd305ba034c5ea8bd3182a304c5d28ba70176147c52740d3975a2f040698bd5182a14ec5db40d3979e2ef45e68be317ee034c605435186a22f741ad80e117e50d5e1ad80e106ae2fdc606800b184d158e6318c6c84e3320463f856318de09c46384563856631041b6839d06cb318c63542b386ca158c1aa8c0d05660d5c5fc456398460d546038bff184230545508c1286ab0acc5fa8bf305ba0ae613b8bd8856709dc1a88bde84ef0d542b1858105660ae42ae82768b030aec5d545638a562eea2aeca5d0aba2dec2468b788abb294c5bd805f16f1155e69a80071a6d15566b780051ae1154e52e8d7d048a35fa2a8ce3b114e38f22a7c54f1d3e260474e454f94b6153c74e89831d3d153e5288e9d07363a7a2a5cec909d23b1a29bcee904a23baa1accef100123bca1abc35117c60d6429582d7177d0d461ab853705760d4229bc52b17790aee5d28a55174e0aec0468a4e8387070c52b453594aa273c299c5bb0d2514ae5da84e5176d14a66098c150b2a163c10f452788d61812290c5c70c511476444888314dd144627489a907e9143e34c8a54891f293c1858301091e0fa2286c97112bd142627f846508b9141627384fd89fa13fc10d450392de257a27cc8e3161e239227bc81114bd13d63488a54834f069c53644f394a6127c0a0862689e333ac67686cd14a907360e68a5687e30fc453144ef8a3209f638e856480a729741db821d00a609f2276c8c3118a086a275c5ff14a113a64f08a5489cf15a425584d18ae6087a267c38b071e29b225dc535149d12de09581c2896b0d0419f821889670e341c88a6c89632974453827e895f1f2c3ea821e895b297c40b8b0f103112ae2b481110ac912a64098a5e894f16442c98a6e894b247c48d8919123a087c2c5858d14dd128e74089211d05128631f8a6e893f188c52941d999d60764676449d8b2e1664537449b8f0e086a24bca590df6125a24cc853109a087a24bca590a021c742194495954a061a248c8cf119a086a247c4c914bd09e613c8a5c890f327465944838ece120641b8ae7106111f63748a5888f7206c52f432d874e0cb223cc10f024615aa230ceb1049a3aca22dce811d06248c492821e88b3087c3a9881a88af0bc456282ec88ab37646f744539c8e08ac724444b9da6112a228c33107d5113e56383f2889b1ac452b443988723b72225c4391db5112648d891914dd110e221856a888f293c37d85010a61111652d81b3036e1ee2221cadf0ad9110652886fb14a217fc0ad85fc882f04c420b821e887f16dc10f441794b6105c0f587b8887b197c2d344178262105a21dca53074e061221cced7049e3b6221bcac905e910a63f7842888672c243744431949e1bec280852e885b2964513442b8a1214ba20cc87f083110a63f6821a8317062c529441f8266057410f441b8bfa294220cc88b112a297c14c82ee882f074c10f4415906a2c6c41741d199d6074467643d787ae297a13eca5d04fa2aec13c427d84fa2972209c31f14b9104652886fb081d0fbe1f78a62881f294423889750bf908ce119822d0431023604684d114bd1036529812d07460602200c2250cce16bc2d343ff844a16bc2d343fd906a2c444194185830a294a1f4c533149d) (ReplayFast.packedGroup 6 0xfa239ac6eb0e111be61c98a510b76260c47245a18df2295a247ca5f13be16821e0c3c1061215c424747338de611f2398c0b101660862103c75d040e297a027c061009e0372397ca5b0726011c12a41c9838e2a940e4472d816202cc370472b8502086a394c5c90c45042652885930dbe05ca083c109020e29b2393c9df14a91c8e23382808e3f052410c45f794de11244bc88e28beb17d42fb88de8e2711a41404129825217aa387c1430bd51c3608981330ad51c2e52784c90ae20fa2384c8e711ca1d54380c5b9043d079e47281e711bd1bfe45d88bd04351bf60a38a510de60ae237cc4d70d721bbe2268afd0c251bae48e891f043d134e26984b8855f0abc527449594a612540c2403d846e02cc01e41e583c2079453646e9840207ea373c03b016605142f246e5835606a410c46e3824e17aa370c33b067208620b7c16f155605c236fc18f0326087201ec03d029e179236bc51306a90c5e18b888d14bd0926124824b04311b4e3e5828b14b51b367308e768753395c71983a88cd3383470f46679bc637f232ecde31bed19566dd8dd08ca70bac6d2464f9b2236922abcd911b55154e2ab85528c9b33c4683464599e23432316c53719b518ae6628cda8c53331467043b9877232ca1aec35d191d164663a8c8e8b1b0d74644455d98ea32222aac39f0cd238821cfc39f0cce383a1cfc3690cba37e21b4c3690caa37921b4c3470ca6374a1a3c3470b1a36f21a3c2eb0aaa369a175c2eb068e0da41cf8d5885d70bac6c943478aba0d1c3278d1e8abb153c3268d088a9f152c3228cf28a9714dc3168cdc8a6f14dc3158cc68a6f0ee43148cb487730dbc2ae8c9e86df0d741b78c8a85c3088c00983b905c10d761b3835d18ed00c6007800d044201641198030892718f40d08590887b22f411285cd0b6610f21b6ca2b092509de13b836c85b709dc60182db0a9e306a1b3c27706ce14dc602446188c2152a337c66f0a951ac673f8e8e8d5f39f474746ad9cfe3a32355ce7d1d191aa672e8e6c8d4f397473546a59c560eba351ce051c351a6e7018e1a8d33381470c46979c06386234acdd91be11a4e6d88dc68d2336cc6e4468f870e3672174cd1305d11a3668a82e88d1333a467e467799ce33f233acce919fd19ce65d8cd08017002c655439d801632a21b6cc0306cd09de1b6827717b50db65eb8bf086b33b7c1ac43659dbe3b92057c0af19250d160578c90801702bc0058c9485670d1463c40af8ce60d941ce836d015e0acc6214673868a31f2338c34518f50d66771835888733b5421c454b9d86152a2d2cebf0b49118674d84608cdf3a64230452b9d2e14aa2a8ce950a550ebe71c83ae875738dc1d544539c6a114c2a88e4088a7114c72646699c16199e6fa865d9bc219566e786539b7216366d1855585d6363a1c3cd5f070d0dc66ae837086d7356c1b545539aae0da2175c39f0aa615546aa82eb1ac915562aa8d728aa7154c6c042e99a4a0ba21afcd2306bd0d4e69083528aaf34741a3439f8c9e0e7c2ab8d1b0b1a34aa2abc5571a71193e682864d99de191666c862d998618ae658862999361576643836f86ba31ca1b3cc1905b50d762a7855d06de0d9c61d8c1706b915766318c648a9f300429bcbd717d90aee5b582ba87632da415d435987620d6429b8eee86b30d6477b43b18762153c29b8eec8a9f0d6477a446188c23abc2a78ea488c3118475c452b8a563ab42a78ea28a57118475b43af875e154472243af88a639421d5c3ab0aa2390a1d5c4531c9d0ea61d485511c7d0ea62298e4a870f0e1c1d482eb1ad90ea62aa8d7a870f154c6c4437186e20e1c1758d6a870f15546bc43718aa6361a1b5c36b06e20bac6b443718aaa35da1b5c5531b090da61b4836b05d6359a1b5c5551ae90da62a98d8285d30ba41b4858d1a650da62ab8d4086bf0ebc1af858d1a610d7e2ab8d3e86a70eac1a9858d1a5d0d4e2ab8d3c868f0ea41a3858d1a590d1e2ab8d3a868b0d141c380af187e0daa1a2cc6318d10b6e16d837106d20d7c61e42db98c6319a15dc3530a560aec1a382db068a15722dec5bd14a911ce2398049149d1676718830b1c5d128641f883b09420f52293c78b0f22104c1764117844a05340938116897f0c142ce44b9844612fc25c452194a618bc2904509914e217c17944a78612123a054ca510c66149a042c2230152024c04244a58442142221ac9191236129c25243298652294217fc00505fd0f961f28a62874b18f40d08c15182615fc2bc85910202293a004c3a500120c7421084348a63293c2988ae307a1189e52a869b15ca1a6227dc4cb044e1b2442d84fa886710cc52c46258c4e294a1f9c3f314c50fae1f58a6287eb0fd453146238d5e295a30ec6ab14ad186e34b8a548c2f1a5452a46138d5a295a308c6a914ad182e00387348c1318ac52946058c0a294215ec2bd14bd180e00087468c0309344d2424f849e282a217c0050f090946128842e81b7036c527452f8a5e293a296c52d149d17fe2988a4e8bfb089c27d45fb9032297a2f9c81514bd07ee00081fa8be3205c52f422b845622d22f7c7c314b517b63e08a5a8bd7089408b42bf857e297a160c2c114bd0b161628a5e85870b0c52f45e9845217ca2f3c2230109035606a8a4e81af035c52740d981b2293a06ec0dd149d095612a8a5a8bcb08840184187830e))) (q (ReplayFast.packedGroup 6 0x25963098af90c39036e06d8a4e92c716ec4b888de92c32bfc27a4245848a297203ec07d0439257652b8cd50b2e076666f8cf481f7293c5f580fa83a307640e88a6c92b716dc46f4959930e263c1f047eb8fd613841aa422d853e0804116887092ab273c460458b99f6162c66a8cde92a31bac48a494f88ca0a024a4cceb0d8e33b24a3ca5b04b22ae412b493f9c2a3a247138e79075624f646b8e66924b29440a4892492730e9c0c0493795720b023adc5bd11b9081e103875b14b5046e08d88e0926b297c1628a8d057d160e38c85829223245c57d8910855f1bd4266852e811b0234157492594a20e4c492493391c22bd44734925808e05c2491c7670c0524164b787788a6b14d452a48318eca20c23a4c1e3030105d62de81748a6b198c29a43bb88460eea0f5ca5b008e0e5c12a40d98bde1d240f5821e8073035c01c80d88343325c64c81a1034a0872268c57109a1240652d820504b923f652885bb12e2177202fc05f14b903ee070836701f62ffa47dc2970f75012e3a7804a917f296c1298ac104b521d6443889314dd1e1652f88750be5166e2cd8e7b0d6222fc3c247c38a020ae2159c3b1190a294c5288c7110460acc6468ca08d4b166c3c24317862e1a921d4c7c3062e0ea2229c31708a519c61d886708aa716742a942eb8762167415d82eb1b550dae2ce836a8a9f0ec415d854f1a190dc62ce83708d1f1674347434587620d1247ac3b105650d7615d83b106b902be1d880ae86d30aec2ce83b106d237da329c2bb07621674329462d87620aec316454b87620aec2a5434785760ec42ce83471ba1163615d83b10b19236e15d83b10a9e341a1dcc3b105760ee21b7c3b105760dba1b3c3b105760d9a070c3b10576038229bc3b1057614dc6704673801619ca337c59b0cdd11862cd84608a57166c29545518b361542354c7c30d511a9e3e186a687570c5c1d543af862e38b41d748d98f86396246bc7c31cb52356283850b043504ae09585ea89ff13fc39148d38b1632fc66448cb92ce25b453748c7814e122427340a994a202a42358633118d1b1e36586c7043d036e06e8a8101b523262f98b0b0be121964e688648c0b294430288c795ea13aa021ca5b0512010c12d408d811a295211ac23504720862364ca5509961b2427a4579982a15e460948c191721bac47248bf9d12128a45aca5108ca1c0c2ee48959d02225474148b385760ec41b78487077216b464248b1850a0a1c536427f876e084413f48af825a0622456c5991b5222ae6c58d94915336fc6e085991b16193a450c61115fe160a284c8a70a120bdc0588248913b0bdc3bf823d0e6120e62128a63143e296228ac6f314a90e763a888de80170ec41ce883919061fdc28a800a90730d1400547f7904631ba3e1ce5311a239521d8cc370b7a30e215dc7c3057611cc1d847c394a21f0c15d8839149e11d41d847c394b60ec402682ba8b3b1f0c3fb8a5a862f38c4717889b0b3a0c5c52d489b8626293a28ac2b3015d137628a84dd06a922661d08388912f16b46384895926a24cc10f40fb982a03ec609486d90da2452448c5b90e9e237a3d7c7af14a506ce0e981b3106d00ee01d85e4910303bc081856690fb15ac07685648ef707143bd477994b6087c384875503de17ba3a3ca4f0ae611b43a38ae10bfd135e52b84d70ef121e62ba857714dd1d1e3a38a4e90eb2b8c23d487387460e2220dca5112fe16ec20d415d87da057430d4871842607ea189c871112a0c4c52d48719122297a437c03f0bc921b60e2890c90cf15f42bd8a6e90cb22e423b486189c61aca194c28f0439023e528862f0b6a0ca456e8604810f023c043485d822604cc2b3485b8c5e087a087c123021e159a42cce751d090b6e64b819f193109de2d68c850ab9038613b80e105b5210e04586de90730ec402482ba905336fc412cd951b51192e64b864b1931208e64b8197193120861ea848107fa1d9426c821e903729442da864b0bc120667318e748fd31fa4529481786ca0d623f2ca53055217443f24815992e190c64c481399823322408c61302a2160a407c47b026212a2404c243047a0862401cc970c7a32623fbcd510eb6354a18bce2f062e38c208ac837022a20b23f7c75911d11fb667586c719d91fa62e8898b05521f9607786088fa31ad43e847e18b72247c46e472994ae1adc3944101982a304c080810504391f562d3821a82cf059c28747d18d7629ba3e5cdff1c29021e04385e68f8735441038d528f83016c3734215842a07ea3dfc1530c111ef61ea88328f770c1417747b98b66086a3d8c5dd01fa17823d7c98b05511e7e73c8e888f3b0c7c2c04791851a08723c2c66f0aa210e42d2836508960d623c1c5bb0bc51e0635c821e8eff0bcc56182ee8efb332466f459f8b3e2c2c2d1477b83e220d23bcc6b90c251dde265881c8eeb11a410d4773949e296c236859f0e72042c57084ba8ee3237c0b388e68edf086c3b6c46305011da652b85c50d6e188a3b1c17d02a6188a3b0c56f15ce15a23afca5b12de1d763ac87498bb603fc2f7445994be0f5c1ea84cb08b11d1e236857309751d164b788b70e691d0e2b884d90ad51d0652f875913be12a239eca4f111611c439e473f8ae6107a39eca4f099a1c0c297473b94ae174427189f90b051ce608580ff0bfd04961f681250a1d1cde5278571098e) (q (ReplayFast.packedGroup 6 0x2a6c17b4a7586262442539c5c7123e281a3c0c6b70f0129c626686f514b6140426883d10baa29ae0268a6986260952533c9f9136900c601f80b90061015e01f80568e5f175c176434794b60c24397413f948a0a745178da1068d04ee09d813f11bd299650786d694c3001c53648e18b7a238458f875a949b26040b94a4b890a1db2322c64506a5094e55e8252823f047c08cc1190bd5292676789fb1da10a766e5829d1b961f7c6e6429d94be0a746e6458b99ca162a523ca63143d1af61f48adb07a1059e0be8166852b1af40eb8a568217296c14a810b162617b220fc3ed083e186a522ccad139232ba469ca5719ae338c46946d39b6a1b4c6db4a4386120bd21cdc39b147901160228289128d290649e8e78947f013412a4a3d923a239a38fc14b0e3d28ee3268552827b04f410d404d88e601345284911809a14ba0dbc1b703de244251ccceb03aa33b20f8c1d7197e33b466481d8837706ec0f88910946f305460985890b0e29ba51ac31f015a0bc217ac31f015a0bd2519c2a705d928c643f831305ed0d9e5178bff0af20dba07dca2f06ce03ea517cbd3016a2f52516cccb19be27aa4e4c9c914b128ae18983e894531c146d64a2794be222c26684f6944b1d9448880c5014e1baa50ec305015a0bca50bc7890f1e086a50ac96f11cd283e32f86610435283652f84f7163217ca1b3c57906cd282e4c588b712bd28263d187a50a5d281e4898b1112291cee0a5814907b50c1e52b87250e750bf617e8306940b25244e0c35319ea342a1c3c4cb043d014615e805105890d4e46b835286bf235c1c342e991ae19d467282e919f21a3c687869306be115438286971b5a0c5c6e186ab1bae2704352455391ae154a501c8d706bd1a3646b868c9353235c174465391ae194a1a3c8d7068d26064c089a914b5280614582568d6339bc2aa8e790d621a942518e8880af02e402b85e490870b141608205108527fe1fc83fb032909461fd8250805f272c0f3817d043d00b6016802f03850d860968360918b11c45284813949e222c238852e900b23144c7480199f2162c2cb8812826304c4402880101b10e061f8838107dd27f6245872293ef1b1c52a49f3872a13e2328cc970ca232624f7c7ed14a927ae67b8cbf0c5525ae3d8896b0bc10e561ca898114b5243e4868b1d121d27a639285d10d650ca62518e8481a736d46db80d3065126c61d08360907b297c41e89b093cb1bac3b2891693c708a41db44b989aa12e2257cdb5095e36da317c5b50d6e18bc2f449e194ba0eb402e827493530e6c4b88a508e17293c4d48ad90e15235e68c81df1a2d02be46b80af13ba3232057c0af1949277664b8c99190a2ac464143b5876a2972391c50b0e45276614c87ba93af16ec3ac88dd91ba2c7446f457f8afe161410f4027804e05e24e8c4e310f9199604580d500c60b0a228c6570cc6199452b8a6308160a642118450939b294437988fc9397238458688e49393199452a49c78a26145c10d49c594ba017418f8274832b06540c88a6c8987130c1aa482d905a2c5c41749c390d6091417749c19bd63a246ff8e791c2a267449e49bf98e216445288ca11946208c4decc830ab917c62f888c913770c2c52d49ab845e26aa4dcc7190a0215aa302ca5108d618124dbca510c5e16dc2f049b58ba2262c48648d985021c8c46c49b385c606024d8c7570f0918160778604860f0c1c53649ab86020bda4d4ca4f099215c425d48d9809a296a344c9d5049d19d6344867519d633b46718cd7156a33523e9c9cf11bd1aa652a89cf0249048e2ff81230a5d10ce219842514c51a9e6da8db70b321f4c52d43af875e1aa21b5c3af0d4d0d4e1a9836a868b0d1465248d7815e329a354c8d70d51155646b8e6888a7114c7068e24870f0ea42ce82bb076215521b8c3710b3a0e1c6cf470786e2366a382c3711b31114e22988d8875738a41d543b593160ed452941df8e0a295438381df149d1c16528870514a9264e0528992933313b44cc4997802a265a301c09f0c05268644589a0931b027c4c647c394b21c743e148c7814a231a399c5010e2a15d42b446d78e662962199c661098a1b5a170c00d05c108fe11f833289ff1e3c27f40ab80ae02aa116c339045923264648a5e8b3f167c52d48a18cbe16bc2d345918ce216423f5c65b0fd51e564508a568f271e543c9821a934f1d644b785da934b090452e49a394c612d41b149a1899a1d644ef881c933f16bc1f648658eb2296a3edca630fb627b44324333866621c24cece270755266e1cc82509333086c2e58659131d265e3708870932b11c4239825493271bac2dc88e09323294423288fc931f16cc2d344ff891613fa4c6c09d0fb21d9c30147bf8b72237c470893b02f61efa4c3c7650fd2087a4b0ca5512c20fb23f5c4c50fd509b618f82f8816b02d41368a4e862f0c5c35342938f16296a055c0ab028a00ea148c291052629b2246c36f0772121c4118c8285ab0b542ca8a5e80bf017c2468a52930738444bdc8d91c46114a4b9c44909f124ae4958e828393072452b485b8c66216a406c66d0cd6086a405c80b101a237a4b5c17b043d0b5670382d51c1125a600f801d020215e4527478d840e238a149cdb5052636da301c4ed0ea2180a148cdb71b6a0a4452e429385262972334c6690751126e3c6849a82ef29440bc8a8702ed) (ReplayFast.packedGroup 6 0x20aa55bc815090d1d063a0852e956b31c45288a53190a208c54c4ab19b522a7a32dc4870cb52aa6243835f074a325a553cd0f14052a9674089211d0501f652d80470a6500a6014807c9547328453f490185062402550c4931931137626284dc953f36fc5414a9d845215fa54dc3270dd52a662ae84868cb7332c17444dd8cb6137254ac96f116e257a1cfc99d1c220e7a2f4c5c9123e16e435b85e895271a8c548ce15151f0c5c4ce879e927f370c34b8a7d062e37ac3558dff127d2a362438cca873f25ec1cf47cf890e18aa353cdb51b6e1a9c3e78a6e9513365c6d44a8792f636547088da9150b37ec534cdbf1506379a524c7a71b1529166da828f1b6d047608e8a82947b1d6450a49138dd6244a517cc9719320684113807e927f24fc3524a259bf6260a4dbcd0b06a526d62438ccb19bd26365f48a4f17fe15e43164987930e296a270c4e11505261e12e8a8704b51e7e355893d0f3e1a922e7ce8112423a0a0b9c1db02e5170e2e7898e8b571d644b788d68b4f16ac2e185a692c3277c3a244bf86da11fa247c3db05d904c6184896f13be123c25f84c5142e04c232ac21b0667137c19946538ca604fc32a89118b32362a46bc5b911d120ae32786548e9b1d3449146c393f2294c4c389b48b9b12ac10f45a990822322299ca5b06120952239c75711d111ae17884570be10ffe52a89df0a650f1e2a9864d052b33ac14a8cec876317341ff406d80da140452c406d80da0de652c8a1e85fb39bc73282fd1cea0de21d4c46b06fb15cc298437b914e228c2c041418656294c10f84890b5101b60368a5102821bec52c43799d160ea20a0c37914a605044e487c286f30e9c52e414180da294452a837306fa0504189899511f9050603686c3078e29542668a63076a0de4153829902810de603686c3078e298c1bc837306fa0dec1f5836307be13a41d8440f8eca12021d8ca5114aa13344b885bb116e23f416f84f5081e28944ca847310b6296c184813307611b0e52983a714b90fce3618a6e878f2954266806d14a220ac0368a550746294c1be837306f6295c1f28a6306f2102c1e382a707e62b1c52884cd12e226dc05488fd07aa17c44ca48c189a214c2336c75909ed0dfe336837e828329444b880a9116e12b41ea8a51123e16dc503814105bd22a652c8a22905729544ef85bb12c120a6528863308d613aa0adc21f0dd6056c27c410d99060434529474181f20fa2036ca5900da287a27fc4cd04df277c13744e19b42297452d8d8d0b3220a2036c06d14b1130e2e5880487431d7c3a2437f89c2130a036c37d06f20dcc1bd8a5d0642294c0368a550dea1f0a086c58d06fd01b6036850114b101b63a08a5314c60e840368299054e0df452a86cf076a22dc53989df107a0dcc52c834714e101b61d08a550e82294c4e48a6306f20dec1f58a5d14b222dc1ef8a25076a29cc1bd837d00da0dcc32f8661021a20ac3ac8a17124613fa415c34714e10e861d08a5c904f0c4c43d82f0821b1f5c1ef8a730fb20bb4512831f02191d061d38a5c8d9f13343a0464391161d642ed463d852a0872036c06d0c7a294c1d38a5c8c7b295452c86f50f85123652c8a1e86ff121c44b835e823b368452e8d971b5222a2036c06d14b1046608e8118827b1124472413b814a02fc2dc88c0812f1d5c51e40958ea212a2041c489043d01b6036866314a901fe31e8643043d01b603689df14a901b652c898d14a60dec1bf837d06f202d4531813b054e235c45b89c906c60fac041809706e60ed452a84cd0dea197c1e187d70fb20f7c5398a25021a02b453b8313012a14bc2ea813d08ca119c06780df043e296c48888d9026601fc27a85bd00d904f6246845f0d9e14ba086c10d0e3a1344415821f09b21d0c2b78827091604f4486482b918e1224415856e931b0e9c52e48d78742297209dc13b099a295240bc4d1118e1224358cae70add16766758cf4889713441f4413b94b2112c445896f0eb204ec40e8a550cc2285c4c688b71082283c39a872308be03dc3e2444b816a0df452d834714aa16745298a590dea1c742258a5c8b4b1d44507459d874e2972246c1030976039c07e8624820703b4081862488970df41b988b714b2112c2bb8575143228444a1844911ce13e43ab84d102b60cb2225c531009a0ec635e8a6907d10ea629584610b4a10e422588168653138c4fc882c85fb39bc73a832881031694225407f81020bf4536807f05ed0e7e52486b086bf2914517848c853b0a745178a4506bd0aee14e8a2f148a235c1d4859d05760ec41cf8e1e85d30a7452482e88b3729242cd48b3948a28bc45946a594921a9232ac29d0ca90bae5228a2f11ae0baa2a7ca2f148a153a34ac29d0d29115614e845486bb28bc1ae4369853a28bc52288d706d1194e5178a450ca518b65178a450c59152e5178a450a951636517858c91b728bc52288da877328bc52283b886df28bc1b740e1945e0382243ca45090d14de5228a2f0a6d19ce5228672801729140058cbb19a510e65248438889729242254a83853a3752540ca45197129fe5228cb694fb0a746eb4a7594fa296c53a825c94fb222c23a852e8e83222c3a0491184ba0c4c52d834712220962535ca5b0dea1754535853080db05d4036817087eb298c1fa8ab306c529ee28084d10a7113fe27f8a0e94f3122c24f4a7785de)))) (q (q (ReplayFast.packedGroup 6 0x267e0e788b08fd70bdc45383fc8a37146c3f545fb8cbe267a22cc45907aa17ea32ac3c30ca92e26103897114aa16ec4ef88df12a505360a7814c8c2b04bc30a8180960b09dc30ec7f715451846308861d160a295a495c92b1d012e1e120879c80f716dc48f88e280f301e403d827a970b108c0388b7786822dda5c1cdff154e2cca37cc6eb0df12a6e48c891b15352e064ef8b4696ff1dac13d42ab856e0aac1b14b7d88160d82258c07900f612c25bdccc903b307644db4b7987260c8213bc591154609dc4cb42d78e320b5a397c31f0e5d256e3c2895b07a905360a68218807b016c01e422b87c208aa5bbc73107b91f3623787cd0f892d0e65f8cc9168629525bac425143e298a5b9ccf513492dc64c088b712bd2cce3828b328d3b02942dc869c96df229c4164b6d949e11b42b985fe855f293c28582ae96d714043f146ef8dde295a5b4c46d0bfd289e58b8a2696cf370c34a48659476165c52a42918d4e001c14845db90ca176a538ca71149d2d960368347149d2d8e1848a7696c323543f14b5f81a6089c2574b5d99922572558ca5d1b4216645584503942e140a320c3d50c820f8243dc23d10f52aa65ff8aa896732ce452c4b5b899a293a548c69715212b2e4e4866307d505760ae8a548ed3295c38b86570ed1203e4ef85a88c8b0e4c12f43538c8a2b2c1a9425f808e097a2d4c4cb0b51036640780d908f5153e052854e92ef25dc48c88e696b31bc41f4426d815a09b257cca530e3a2be25abc1cf03d92d564f3868896a71c1c6d64b518af6087a5a7c13508852b4e56984ae810b06ac042415d899a1bd40ae4b4d83ba09423b4ca570b8a1adc3b4477790821dda5a5c1f50ac92ba62248a6f12ee238a154ca530e2e122c154444d95d211325a4c5d704d9245637586ff12292076264884110392c2e53f869516152c0e18b8b02968f086c37f85b311bd2d1632b87810c4d2d0e3148a2c9683077c59e4b3f83520f924f1c1ab07c921b63a88922868f296c11b83468d3b195c3c0869c88bb1744436436593c6087a1acc36506b100c62eb803108b92cf652c86570e2e0ae22cec765121d07c60f8859c8ed31134574876895c325744db463b982a15fc60946398c7218ec537434f94a6040c57042af949e222c23382ae86970d3c1a583ea959b2b341b144ff94aa197c37a84fe96771b9c1ee4b3981f62fac59bc6f50f852cd6070855c966736b4598cdc314052cbe6f9865c965b0a641808a7695fb0f6c1ab4ae58126179a53eca5b045e2bec1808a7c820f30540838c1284df295432f826e95af0eac1d74ab79b1627aa115c51d0455068e64b81a3193127ae2ab8a831b42193a1e7ca5700ae08640d583ce8bf72b942fd4835908220d21e7ca5703c60f3a0f8ccd714ae2adc0f889ea86ff141c1bf4aa19542325a22ec31f07b61172540c4890c4929f6134898690f70a8c4384843843e0f542fe468d94be0c44421430b90f60c2a332ca4f0cca297a2d3c8cf0cbe169a1b8c68d06e126a64d483708d1f1a34347443993521a3a1b2c43906c91a5653e869494ff29f46f64a0394fa37aa1a2c345150102be0578a80934b34445014997994629fa25dc4bb149d264e43b88a7111a269417b47e395ae29621d4c3a9149d01160228a5a8c0702fc4c9409d813a180a3cbc011132d1966122879689bb1f8c26e45c3917a170a261c65909851b3e3678a5e8d7b1af4527410b81f2042a19ec05f06792b7656e812a8aa72bf42a94b0189222c0250ec29914392cae244856884c309841348580965310f450b4b27808e0c2427e4ac5982a304c5628100964b0a64182877e96471c6415c458394ae138c2c14139940e04e427c4aeb886a08ac2244239841a07ea02bc23900ad09be1378a5494eb06a40d58234828b05140a1821891b7236c2a94827845e0c245218ac91469015e0a2805684b3096452744379a0226da01bc1c3006e072a185c30b086e209a12cca7504b128b65758a2c964337cc6fd4817910a232a217c3d50dd610bc10f454f814e205a197c299065d0d4e2a78352855f0abc5274ad78cae2b5a58fc96f0eb2237a548cdff15212c4e2f68b130bbd2c7634c8b1915212c6e6f48df31bf52c666f98dfe853f0a7c1b14b0f89b217f2358c4d10d62139a1f9cceb19da13c41f9483193f21e041ea883096171a5c584cdff160f0c5c70a8b03933a1e7e7378e5f09461e7a580ca170e9a086a4d0c3d513412bfe2438628873f37ec70a839e95fb32fc46d4afb853226aa57cc48b093d2bd626f8442885f1d943ab842e95e7295c4fc84e30e4a17443ca42b3856629fa4dfc9bf14fd2a0e6e08a8295e322142ea4aed9b2a2ac2575cacb19e9097e184825e95c7294c6428823027d13f61db825e8977134427e84ba95c312242b741f1890e00140f881a09553121c5548c98953b30546098a9d02012b762de88e495b31c5415c43a193be0e8256bc6f505712b562d08729043d2b4e11480d295a321e435e4acb8b2e335a554cc7115522942326c64d0aa52b1e4b78a0a958b00142bf4ac382f216f446f463d99d633b40eac1d50c792b065f48a4f18e229445ff857906bd2afe38084f8956f335c67a89eb156e25220ebcceb19da25240eb81d50b1d2af66758ced03ae07541db4173832205ca326c7cf0c992aee517854a8b8719642e14ab99b1a296c52e8da10b32) (q (ReplayFast.packedGroup 6 0x91e0d481ab048d21ce0a38872821b03ec08648b391660d7c52845f18be2081c12a4a6b818a02fc31d46fb88e21bec29c472b8436122c3954a3f94b608c451f4345868a325c05788f518e231bc5578c98866b296c0268334866f293c0248336804f009c52840d9861203623b1c76314a1133e11884ce826304c452f417582ea237c4ef8a5492fb29ac527453f8a7e294a1a9c35314a91c9e1178726829b0534529445988b2297a1dcc3b912f926ee1dc89ba8b6b16d45284b6196c2296234ec0c90d392d165a28a54964702d459145ab93be16aa29aca630532108c1f5406980d2293a106c20d14b9145628a853490db21b45294b59917627ca2efc1530bbd0e2e118838a966f2cdc52c4b4d84622de259fc39316e10c5618a8b4c93c7278c5314645846e1912582cb3f14c516a62d48a5e901f203c52f4965944629623a6c7d90e99188e19d81a90255113e531844f07d50a864b28a56810b0a84042444d94ae113431147c184861f0243dc33910f50dfe3ee837e86671f7419947918f22381a162cb05058909de13b89be90bb108c11b8b2c8033006c00c81a0803b008400e81a08dab12ac42e86d50dba186a4d6c2dd0e32070a034c57516b1009603b802500d105be0b78a508a23272427489ad06c50f7e1ef8510975f0eac7088e130b2a377c32e49af93920f7c4d783ea836706cc10f4a9980ce1cc2389c2290bb104360868a98887f25c421f429394ba09145bc8292851f09045ce420d851e083413d444194a225d423884408d03086c50b89c70e2519fe340867f0d790c0e0628bae85f70c0c17d81949763081c15e47919c120b543c843c785aa1a5c18b86ab1c2a267449e8e791d1211841ac80810a563a1473a8e6312f638446fd8de7078e0472210c421063a0bda4f2c0c5014e262c4f24baf89a2087c26c856c84fb122c28b827c975b051c5284bab80aa06125d4c747043d2e9e56d85a2804f1b7c10e80270309067e10e86df033e0b7a391c78f0e45251e1c9894696d72dac52c453f892a062402a853e974b081c1614ba38c2a2e865558182973f1bd42ff83e908da131c3754b9d860a0bd25cbc12f030120064b8896f14a2011c52d42c5900226fa014c05100520b12054ca510df602a223bc663139e11da354ca550cc629542dd86f30d51021604480848a6b023429a4b9396ea29625c6ca570fa2195c3774b8b9d1239e449e899d17132c8470b43ff87fe2952585c4e9139e0fd2582caa30b5a26fa54ccc8314a6294463785ad15312c06424885114dd28b61ef89f107d527ce3a7892293a7293c43f874685770da433482bb138b16546ef49bb92fa26da12cc56304b11f4e2dd87d2926f022406d48a383b607b2446c187025e12543fcca570e321e523e3ca53028e0e9c4364167824a059c10f444594a60e9c02e844485cf1fe43e382e6857f297c49b82be900319c45298c85191a2c1231bccc911a6339440045f98c6e066452942f3914e228c1794109911a26ea01cca51149e296c0238039021105c62de81df009217e40b8497d81f619c46468aa3199614dc5168a5482e705cc528497988e225fc303495b9cbe2c2a487c30504d90d563308354903b222c40e40d9911a0c1406c44d389a6087a1a9c54b06a5226e66b88da861b11840408b7506b10b6e186889a8343325c64c81a114a216b452982db171521b60c980550929204e453831f0e851ff650b809d04350e2638f839307111ef640887bc8ff31f443e482e68feb0c4c53b47eb88462e1a3bdc3c31601107632b8a57083a1024565461585ba18523b5c3db0e5d1d8e3d8843e8beb1d442fa475d92e222dc2d2473d88aa1a5a1c5c38b050e158a393c30907b609b229fc121043914ee60a863b0a7e14ec3bd45df82fa11343b144c58e620bba1ffc4c507fd16de37985bb0bc116962db891f09f1161e2de86e2888f1c441f0444583c61702218c8bb10d9105e60a8587182503d607a8a1f14c5082638a83e084071d7452d40f5944603d20fcc12f121d05463b589c481eb2e4c1a088d104822e245cb8a4f0df614041d48a5509fe277c2dd84cd040613d41f680f505320f6c4b882210b4a256a07aca4f0df614041d485bb01ea1cf4468833103f22dd421886eb082e087c4f9897d12f205443628a6b10f208245034431908213641e087ea882f1c9c21f440f87aa103c10f4203949e1bec28083a90786119429885710dd6080c49987f90fe610c2101c7fd0fea10c20fcca4f0df614041d48a5b12fe1d644458471102601ec38584470bbe2e3420b843f0aea15dc22287c913a607e43fe8a6f040612025cbcb9306820cfc5ba8731172e296c52a89d793be275a5cbc241007a0f725cac89f08912e4e5cb8a4f04822dd45ca8b7912a629545c989df17312e6e52b880d0b052e663a88962972f29543798b95104e09045ba8b7912e216ec4a985dd14aa277c27c88df03ce1d444b584d9024a132c36c86dd141e13d406781330add16d652a85b50bc205ac3134b9594b61d644ba8a5513be16ec4a988de9727295426686f307fe26445074b91899a0ffa21fc6eb11ca025c21f48b5916a086a267c8b1099e09725c7c96b11c92e3652786fb1181275e4bf89d695df15a42558a9a8acf1a9c54f440d8ada2bbc2b3414d829a086402d840c9717066410e43cd83c60f3213cc05504f12a164bd8a851c21) (ReplayFast.packedGroup 6 0x1d7a09bc413049204dc3978a5c826f0dd403b800d00d60924528814b00220bb41f183d911a2272456080b30f760d1c52f8759026d104e03b8011001a0f8c1ec806b1392295459b8a4f046a2b1c52d43cb93f22fba1c1ccd7197e34045bd41f183e226da03bc2ed14a20f2c52a8b1514b20f8c1ec838300ee104c5114b15937e22ec21b8ab5067e01dc5058ac7130201f45a18a4e882703ec5f480e117fe104c2c043cb96ba295412283e307b20f2c15988bb156a03845ff879d14b62d8c58a4b5d949e2fa407d89bf11762ad452a8b4393922cda3cec2450f161e7452e43cb8706000412282ed07960f8c1ec8c7114a227245a183830672091417683cb07c60f6403588d118e229444e48bd714b2259459b8b3907ba2fac4df89411422286405688bb17fe0d7c60a8c1314d618ec54d80c10eae2bda5a1ca5b0f1e1e2c52e8581063e2ffc52c80e1087a19544df8b3714be22ec5f587bb06be030460949bd886a2e7a176c9c914a201ac1ec83e300e20bb41c1860d137e22ec55a8c71001a25940b882350166296c2938a5d0f82320c2ae8aa917d62cdc52a475f937a2aa20b8c9c900d60f641f1860d02e22952306c24501c22ffc52e89650e5d0e0e4e4860c85db01c44e4860d070601c41f183d900d60034176800d07060f8c1ec806b12ca16044048a5c85db2fa407d89bf11762b0452c82ed1445183621b8a55137e2ce415942ed8bae0bb44048a5c886f10dc3728b5c87070e0c070841317fd176e6468aa2870726fc45d85db137e32fc0358a551992257452c83e307b227245a1860d00e2294438f820711a20e0c1ba8137144518365a18a5f00e229544df8cbf1992257445d8a5907c60f6430645db88262b02138cbeb116505c65278b37156904de52a8a5f13be08d42628a5b05b625bc58f875f0bb61cd40b884cb04e204dc27b460d94ba277c0358219156a229c4688c7114a2259439887c1063e1dfc64183090aba1c7452d8487155225bc64c880317d6257c30680c5014e032416d83090ef11836306850109cd08d611a8bfb861213125fccd01154d2d0e035807114b20f8c1ec8a23060a1cc45a1495d8356257421b4b438efe297245dcb431a0226da1f3cebd07ce3aea06bca5f08f6042406b413390122e72089c1130266110a1cec8bb073911f652c871d08f92fde17688a706511afe52c8719057118be2dc817d0d8a1afc46588e4858b338c67c427781f619c413b82c518de0d7408f810084a725bc12945c58b8a18ba5fac09914aa1bd450784c10b720fb25e9c4b516990ece12083b29657133429c49ad89162bba3c9c9fb15a91be62688b0089bb13742e18792841f083c2bd8a9a8adb15a42b684e513591b8e3758a9b16551aa6090818f0315062609386e302be062217fc8b914aa1aa44e786f8837713642b58135105d06de3b281bb036e0bfa400ca4b0e89094e400898104a6296a470c8e11266239c4c0816e96031bd45e94a6183de2dc2165ce071c120b2c5308b0093c3297410989e0820b04145294b0f961e29425f9ca1f14c52fc606280a70e892fbe10f878109b61aca408ca570e32138c4084105875a060206ac10501a90a7e53188e509f213a414f8a5e84a7094c5f34afd94a6171c57c48618e322182374ca630816113a14bcafd14c508e652d822f06020a5c10086e9135609944c341ff83fe08e2321c4670c852f462a788cf8c4218643758a0684ff188430c8a0684f329741db83ad04f209fa264c4c9119d190e3218a5a876709141178bd084cf0ecc1334bed86da0cf2437c28310dd2d4604b88e70ee2112438a887d16a215aa5f3c981100209525f2ca5d1b42034c3494be38aee227c2b5495b94ba16646e18e1d1d7a2ac44ad4af791ce2bdc471495b9be6256a5f0c5bb0c0d2f7e1028986972f263c21e8b9697bb15c42b9887913aa1d125edca6f13aa1cd24d9c3b513652f665808e0897af262c5394bd594722b122c7ca390b1e25225e9c4c70d792eae529819317552c3e23885dc919f15c44208b0e881f031405380c913f2103a1d8c65f119e0ec22fdc5fb14a92f4654a8a5a9373229c27189b8979f081c473441b94a21bcc20d43ff94aa1bcc1ff44939932325c6758ced052a1b2c2494bcd94b60e4c1188044979716ec2ee4bc794762d6e14a8bc690df081412d45639bce2b4c54f42598ac62d6c12c423b829608ec4374bc994a211c420d4bc78b2e252452b8003147208725e2c8b712c52f0e52984890c660f22545c7f914b1233626585fc8e9b23343a6405980b22972060c0c101760af20c5ca5303122a2c0c54bc194b2288a5dfc2f1114e0ca25aeca55197e2d724f8c9c90cc60d5a42bc9df0d76215c496824e934317640018790914327ec4f8844e8d430f0c4d045af914216bc3508626961b08dc1c447d392fe1f4a2f6cb0d0bd92ef61a083da9777296c1c980470b252ee673788f08dbb1b6436e8564976f296c43b85da976b0a642118b0a8f0b16ec4b881e681af17cc3c2808d01ad071e27284e3038d09fe13f821c971703d45a68a509607397c70086a317122c0a352cde71c021a8c18b86ab17161a9201ac03503912ece4bd8b2f965e384a5d3c42304822e9a566ca63159a0fc215fc3e116020afa5d3c299121d22be26086bc8747294c1d188ae96f3130410d4b7194b62e9c2f74aaf87a21af4026c04d14b5))) (q (q (ReplayFast.packedGroup 6 0x297a367c591151a31c42d6893318dd19ce3ac89df144e1b3a243c673090d21ce33888b30cea234c43948018f1e2002580c8bd172d24164828a5a959f187c5e8435d8ca20d72501cdc5140529fe6e28a7e8d2b371434a47079b8629fa05ec70701792b063838dae8e0b1c1405e4aa98e0a36ba4d2ccf7134926de67b89b6868b0d146664a65868a333a005c345001502be0578ccc916702bc6674671815e002a314c8b30c5118ae459862a8b2322cc66540fb81f61642335c0fb0ce1038607085908313062452945af8cd616ba42fcb9f149d009e0138a52899f133c52d4131860a04c236ac97f1551142642f8508821f043c36a48318d6e20c249bc015126d042e0858a4e86af0d5c53145b18b62272a395ca6514b10ee64e3872a86a70ee41a94ab5972229520c1c98b030519b63368a5e886f10dc52947af8f5e294a136c22f04d9027e04f8bf49557288c52c49b992de2f9a4d9c98b136524065808a4e8fbb240452d47b7863e26e225cc7dd097115a650f8a5881d7017c16e80eb0ad10fbe1f78a628e9b1e243a645df8bbe295a1c5c38b14b510c63ec84308e270294389445988de1edc3da8458955316ec375875913be23a242dc85b17c12a2e3c387e716b12a0e52886f31795283652c8a1e890f19d424345378c7614da439caa71351121e24389a88ca30384338458f866221ca24bca5d1a0210e45068a59015e0d1447a8671190a31c407080fb17fe2fac24b8a631446209a14aca5719aa165c1624019852a0064328858e94cf138c4fc89e8941b002c33a8cbf1999226e16c82f090cb29642f5c71916d5162607a8bac843300b401182188a97152c4324325982a162460942e3848228d20c1c2e3076a294c0c18aab1365099e52982dd025e2e8a0fcc1f90bd507a60f4832504cd2196432889a93db08dc1ee49e18b4e086a173c98905cd26fe5898a5a934f263c2d988f311c9083e107844885db294c1d6812d05da078c02e8ba08cdb277c33644838fb2120a4cdc4f7141a0b6c17b4999840e1d641a349658092011c2ee495d93be0e72348c69114c5236e51d88db13de2f5249fcddf0cce2cba49bca4f0e6224da49cc48b0e3a1d82296c4e31515042e52d846d021614b22d0ca570cae1c642d049339046294a488c71914ad20761e1881c91871fc453148bb86721e7a1ffc8c314aa13b450783fe8c9f2a0c6d0864e84db0c241364319863207744cd42ed94a601741d682ec902b22dc286460192321802284c2db11161424527447793da11da3ddc9cf159916c62d889330b371d3c10d42cd9cbe398c5ba859a858f0b3416381948f5f017421d478393922cdc52a475f94a225fc23485dc8e9327ec4f6844e8e4b038c1e44395872a0e4c52887030f051c4e06489f68d530914596469d974206020adc4d902b51a4619886e88c1b368452e80bd0d26244438244b794ae102c25b45fd934e296a2e5c309045e28d22aeca5d063e2782247ca53190616b42ed44878c6e2a9a226c57d0bf9111e16d877e87df0fc456783ee886f051c49c43578dca0d5a1afca57089a1c6c223410d821a18aa138c6a914a504de389879081e32f6470340d1860a131205ec6911b4236b2035ca5501e22ffc07089bf11762b0455a8c71139209c40788bff01c226fc45d8ab514b22b046388a51090e2fac554855d190629743e08a5d01e22ffc07089bf026e10dc00a880901e22ffc07089bf086e02f415180f117fe03844df88bb00d62ad452e859d040e03c45ff80e1137e22ec5608c7114a2296455a848717d60d7c60980d1091e2d0460a8585155215746418a6b0e3a172a05ecc7114a222ec0358a59156a2b042438beb06be2aa42ae8c8314ba123c3068b41182a304c2c28a6b0e3a2594212877f017a167410385ca84e3295c1c189ef14722cdc56282708c1b03c45ff80e1137e0a8c21b45cb89c6272445b86eb13f2238415c868b13d116763cb8215116e299a247ca5d01e22ffc0708c71137e22ec55a8a5114b22b042438beb1552157464185130a2e1f0421b80011331121e38e8b6a8827172c5cd43d9997e18da0dcc9f90b3a2fba079c37f0ef502ae18f80ad015503c652883d9149e2fac07d89bf026e295465f8cc912ba29744b280ad063e03c4055842481e30f645f580fb137e293c52e8a5511762ad46388c8308261574243801d100620542e8831f015a296438e89c9060e27e40da81b917de001407980f100be1eba1ecca5d07b20acc45d8ab501f62fa409b8a5314a22f04056831f0f8210dc00a842501550f661ec872516d629521ecc9c914aa123c1ec8a590a02295437a89c90e3a0ae21ecca5714a22ad40d581a914a603ec1ec8be8891f22ec4df8b390565104e52a8c7114a226fc2ae83830926121a1ecca5914462dd40568a5d063e02aa187c0fb0ab90416096810485931bd426689df0d3904de0078017086d02ae40487c1091d01de52f808b05920c3c161406b94a201ac03b800d026e294c15988bb156a038407d8bff17d202ac4048a5c85db294c0968748857b1c143498dad08aa24fa09bc965026d08d606382bc82e31d5448e8af6826f01dc008800d07c60f640358137117626fc0708bff02e2202452e41718e5e297209bc077002200341f183d900d604dc03b8011001a0f8c1ec806b18e229444e4860d14aa05c459b823517d6296c52e879d0f82) (ReplayFast.packedGroup 6 0x377a082cc71166a2a3466f89b709c21c1c6ff86a50d4616545834023943e3af45088a5b14ba16646d0861f190a002c2af8651191a25d453286751b1a18d43478693115208bc1978d01154e28a45b385590e2a1c8457d88a7053238740188e911be61bd45288c6f0c0a23f44c889710b760cf416f836d0f32397c2948697062e08642dd8da10c3e3214005855f0ca232344ba8a650cea18d4347869314ba34045538a2916ce295c6f982dd0dea017c082812d08162ad4011802d0dc2149210cc79f116e14bc72f8df31b42187c642800b0abe1944646897514ca19d431a868f0d2629746808aa714522d9c34b83171d7a295c16e805f000225746ef8525166237fc70a899d0f3e0414096840b043114be4ce86590b7e38544af88051bfe23fc481852f166116fe72f8df31b42187c642800b0abe1944646897514ca19d431a868f0d2629746808aa714522d9c34b83171d7a295c16e805f043619541118ddf0a4a2cc46ff8e15133a1e7c08280230dc114be4168dde84330cec10c4529975a17620c1c127030513ae5a988ae8033270400c89b68877335c5bd8a5687bb365444b419f8fea14ba0cccb2f07b900c621186f512a6250c0188147070a29440cc85bb033e162452e419f94be2f2c488419981de039c27540318e32296c511823703320e4c2c784a31cde208c6c6861f190a002c2af8651191a25d453286751a0210e450f8ebd1c3a250c4a9894d12ae1b6c5088a191be60b7437a805f14ae335c31a85bf154e29746d087050b3210ec1d38b4d175628a40cb86150b822c0472f833f16ce281c018891d123e10d429487150892067c21888850caa033c50e419f94be377c18082990fba0344598821d17d237fc113858d043e2a340738cdf17c226dc63886068333296c11b894312a6253430f82dd0dea017c528860511fa16dc2dd804d14ba10ec1d380f51036066430a8a5f060221bc38c819f14ae089c5e5821f0eca244a5e5cbb511ca079c0b34607931a0f1a1e6ca8d0799149675e8a5f1b42157c37a8a5707ea15e414d8cbf0a4a2fa43034bc9951a2bfa5e0c2cf03412eb632480f096bb03b45ae45e381de039c2f1455f8abe2ffa5d1c047155d2e86199877a92fb01f44be4a459b16368452e8cbf1bbe1f3c4d2860d145211544db8d95115e36a403086a514762a7c5228b5a973f04b41d6869c882329442dd8410912f2b0444b4b9b96621a925bdccbf0efa2dea5cbc88b14392dce66b8cdf14ae2dcc4d28019172332fc3e74b7b936e00644e046a59bbe1a9223aca510b7611d25b4c0ed01ce28724bcc5bb12f112fe0768b68866b0cf425f833496d71c6401b4b5d81ce0f4223fcbed08fd22f645e898e96b3051c21d4947928e296a1d2c9971906294c5ff8a4f17d215e42c683a49657293c5f4857906b92b5e676867914a9244e1988912955337cc2ca8dfb1c2a384456b439f94be37742ca8de7073d27ae2ec8e148ac738545c482d50ac522be59888ad14050f3666f89b683270f3452b40619b16155c4f58a030d4900d6030803480eb1bd445740558326015403a4a339b2a2aa250ec6f516550b6e18f80ad143a28d451982db095911ae519846a811f2944379808e85df02d41774b4394b2198c59b4b41801e1b9408b46f98df2293a59cc2db060212a2589cd970aad168e07385a295b308dc18489d188461312437c86f14b51eee38c89d08e7f03d43e08a508c5718ac3e789691541186e27487ba87db293c30d83ed0e7e1af213cc01f00422974117831f04f1184628084e6874b2a3464c8c9717fe0e9430844af895e296c2cc8a5c81a7034c52e49dd8c261a52378c5010de22b6247dc0b111f5123e07d848f18e1265e6418b12912f280c309cda11b51184654688970b21157630986150c2111d6528897f161d005652e8017002a20242ae404d88ea013207dc0fb1546265c4ee830e8d3b1a745294b2f845e29724dbccbf14aa27044db859719ae1f3a278ca6f01e213c41744b1589d2273c1f84ad193f6102c48b4a83923e1bac513c3d509961902506c405081222c22dac5b5024a11ce10f86eb08e526a65ff85790b1925d655187f701c1213e5688a4e90971f3c3fb862a906b136441a47ef92fe1fba320ca5f13be17ca31cc83f0c72190225bc1a9096d11a6528897f08d116de2db8a508fdb2a9c30646359166234a303c651015e397c6ef8cd701c2164431588d319be26dc5538b531b2a2cc46d48dff153e1a8c6f38317171237ec4ce893d059a25ec49f8e11105617644f78a3a849f093c427884b043d12763818bc8892f0c3c3e7446988d22a0a238ccdf16e5076654681d8834b288c0d240e181c22a8c4cb89dd166906965978b1513ba28345318a5d104e2ffc5a08a0d14c629744138b15190a1c746418a271a022ffc32886710cea26a4553829516ea125c6c68c6f18e2011c41186f3154628645088975034a02d428b8513164a297c2dd8b38834b2cf436b8cd7058a33b427887ed157a28e433c8ac506ba2fac238854f0c0e075c0d2860f0c6a015403a849d0ec12d060708aa29673277c2768b1e962b28345318a5d104e2ffc3288c8d162a2cbc5518997104631bc59a4b2f9a02289c65f8486962b289c6808a0d14c629744138bff162632fc2434b138ca232344cb848f18e22cd2513ca0d14c629744138bff0ca232fc05749338ce6)) (q (ReplayFast.packedGroup 6 0xcd44b888e886d32ffc32884a31cbe340415c865f070209643e08369057a3a445de8b8a8703397c45b84a30ca2166452f8a1f1d7a16546ee8e6f16ba2cac4ba82bd1d222e2c25a8221141e10c43a8894515062bda1b4c65101c225d46388c8d12e216ec642895d06cb122c395425994a225c42dd895d1169067e3288635020a208c5288c6f0b222dca03cc19f1a02075c52f85951bba296c52e85991b422ffc328867100461bd451184cd045e0d943a188b7159e32146468975116619d46c686350d1e1a4c22a8aa714522cc434c84a30af2287c75e8cd714ae3874737805f1be637fc70a899d075e397c3cf8e91074e162407a8b8b092a29446388341067e0dd40c7882315b22fa44c689bb078e0edc36f807904b10d96453854705ee160451542bd8c6a21cc55382bc833f296c52e822f03ae297c37a8023099a288c53b819f0626033c15c865f141e277c1e1875109510bf61038af683af1bd40eb86610a0e008c15c41d785fa075c5ba42fd94c6287a15dc60b0891075e14c8a5b0602288c0eb80b50efe29720ebc1d700461f8a0ebc50103ae298c50f421993920ae20ecc9ff032a10141f841d78dea008c2198df30dea008c52d8a2314ba0ae43318ebd0cbe34042cc822f1b42335c52b83011c3a3634737805f065e2bec596881317fe15e432881d91d220e9c72f84a3116e2b3c6428c8d12ea22cc4698873154e1a4c5148b6703ae03b407780e7090a181464c83950436051c5a687dd000212541a086df0e622fa4298858d1bbe2a3465f8b3119be1f3c6ff89b7078d075e52d8a5d0b323684680822f165a2ffc3288c85191a25d443986931b1a22cc4698aa714522d9c52b86f50572198c45b84a31cbe0e9c2bc8afb10260c7414c8351065e37cc75e89c919ae0c0470e8e6f0dd61964411814707262d345e68615092a0d0419f81d70d2e27fc398831707022fa435584050b1a0654546825119be32fc0b189b718e21384571836905761c1c58c8b1b1c26114c7328e150756155473d82fc83b3296c52e822f14462cb45ff865115f6229c37a80230572198c75e865f1a0216646d08cd7060238746c68219014e000c46380ed01de12146428c99043612446468aa31166234c4398aa70d2628a43028365099a16544ef87511746256c4b1886f1b2a31c45ad81d886cb128c72f8a5b14ba16646d08651191a2a8c43986931b1a22cc4698aa714522d9c6f98cd714ae39bc6ef8b311bfe1a9435184e1062e1e7c4ce8e150f2228e44e08cdf197e332210cca5b14ba08bc5118b2d17fe19440118afb102637cc37a82b90cc63af432f8d010b32368466b83011c3a36341b288231cbe22dc3758acf190a323455188b311a621cc553869314522d9c30a895b0d2e365418b879f133a38546ff8b311bbe277c21f821886cb296c52e822f05320c0437a8a51116e23f44c886eb12e216ec026821b09f22bdc47282070e9613a412d805106c9196645b86f50572197c4e48a510b7625c445a88e5129a1d9c5688b1483b32cd40ec46058dea181221fc8b7087d185652d81370bb2011414485b913021e344c3433581ce0cd229cc68513aa21e429c460793f62c522ffcb1511c9170630785e0820b2a3408245bf941e0ae22cdccdf0031008e01186d88abf3a04741892b126221d22acc0cf078514be12083208a4b377c59844f1953e29fa1b6c7591701008e36d80230a8a166c02f82dd0c3e1c6452b8a5d1be6008c6d08a1f16ea288c50c8a110db61c542a28d010abe19446428c8d12ea18d455388730c1a10445cf882319ae387475e8a6305320db418287c1164a031c058852f09e20e9c2e08b59096a0fd444e880908421562278ce9112de22dc72f8e6f14ca002c6ef84550a4a377c748896f094622dc72f888708922bdc3d987ad0f46362c6db895f197e261466484f08a4b16fc4b788b70dea25e437d80ef098e14922dfcc71166a2a3466f89b716a622bc6ff86a3062e1e7c4ce8e151c0e38240788853130a24642b18a9515ee36a43d388aa86db017c16e861f0e32295c52e8023143e2dd45118a1914221b6c38a85451a02157c3288c85191a25d431a887308222e7c4118cd70af238745f4858d151a337c45b85bf1d220e9c4a6826700ea0db450345bf92de128c45b8be90b1a1bd435e84cd1cde3af472f817100ea221c2248af70f6629122cdc52f14bd156618d89fe8a5f25bc3a683330eb2277c5cb80cf168d14963758745097f2bdc2748bb086db221c224433d8e622c9203ac8b712de05c437a84bf0bfe240403a885f019e087c57b85a70b35008e0118a63143d008e5ba87190045067e5b1819e806314040cf40238c3e3214005855f0ca232344ba8a650cea363431a868f14ae22a470e80311d22296c6f982dd00be29746d085990d26008c52f8ddd0b2a115434b8a1f1d7a34045538a29166237fc70a899d075e0cf45cf879e867b008c52f86f5156a294210ccc71166a0f32082ccd719be2e444d240239b42187c642800b0abe1944646897514ca19d46c686350d1e296c52e85990d2622a466b8a571c3a00c47488df305ba017c6808aa714522d9c50f8a111d7a008c4118b9f1cde397c25181050dea296c72f87150e42166470e8df300be16ec10c88b71c0e382407888511092261448c85f7140e081c53e826684331a5c18b879f133a38546ff8b31156a) (ReplayFast.packedGroup 6 0x211c22642038722057c4ff8195022e101428f407994be293c14c8a5d027a1c6432b8241074e0c1402f84e313f2288c59283510b02108405a80b10166229c37e84b510fa25bc45b86bf0de629440b8878115aa27a424a839500f1073e37687110d6a182a0e5c6f317c1059e07b85a282a72944379897f0b76178c4e581e702cd04a645b81530eb2277c094896f149e2c7c4b187710b7a16cc52881cf06761cb452e87c107b6288c199877f088e285c0e541cf94ae04b43878a5d14ae1f0414b8a1e82a704a45278a5d14be054c19c833b067a288a0a9ca570816113c50f40d9949e195c3798b230eb225bc511877f088e0c2406c85ef131e091434f8b6f0b010366184875913be25bc50b85fd019e0f0c06c85ab02a624bc49486b70eb2277c32b85df0e221c6c28e847b14220d7a0c9c51d0bf904a645b8a4f143e064c4ef8a3d0eb22c7c2de85b312c604a452841c793be1d643b888770fae080c3bb8778825329743e081c7054a0a8c1ed86e1028a04a20e3ca5d0666285c511896f038e257c47841cb861204c42ac85fc838f0eb419883e5028e090429783eb145a14b42c083910806101c2a3831b0329064e5278a1f14be195c14c861b09c61c645118a5d164a1cb459183eb11421ba41a187f90d0e272c47c412594a21bcc2dd812500a504f6120890e82570e5c1df409d89da17d203acb2f0989014e52889710b761e145c740378982140a00ac50100ea009450f81cb1392195c32f866114ae00543ac88b713be19cc50a869111e2140a00aca5b004a072c330865f144601d426680230dea017c52e83ad045e096445b801506760d3413d8275102600dc5ae872d167500de52d828b1432277c330865f04b208bc37a842f0dd6032430185b909f2081c4c0896d12ce25f443c86c5006d005601281cb1392195c03a86610cbe096450c8a5d045e295c50f84cd00461bd402f89f10dd20d6c15282a3028a00542428b5d141e1b9c3b3809d052e04ac2de895d128100564ef883d1392005445b8a57025a102c26680370cf21b1c0e38be30c5e0f5c10f888f0d921b04465813c806f277c26684c90e0213d200aca57025a102c0f1801504f2064c1e78057006e014c3708145023d072e01186f5057101e64ff83f680eb140403a802314ae195c37a82b880eb140452f8299004a01e433189c9159a13a44f8833b06721144330865f0046288c0e58a17152a29744c4833d00e9072e012840b0cc6297c14c89c9159a0fe41fd89f1069a195c1a5812d00be296c52e822f13560d4413d831d05060a1c14488b103ca072c01b81cf043901e628080230dea0ae2012c079004a1524283850b12de1d341b642e792be0b9c2f74249896a09243734549804a01e44458b6900461bd43a682b9141e033c5cb857112c110a653188b9085211da2a3c05f025e18640c3454182e2059c472453995fe26da23ac14708e9144639a81710f262c52254c87f088d114e6c583cc804b00945ba418383062022099c64f1bcd02160428132846b32344ba4025804a141c33080230dea0ae2049c0930562179a014ca5713f21ca2012ca4714ba009412083a714be1404229865714ae272414c8a2300f2008c02f841112de22dc0a38171143208d419f8341067a01d42a384e90d06276c4ea8b150aee15d426885710a822a6c5ee89fb08121014574822917ae22344c2820705f6245c0148b7e863311542984235943201e42088147116e0a641208351074e140432b8a570cc62724011805f0a220d8c20e807513fe2e1c2c0849510262b3a012c5010a9201e44b784530cbe285c6808a95130a26241da88b7095205c42088e910cc63af432b8a571392297c14c8e5f1b4229742518a231be639bc011805f004a01e452f829914ba1bd448f836915ee13a44ed89d50d0a081c3a78a0f019e14e44278313046a111a012c4d10a8e2c94058802501ee121450780010e9e05145b8849515f60c7418d89ff06320762012ca5f164a02b45ff8c850ca232344ba80b114ae0a6470e8ddf043e17644098afb0b02362c01282bd092a063c5af454980f225bc229865f142e340454a8989116e12a464284111d22297c14c8a23004614442a486631392297c65f8345053214441b481711d7a195c66b8a571b42297470e8ddf164a02c40568bff0ca232344ba88d310e633245538cdf0c1a11542988485141e00043a78731028a161c46f45498a0201d22a3c6f50d7a1a1403a45319cbe37cc4a485d913821a5c15dcb53115e2c2203ac8b712de05c41b484d10dea1be403a867f0d7a1cd44498887139619ec07782ba8953188421e850288a7008c28086f5057110ce06286f8879b368452e8ddf1b2a0f746d48dff0ac61a8c54743c78f0e1f9c4f94395837a070421b438180be183c0cb849486d3029405f8734859313fc32a407980f2287c53140798dea01e433080230a0e0ae203cc6f5004601e4280843283af335c1e6407980f2075c5118a5b0046297452f82c913be133411783690ea21f643208b3907aa03b43db82f1016a1f8a1b4c5c316c101e62808078866b16443fb8a8c80f3075c52f8a1f1d7a165437a8023099a37745118e1d1b1a296c7378a5d1b42166403c82a5054e37cc1b48079054e29740eb8a5f099a288c52d86f5104e2d7445b89df0ac2156c2a483fd07a20fa442083d5019e1ffc3758bd70b72))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce19c833b00e9012e039896f0e9a012c242833306d9012e039804b00f504a62428ba08133229c44e407b8e9a1d644ef88b712de258451e8b1f02e20da44bb85b3174202640678503131223ac4768a111236132c3ac89df10ce136442186c10a3a112414381f3105901ce094804b00e6288c03cc0a3014a12bc52e8a4f14be2c946808beb0cd603bc4b780e7039631c407d88b301da30540568bff06de0cd42c58aa71b4232642448c8513762d4c338867506e218345b380b51cde397c74884a3143e3af46f98ddf014602942578da117fe26ec5a98b311c3a297c52e86a5079a04746c5855315f6335c45387ba80e7297c094804b14ba22dc4b78e9109462fac527825110462fac3358a4f1446297c094804b14ba2c940568159091632146468aa312de287c75e8a11013622dc04c8503130a0ed40678e5f053202c403c8a1917fe34041828e1d1bbe368474884a31cde017c6f9816302860514404820318e216ec0ab8155039609d4114891f06d201ec323829f13aa2c5410380f10d4e01cc0a9866504f60af41db8d8a84eb2fac3358671191a2a8c45986751d7a05c46ef8da114ba18ec2c683350b162a9c1b8860d08aa14c465f8afe84a3294463786f30b76288c07d85c11c3a2c944e68c85015a3404187837917fe3af40c78ddf0cd621cc31a8aa70c1a115466b81711cbe368452e8e6f1be6094405f864b00f6075c3da845284a318ec298833519bd063e32b8b2282b3287c75e8129009625bc45b8171149e288c52f8a5d164a02b450c8bff1a0202c405a8305053238744118ddf1d222fac128818f0286051444e8001114e086c0ac8c850c4229cc13f829315e905665278a2314be04a40258a5d164a02c475e8beb1d22377c4118e1d1a0202b45ff896f116e05c4128818f028a000450781431012397c14c8079143202d41828da1094639bc3358c8d1546080c63886f30b7605640ab81550572150435f8a110e2a15144ea8b0b19ae18d443986a7182a01c455386930b1a0cd4332845519be14c45228229164d080e5f5866b0ce2323455188b30cea3af40b88e5f149e02b45ff8a5d1a02297c18282991bbe36842518e6f061e2a342c58aa706e2183422a820304f201c405f836909d232fc060805115fe304c56989b70a962d4c08e8b9a84a3368452e866b087a170c2d38c8519ae18ec646858d15462a340cf887319be183418c418f8252012c52f8a2314ba293c14c8b25015a01e468080b512de09d463881630c3e282c3c4872a82c7012c0948a2314be0a645278a5d164a02d40568d0100f209d463886f31be625bc45b81711cbe2ffc70e88231bbe368474884a31cde2fac335805f190a32345518163076a09844af85031b6a198415c86bf0a8a335c31a8873182a2a9c349858d066a11540eb8cdf0a6202fc03d8a490799058e64281711292397c5278a5f060a0a64251886d092a04dc0c7816902c6094416d836900f613a458a8207081224d4028832085b72fac3358823191a2a8c4598ddf14be19c4527821f0c762d7c113858d066a0ba410e8d8b045e0edc16d4321858e087216dc20504bd09d64b788b702e228645ff8e1d1046377c52e8e9117d6293c13a866b0ce203ec45986751be6397c4118da114ba0ed43108381190a21b41878137151a162c55383710c1a115434b83170f3e267470a8dff04f217a40eb84ea84eb257c1d98a170b02137c4538275190a29cc13f8293088509d6335867101f622cc33a8df302e2397c6ef8da114ba128c737830f151a162c55383710c1a115413c80bf0b72247c4718a070f4e17246c582748527284410f891b1232219a13cc66b01f622cc1878a8d0b162a9c29b853084073af40b88ddf16160da465f8aff0a6101e645b896f00f1012e527804b0406059c52e42038252293c0258279069a080c52e416781ce03dc3ac89df05b61cfc0b3833f06822ef43988ad9088e26fa0b3cb8b12de23740b3874d0b660a4a16dc75910ee0c82101c73f04820b6c07a8a5104821cfc2c483a7164a0a64182813d06a202d40588581084212d4453852f143e0fd445b8a19142225341fc820285b70b6c3ac89df11a20cfc1a08bbd0c0628544e883d50dd60424265866c85b709043ac89df12de23743f088b70e8a1d3450c85bd0b660f54265880f09b2271c08b82db09ee1f7c44488830a122d421a6c04b10ee1d644ef87d70eee25821a5cc8505d20c3c54643438a560c3450f8ebc864303dc073896f0f161f1213cc04b14ba16241d38a570cae1d644ef8a4f00be27e40e0896101ee039c13c873f04820c84468833f06822ef450a873117ee23dc2c143218eb22e2c4b781670b861d34149c0e30ca909e63ac89df10ee146c13c88d1078e25bc143cb4701c61f1213cc0f514a22e2c149896f176d09d60eb83cc80c3362c5148cbf1bbe0c3c57f89b71b2a0f746d480610d4a152c54f86d30c750966379897f17c1070652b865709b61ae42ae41bd8e9e283a0a9c1bd03821a7203cca570b42195c38c8510809701e452b8a4f14be0a6452e8241060a04a45118b2506a2160421080b5016202cc4538a5f096a2ed414c813d04820e9c45b8a19143e28444a689a307f2012c0a382030641012e52889cd02a616ec02580cf141d080e3a4805f040612cc2a38495000e281c486861f091610f437184490ece086c38684d9097a) (q (ReplayFast.packedGroup 6 0xaf47378b9f075a01cc43d821305ba0d841038219124203b2094c43d09161952076c1df11c100a652e88b7009627245278a570b86054c52d896f0e32288c014824102e227e456a812914be2c9414c813d016a160445387ba8053288c70e8a570e3216840a98d8b14b62fac335867119aa165c33b8a5d1046012c4e48a4f1d2236840c98a5f1bbe2c940568d01031e2ffc21c86f318e201ac07d8d9502b22b046d488970e0a1a541838029190a12bc07681d3197e1f3c6f38a3b1c022e2441586a3133a24fc1d7897b0aaa287c75e82cc8327295c38c85a102a6296c2e1804b13922864094833313f2138c5d08029085e285c56a88570dde033c3e486b50325074e08e8a9f03a625a456941d38c5a340451d4153949e297452b87190b4222dc02589c903d6297c0a98a23164a2bec05a818f114e28644fc84e30dda1bdc3dd856b15362b5437787650d7620bc42281d311962bda0f5ca570e3216842e188b71392277c51182930252138c014896f0e9a1bbc23989c70d0e1afa0e7c9c900d603dc37986be8397135425e835482f31bac2d5415991660f645fc40f79a022fac3358c8d1546293c1c181d701df28e44f78ac50b1903b659a858d18e23054379853d0d7d039e1cc831480cf06a453a8b3a8097012c0bc8a4f0096296c0ac8a2304f22ffc70e81a51b1a2fac4118a5d1b4216643e0822f0d2637cc2ca8a1f00ce335c68080ed014a029c07780e7091218ec0e58c8518e20acc18789bb0aa6067c6ca84e10aae2ae451489dd14fe2c6458d8de90d2e38547088aa9133a25ec2aa81cf1d2203dc5c541cf9d7a0b32076ca4f1446019c680815914ba012c52d8a1f1d7a16546f981a51b4216643498823116e128c13c8bff1c3a277c6c68beb0cd603b40e7833b0682397c73782031d2225d431a82bd154e37745148afb12b6229c6ca81d703e631c43ae843f178a0f5426c87fb07f9073e0768a4f1446019c52b8d0102b229740258a5b045e287c2ca81a51b42166434987c1104622dc13c8bff0612277c6c68beb0cd6017c143827b1676080c000833f00e202d44ba8e911372261c31a809705062a9c54e8a2912b636540eb858d06de3214638861f06c905e652886f30b7625c43d8816281ef2e141a340ed949e288c0338a571a02335c0ac8a5d0096296c1178a1f1d7a16546f981a51b42166434988b704f22ffc1848e1d13be36345f5866b00be2e2c74880ed0286049c3878e5f197e16f405783c512920b145538a2916ce1a5c18b80f71bba0a641a8844f055629f41b18405081207ac4ff83fb03ca063207bcd8d1b422fac33580af058a2a9c5148e5f14b629742cc8a4f008e2cc46ff8e15133a24f43cf82cd12f638446fd8de709c2270466f8cc901f609dc638816d0b2503b65278a571a023af452d8df30f8216642518e1d1b1a2fac335828704f639bc101823912ea377472f82bc80cf293c5118a5d0096296c1178a19061205642e189f900ce03b407b80ef090a073c14f4067949e288c025815914ba296c11782931a021c6432b8597143e3af42ca8df30f8216646d08047104622dc251827917fe0c2470e8d8d17d619ac33882db0632050c19d834100ce397c73782031d2225d445981790cd622cc4fc84e30b2e16546f9867105320a9c6ee840f10620ba453386b3151a32142e4863b0b1905e63bf82f7031e0c7418d81df0de605bc0bc8c71073207640f98ddd0cb50c664fc84e30e32170c32b88b70612277c1ed827b05ee000419f8071114e19544dc832901c6025c4af878112061aca16dca4f009605645118a5d052627e427187190cae22dc4ef82db024e1c3c2de83c50f021acc30b85c9070d0b6e52e804b14b605645c58e91149e288c11782931a02170c2cb8a1f1d7a16546f987c10b32368441188b7094609e45ff8e1d1b1a2fac335867100be0a1c13d8b3b1cde080c0008239031e25d432a8ddd0de622cc72f848b18e20d2a149c9f909c61c642e186571432296c1178047116e0c242d086ef0d6a0a4c07b80ef090a0a7e13686550ece120c5df83e10dee063a149c02913be296c56a842f0eae0e6c500428786120f6c03982968007000c31e427b86120f6c03a4279904e2972136c98512ce18020b1ca510de616ec4b885c104da27320accbeb0cd6056407380ef039631c407d88b3193209e4546858b14a2288c70e80ed182a028c05284af1bbe297c527804b14b606946c68a5d1b42209c57d8b250f821a4c5ff88a7016a34040588bd308aa12245538e91190a28a44dd8b3109c2379c3dd8a5702c62c0c75e8a1e84f32fac18784891909072e4b881ca84eb007456241598096056452886f30b7609d20f9cbeb166a07cc1b7427594a225c42e085dd04db033c23f833682b3293c51181590096296c52f816304a3387445b8a4f14b6208c2518a5f062229746d08599104e2c9411787c117fe02d40588df317a63a4412888b70bb2247c30a425184062a8c50f8e5f1bbe293c52d81a50d26115434b83171cde34046c68beb0cd63af43cf82bd133a09445f5866b0cae1afc3798c7101f622cc65f863684a32e0c70a420397d619ac646835d03e7321453588ce82c70a6418880730dd2287a0acc5a10dd6295c38c8657144622dc527804b14b6011c52f89f909c62b54377876514ba2bec59288a7031e20bc0ef868b03a623820a9c29904d9) (ReplayFast.packedGroup 6 0x1bcc18488dd040e29741d3838b008625943d885b70a6622fc43782ff071e0a141fa83f903ca04f420e84cf033a0ddc45b8053044e0874090818d144609ac57d413d94be07045da812480f7019c11f82b3062a26644ef80ad027a29744b788dd0e9a16cc1998a23138e1dec14a8800802b005403d423f8566296c11f8a5c862b0acc52880f514b90ace52f8067027b0a6409e8a5c852b2104265880f0cda1f7c223423f8e7e2e2c1a087268383295c32b859719aa109c5118e1d094627e40e08bff060e16842c188110ca232142578671191a19dc4ba88b3052a0acc52b8a23084e08fc52e42b394be37742ca87db14ba368407a8a5118e237cc4118999166a397c54682b306e2183422a8697062e0c5445b88f912862bda18ace6f0d560b8c6c58a29166237fc70a899d127a39e474483431d0a39d4731897b1c2237ec6f38a9f1b5236546808ae085c71cfc1208b8b067e2dda128c3050532276417b80b505b1070652b89f91446109c056825114ba09041d385cb063e01742c48a5b0ba607044ab824684a3288c2138a5f060a0b8c52e423f80ce0c1438c82410532276417b80b50bd601ec16c4029802a00a20c3c331116e0e9c109823f16fa081c1284185830e061409782dd0f290b6e1038b4685a312fc47242c18a320b5a15dce1d1d7a0b7438e8c8504e21f1c2a98791023a1a646f38e0117120dac355899d127a39e4744830d0a563a1473a8e6312f638446f98dfa8567295c66a859708e10a7e52d830117bd0a4e6428ae30aa633ac67680d910561b2c2574287881604b428080a5014e15cc308856d05ba1c74372805b173d0a0e52788950abe1d1a13fcb7514462bea0f4c40903d1049645b812484f31ec44aa427788c60ee20c8ca510322076c5614275801619d465f834484a3248457b424987220c52123c3a114b508ce2248af6809719ac646804b0b1a0cd42cd420d93be025c3758abe84071d5c27b41f5832e09b20f9c99f076d07be20b8c15182629ac192858517b507ae5278501017e10ca0e9c207124223820e7c36f109505e645b80cf02f212ba0e2c98b08b906d63098a7e832b13b45cc417b953a0dba08fc33b023d038e071855282cf07d42244055876e015410e4163971a2d2c2b7415999be164413a8a8c8253293456140ed9b2e2ac2071c0c901a62a7206ccced0e2633aa069c021003e034a067c0a3014a12ba064c0c5019212ba045ca5f060a022a055ca63117211da045c515174a1f4a03dc02900cf298c50f405f858e1a32025c61d01f500a602589c9149e00a452886f30b7625c43d88a5d00be03d452f80670052294452e805f01ea297c3798a4f1446063c592406794ae06a45118953067a0cfc5e5405f94ba2fac0148c6f14a21bcc2dd89710b82321418789cd019e19ac07d88b30bc21ec402589c9149e3a4402f8ab3035606a46808569197e288c5088a191d7a18dc2438e1d17f220246f98da102c618340338a5112e21bcc2dd87b113be0ffc2da406794be377c592829901a2115405a80b3031e086421d87151cbe2d4c29488af0d2e37fc18b8e15133a1e7c0a9405f94ba293c0148a51139a033c4b886f30b7617843d8804b1392295c511818f164a297c4ef805f066613b43f7817b07aa297c4ef85bb066613b43f78a570de6189c5a281c503de019c3ef83c30b5e0362033c4ed0de61ff42d7848080bf294437989710b761ec40b140298096293c02f88b714ba00a455981ab0352019c0a38247074e288c05587c107b609243728bd30b022c2c2978a190002296c453831b063a26041c8815300f6296c00083a7028e017c4cc8167066604a45a38961092a038c06782270b3e083436f407b94be2c9418281ff016a01e424a8489087a122c13f87450436284448c891b10ce2bd203cca5f032a27fc36f808b05a20b02033cbeb0cd619c40258029197e02bc33a8d01035206ac5598a5d116e128c4118a4f1d22019c5118e1d01561f041ed8bff1be61b9403d8a5f164a02d407681b50096208c01481ab149e06a452e8a2301562ffc03d8a5f164a02d40768ddf0f820f6c3728df31c3a019c6d0896f1d2222dc5f5866b034a166411682010d26397c03c8a1f08aa080c0608ebd15461a5c0ac82ba836b362c21c8a1f1d7a054c03c819304062a8c0ac41939cde397c6ef860d07ba11546ff86a3062e1e7c1e6899d017e27aa0a9c8b7075a1b8443d821306c22c2c10380f792422852076c9c900d6073c379847d1909030602381370bb20a2402a836909d2030203dca4f14ba012c01487c10dca0004033896f066601ec242836c80e7379c554839e80cf3a445f5866b009600a465f80af1a0206a40d58a5d0946208c527805f14b636340d280470b3208cc5118e1d104e019c3e0830907b62fec5ff80b5113a229c6d0869300e6297c6ef886f047208b410084551cbe0f9c7378251008612243dd863d190a335c07b82c509c22a9c1ee86a480e7297452d8599149e06940258029035206ac11987c107b636843498bfb000237cc02f8067016a209c5ff8e1d1b1a2fac3358cbf015e340441189df143e165475e8e5f0252321464681cf1546138431b8aa714522d9c383869716320c5c70a899d11761e7c11c8b9f1bba06d472f8a4f035206ac6f987c107b608cc5fd83091c3a16640238d01156622dc251882317d619ac6428c8d1546))) (q (q (ReplayFast.packedGroup 6 0x1094004807b14ae138c38c8a1900ce00a403c80670052295c52e8299060a2c941798077058101ee45b8967130a257a03cca57015a02d40c786f702c501de0568067164a288a027c4ff043500d616e8b6a806700d402780db00660722031c39704ad017e4e080ef136d012619c833b04f5010e22a8698807b01e44ff805e802b288c0338425002a2974033802913be22dc52889710b6e1bcc2dd87b100ce284450c803d14b6209c2d2876309f20f5426c81f71236219c466840d02fe2e5201ec9d714a10056033842514ba00240338a5f05320c143bf8d0118de23d40568bff01c222cc52886f3031e234c55383791cbe21cc75e8a1919ae377c70e84a312e216dc2dd87b11d22284400a803d05322944379818f14ae1cb42058b0b1596049201ece6f007a294400489710de616ec3d885b71432005472f8ebd18de03846ef88b709462974748841102e22fac6d0860d1292115402181710c7619240f740438b22337c4e084eb152637cc6ff403d94b636342cc8df31b420af200ac5d90c8e14a2004c0090846019a004c067001200544688a5d01ea29444cc89df007a25bc46f85b30e7e0ccc19f834107b61cc40218a2305c5010e021849b038d010e5928447052a285c123403d802a002452e80f514a21cfc1208a5b068e019c5c28a22802b019c52e83a70482297c182800911a201ec0e08029067e0d0414c833d0e620bcc17c813b14420c6c18e8015028e1f0412484b50dca076404382e109ca1034277856505ba062c29f81bf000a2eec58a896f06d213442bf8936802b01ec52f830514ba090414c8009067e0d0439882f3067a00a446881c114a21bcc2dd803d142625fc1918015029e016c2f280490bb9005650d8a510b761bcc19f8a5f11a212d4372808905c20b44272896b1232246c00a403d80f6002419f83410e62297c182829905e600a452e8a510b761bcc46881c114b600f425a86e501120b84272840d12e20b4448e891f09a215fc06e80490bb9009e16b84a317fe194448c891b15de1c543538098802b219c206400980f60704021808b028e00244ef83330eb2297407a896f0a5e287c3f08067116e1d3400a8a2314322d1c28b878f0eda200414083d509961364024819100c60904182829907ea0d44210802680c7203c33687df110622244c98b50804f0fe42594009943e297c1828ddf0116010c03d8bff0382298c75e8bb500520a6472f8d01197e2974120896f0f822d3445b8d8b06d205c431d80ab1cde04ec0048767004e197c3308a0f142e1a046f9876d18e2252408e4027804e04f44ab40278012368403d8a5f060a298c14c8a5d048204ec0e0808b028e010c4b787c1015639bc45b8171176a0da45a68d8b0a5e0e9c65f8d011cbe3af46ef882317fe194415c86bf05ba1c7466b8c8504e232344d08b5f15463324013820711be258c2de8c71166a14e46ca8da9153e379c0908b4114462742013c2150dca062451189d0801301ec52f830514c60a6452e824102760704045804312de1f040558e6f116e05c45da83690c762d346c58cbf1a02397c0148ebd1bbe2ffc00489c91be6009c2de85bb15ae045c638811d00020f1c4e84027916e286446e89cb0e9e283c40084d90db21b745088761113e083a004ca5f060a298c14c8a5d048204ec6d08009027a255a004c07b011607045318a5d0482253452f8299028e010c4b787c1015639bc45b8171176a0da45a68d8b074e32fc6808e5f1d7a0c146ef882317fe194415c86bf05ba1c7466b8bab04e232143c88b5f191a2a8c6648cdf001216f42dd8c71166a26dc6ca8da9153e379c0908b4114462742004c14704e20e9c5d5852f071a298c52f829907ea0924182829b11ba143c0468207058600244fd840915662434097818b02d205840af81d9058e01dc01340098f82090452f8a6307f20a6429a80090dca07fc10e81d500ee018c4ff88a314d9047632880af0cae335c1628aa701c2332466f89c107ba19c433a84390e0a11546ff86a30cbe198450b84a3141e1c8c3b68beb0bb2073c70a8a3b06d604743558de71bf638441d5893d1cf23a24186852b1d0a39d4731897b1c3a288a09ec6f517d61bcc638807b14be0c14531829914ba090409d81c1008622dc5da813d0b7a16cc0c38001078e2d044e84187811607045318d0100f62ffc3288a5f053232fc05780e10c6e2a9c338867514ba2d346c584390086051c4b788b702e22ed41b4863b0b22208c1b78539017a36845a98d9513ba377c1ee8305048204ec3e080ab1cde397c01484a31446160445382d719ae0aec2b284ab09be1dbc3a2413d916e1bdc3768a1914c600a44e58449113e2bbc368413b8a320bba090c4a31bbe2ffc3288671015e19d421c869308aa32345518637154e28a4598869914be38045c4836b0d562cd43e781ff16b628ec415893f075624f473c8e89061a14ac7428e751cc625ec5118e1c8157298c0c38356813303c415e408b8086022c52887590666277c37985bb0ebe25fc27688de8117297c182804314a21bcc2dd875f12fe022c52f804314a21bcc2dd875f12fe07045da88dd0e9e283c092408b94c610a405589cf1172288409d822508021fc404589cb0f6209e447b849909b2297404c84148087296c0218b8b14b9010e52d8043169a2972021c06714b629442dd81c114be2ed414c823712e2) (ReplayFast.packedGroup 6 0xd6004806714be0a6441c8077002a29743e08a1f00060c144e18e5f005209145118a35016a160445382d7063a2ffc6f98e1d1d7a0d444a08a191422377c6808beb0cd622dc25188231d220694023859901ce022401e8e6f1b421a4c22a8049034a29742cc869308aa397c004806700520b5c5ff8003002a34045f588b70946208c74887a715ee246457780c10e3a1c541ae8c8501e22a8c2c6819f03ae00d2024cd8d10de01bc6c68599008e397c6ef8a5f0cd6128c41185bb00720d7455182bd1c0e382416a800710a20b4c4248217049a24642fb81e514da0b4410381db017601244c3406f98e203ec45988d3057a2a9c7038e09145221345988a9d0d4a0dbc030c1d709c101260f981ec807330546098a6b01762a6c168403589d62a42001ca231c3a005452e87c10012000c50f8ebd0b2a277c03d806700ee34045f5866b116e128c74888391422286401480791bba018452d8d8d06120694023822f104e37cc01c80b1016a397c06d8cd7006a002403d8003142228640338839005229740308a5b104e00e406d801500ee397c6f985991b1a01e46ee87c1143e3af42ca89df1a022fac33588b70946208c7488049002a208c5f5866b0012262c6428c8d1546368449d806700c2297452d822f0072397c05a80b1107237cc41385990612363403c8ddd005238743e08003143e3af42ca8d01116e128c7488143028a0f6c44e88a705ae02ac15e40499b4201bc02483da80df262c6428c8d1546368449d8e5f016a20e41178df3104e166470e8581114e0b5c02482bd01561cc201ac95f167e2054129825718e2081c55e80fb1166234c553870508aa00d41038e5f14b637cc2cc80470612363470e87c11d7a340445b84a3028605141ed889d00de01c4130831d07ea368415e8e6f08160d84490809111c2076c06e403582e603ac15183db0dca049c65f8cc919be27041ee8dff152639bc205811f0c460edc08d8227006a2a6c3b040eb94b608bc72f8df30b32011c6c68e1d1d7a340445b84a30b02098418e82651b420af4737872d08160d841fa89210122238406ec1dd1161036e05a89f9031e0b5c376889f07c2112453787d10d1102ae7378bb90e5a0bf44384039907200240338a5d00c2296c1178df30b32005402383091b1a01e46ee8e1d0f82000c50f8ebd0b2a277c03b8d0117d619ac33888b70946208c74881990116050c0d48e5f1b42012459f88150b26095c01c817318e232fc55e828903ba283407d80af19920ba40198e6f023e0872024c1a91c3a262c49d8c85191a2a8c15e8e6f1772012456e406180f200240338839005228645088a5d000601ec05580ad016a0182055c96f107210c414a833312c20db428b8a4a80f30024033883900522864508801514ba1f040018a1f1d7a16544ef807b00ee34045f588b70946208c7488305053201e45928bff016202d40308a5b034a011c117859901ce2bec044886f114e39bc16b8da10d2602ac6d08a5b0b32363472f8e1d0cd6262c49d8c85012e323454e8aa30b1a067c0eb8b5309c236545b381b5163902ae4af8b3f102a094c12b8201056e1b940a283f102e62832030c3330862277c45b896f0eb228541b4836d1236292c40083d509b2219c466840d0d822e52001ca2314ba002403d800314b62a546c5800900ce005403b8d0117d619ac3388823131632146468aa3116619d421c8a5b1b4225bc52f807917fe38743e08a190532377c45b84a31d2220e45088a1f00522c9475e8e5f03de1634546858b154e1c1422a80ab1bbe362c3358671131632146468aa3116619d421c8bff1432296c4b788b703de1634546858b154e1c1422a8e5f016a128c32b89f90e32138c0c782d70de6227c63887d10d6617244838e6f00c102ae0eb8df3010a02aa060c96f116e30546098a6b03de16144ed8744810b02c4396808506ad02ae73781930133028c1e640858816054a001c085016a29742cc822f002a011c004806700ee297c03c8bff1c3a1f0450c83051bbe01ec6808beb0cd6128c4118e911072284450f827f0052039c75e88a7063a0b5c6f98e5f011239bc04c800900ce01dc52f8a5d002a1f040428839143e0224737827f114e01e405a802905ae335c14c80b11cbe37cc182831d045e0d44073803d1d7a28442cc81a517fe387450c8ddf00f634045f588b70946208c748896f152a2b1c0f78da1076a32141ae858d0d262a8c0cf81d708aa13ac6ff80ab1cbe297c4118145045a080465f8e6f0f9e1a9454980ed1c0e38240608a3b059e000a055c86d092a2a4c7038e0905aa04dc16788510a7e0c9c07540999b1a368400382bd00c72a8c0708c8d18e232144b88a0a800f381c70480f105a6001c16588b100c5022614c822d0e5a0d5a042ca5d00ce297c5928424807b00f452f407983c60a640428b9d0286049c4d983b280ef22dc0338a570cae27e42e1807713be0ccc50c871909c61bbc35d86b500f2091426e8a1714b62974413808b016a063c37b8687078a2b543dd889f119625ca03cca570cae138c38c86ef001228642e18067086201ec52e89c7084a00a403c82d901120c2411782f11445022603d88b714b625bc3ac8a110111022e18485c300ce109438c8029177e226c3b389c68113296c35d86b50a3a0b9a03bca2314be01dc52e824514ae1c645ba80670052094203bca5f00ce)) (q (ReplayFast.packedGroup 6 0xcc45980030bd6234c55387050b321f0402383091c3a287c75e85951d222c940448e5f019a36845148b670d2e0c5c3cf899d1c2a37fc38384e103ae00e44c0897104a605bc035820115320aaa01cc4310a022ffc45b895f1416321459a8c710b76253c27c8a0f0caa23bc402403580ce001c001896f0e9a0ccc41c80290e460db2013c0070006295c2e1837f004e000c00386f514ae195c5918a5d045e022a013ca5b12de285c32180f2800f005452e87c10012019c52f8299060a377c00186f5116e208c74888391422287c50c8a2300521dfc75e8e1d1a0202b405a80c7031e295c72f8035048a25042c08df3114e00e401380151046002445b8a5f060a019c14c8a11143220e40148a2314ba1dfc05680b50006031c3e08a1f0dea063c52b8035128209142c088a700721ccc18e8df306a2397c5ff8651019a032c0618d011c3a3af46ef84a31d2216640738089000e1bd445b878f0f1205c43d587a10f521e9c57b8919123e2bac53d82bf098213a45a34007807a39bc6d08d8d057a21bc7038e0905aa001c1698055049a29b40f28b56804f296c6c5808502e23684737802715ee0b443d287a30b6616e450b84c114f500e65ff8651154603846468c71190a16ec38e8aef05a100d6004806714be0a6441c8305144629743bf80b1002a1f0450f80030dea063c52b8e5f015a2ffc32880c7016a340470e8ebd005228645088ddf0946208c748807b006622cc43988d3154e00e40338a5f144620e46808299060a1dfc0568bff0ca200cc45986f5031e234c553887300f6287c52b8e5f018e02d470e8ebd143228446ef84a31d22166413f8089114e37cc73787331b42183407882bd08aa00d46c6403994b6362c54a8ac7010a2f743828da1076a39bc3b0845505ba1c5407880490ca222cc4698aa71452377c439870508aa321452b8823047a20240a2812703161a740cb826312f236d46388b31166a00e435240498b0237cc45380348073075c576403595221ccc03d8bff0ca228645088ddf116e25bc54a8ac717ba32143b0840d191a1b6426f84d9154622cc4698aa709d6075c59a8c710b760b4448d88ef0dd6112443a88bd0f9a1d3c34040338ca2018a001c009006a287c75e859513be005452e87c10006019c03b8d0117d619ac45b84a310463a4441c8a111432288c4a080291c3a37cc01c8a5b1b1a06942cc85cb17fe01240198e5f012e01cc6ee8da10d26115434b831700be3214038800900ce005403b882317d634040018a5d0f8200d441c8a111432288c4a08029007200cc72f8e1d1be616547488a1f14b6172c02480731bba16640d289df1b421a4c22a8697062e22dc04b8cd717fe363475e866b197e02bc03c8077025a00cc00480670e5a20e452e8a23002a208c5f58d0100061f0401a8a1114322504014803914b6172c7488595143e09146f98d8d0b322ffc02480731bba277c6d08e5f1c3a069434984550d2e0c5c02f8c850e3a02d43798bc50432081c14b870f02da01f203ccc7101f6234c6648aa719be28a45988dff1c2a267449e82cd12f638446fd8de709c2075c4e0836f01b218ea02fc66b1046323455188b311a62a9c72f8cd71c3a3af45148b311bfe32fc70a8cc9133a337c49e805f150e0b32039c94113be22dc04b8e5f016a20e45118a5b0b962ffc2cc8047034a0c246c682451be6387450c8a111d7a19ac044827f10de229c54e835d154622cc4698aa70e0a36845148b670d2e0c5c3cf899d1c2a37fc38384e103ae0dbc2c68c71190a16ec38e8aef09f100ce0248035107229740048a23002a208c5f5807700ce340400187c1142228644a080290072296c2e58bff0b32011c1848d8d048a37cc70e8a1f1d7a16544ef866b116e128c7488b2503320bc46ee8143114e397c04b8da1006601c438e81a9002608944ef86e10c462b7408785bd0dc625744e340339cbe06a40a1801317d619ac2518823190a323455182bd1cde0eb420586e1023e21b40198add043a2484108836080e339bc5eb82bd0c7601be1ae8aa2809320e452e8009144600544118beb00ce340400187c1006a284450c8941005200e452d85cb0612091445b808b01b61c6405880b5031e246416c81df0de62bdc27c82f7040e16f41518987028a0a2c0fa8176807309140338a1f1d7a277c45b8e910e9a1d643c78da1141e1954112843d0b66169c2e188bd07b6321447488f311ee160448e8919123623e4453882d00721e7405a8aef09b21c542a1847308920b9411540398cd6323455188b311a62a9c13a83db1be638742ca8b251bba0a540bc81990a4e362c5ff84390c761a4c2c6845503ae1a5c6ca83dd1b5237fc54f8072806b00240338a5f05320c146ef801514ba1f04001824500ee34045f5866b116e128c4118e911072284450f8a191446250401489c3146a160475e8e1d016a37cc5ff88a705ae397c66b803514b6362c04281711b4239bc024800900ce01dc52f829914ba00543e08839143e000c18289c3006a296c0428e6f0f121e3c5078da11b1600a41228a23146a02d42c088a705ae335c72f8bff1be6387475e8941143228446808beb116e128c4118e910de616ec23e8039190a0d742c6827500962a8c0cf84391b2a02f40c98a2913ba0262024cc7101f622cc4698873004e2bdc3cd8db7197e0af46648e071c12337c146817b1489) (ReplayFast.packedGroup 6 0x1cbc5a485d710d6218c4348a8b02f202bc10f81b713f60fbc1588ae5096a1c7c11080590bca044410d4123884a296c52a8b0b14b2048c05380c50e89048e5278a5b0dea284450c894312ae254c049812315ee05e4233874f120a283c263841f120104be0f58ba8822301340b640af920204d4088405d8286296452d8a4f14aa24cc14c8425006e0904280809107ca061437a8a53088a11d40f183a703d201740a880af0f5e25bc0c0812f029e0cfc3a48953129a24320a7ca5b149e0c7c518872f169221ac17d88c50245050e52c8a5b149e29544998299084a00dc280809107ca07ac0a1871d0a9e087c0a78a5b14aa23444a18170829f2c2c3a2414394b607ac52789330532109428086f514a6050c52d8a4f0dea294c212896f03d624cc14c850111a205c40b784d1043e082c35e89d316da023426083131126221c0c184a882872c2c5118a111432254c3a2857316da1af41898887095202342608182815f25bc4a98170812726f4527409194ae293c4328a54806f22dc52e8a4f14aa29640cb81990a02296c14c8a191422288c212819d149e295452c81970332140452d896f0822397c14c8a231c3a28645088a1f1d221bd42128d8b17d219ac374833b0672186c65f80af0276024c5ff814f0af207ac0488a5b12de28645088a4f0dea07ac38e80370952175c0c88b368123162c257803714a63214347888b15b6221c41181211bbe34040b884a3100214e4553886509a236846ca83dd0e0a28a466b86bd13ba36a40a9814309822a7c18b8de70116267404c808106b201dc2a88e890122398c0af8293105631c451d82590b6207dc1f9419d92de05c452786f503d6134410f86bd0e8e02342608313110e12a40c18a5316522b1a0c1c96f02e21044012872303061ac438a844915ee01c43a787b88307078c53b80b703060eca049c6e906720cec14c85d702521dfc12180928323197c330854f142e064201bca5b12de293c5b68779043e1c244a581e7124e24b42d98037109d024e566809302d106665278a5b126629520cbca5514ae21945274193892628ea091c1230ee6087a0c8ca5b0e12087c3aa8a6082e725340b940cd82a60332075c5390b5a124c63880ea831f27e42e8871717dd06363ac89df149e222c266896f116e1d340b888dd0fc216cc25d846d08ce20743a2418b81a628ba0c4c91f0b55061e66f81f082f3296c0bc8a4e819b0c5c6f380cd011626720c2c3f9080a0fba0bfc207046505ee0f483510e5e27fc19f83f482f311b43b987390bd905de24e8a5082e722dc3a2860712a105be28080250d6105b652784c1085505a637086e882c7016c133415f8cce2eca045cb210115054e6f98088829f293c2bc8bff17d2332403783a4828b39bc251885882872fa45ff8121109504f64b4802880af08bc02b876a822304441fe413b815e021209cc4d9088504a618f85d708ad04966d08a28823b2fa408e8a4e82432fa44d48a4e819b39bc066411f81a60324517411d97fe15e408640ab9cca02aa08dc0990945045e11b832e820f19ac24740f394ca234a02fc4e300bd03be7038e0905aa0b3c42681a116b61932076ca4101873a4406140eb80522702073c327043d032e06580fa81bb3a442a840db9b422cca063c52b018d0366083824d146d031e03c80c6819b290425186ab0185032e3fb85da818f01dc1ac406f81c21fdc03740c381023a241ac855100ed030673180908177155435640ab8aaa39ea04cc93d0d59024649e8e7a8117380470b40899bfe1a6a042c6710ce9002e005867481033af433740799d7a118203bcebd010101ce14a8a5e80e313e416840639506297a030c6f310b5017e24a818480ab20ec31c404f802623ea024ca1f14b100f65cf8a528073288c52c4035896e295a019c6f114b100a600a8628804f13ac52e401581f61642004c90912161202003c6f50cbe1f0a001ca23006600240338015004e000c01a8a5b14ba209c2f58cd717fe19440038599045e06941848d8d1a02387450f8ebd0b2a277c45b84a310463a4441c8941005237cc01e800900ce00d452d8a5d045e20e401480331296250400a80270006209c2f580070b321f0402381a51a02387450f89df116e208c748829904fe0d4459280e7114e0c7405880cd01123684349803900021d44372814512c6076409440399be60ccc4ef88b70072283c32a8b47134e201409c88070ff623dc41b403d9bba397c04b8da10d26115434b831700922ffc3288501154603846468c71190a169401e40499166234c15e8aa71cde28a41d68b31197e37fc6648e1519be267449e82cd12f638446fd8de709c2270455e8b5b1292261c0fe84b1050d00f638e86b0807336844ef88b7012e397c5ff86511b1a287c75e85950136037c01c8c7101c222cc4698aa714522d9c34b83170f3e267470a8dff0e0e13840eb8b35190a1c745eb85048073277c04b84cd0dea16ec2d2880b14f500ce01a8a5b034a36340048067002a340452e882717fe19444118007066610c401988b3000617ac4698aa70e0a14042cc8e1d143e3af42ca8e91107200a46f980391bba115434b8da114522cc46ff8e15133a0ebc72f893d009e0b34252828112f631c42918e11127237ec6428de7166a018201cc00900ce00d452d8a5d107237cc01481a51b1a00540138d01104e2ffc3288823000e)))) (q (q (ReplayFast.packedGroup 6 0x2cc473780fe80ab015407e8a5d14b2297c1e18a5703c6277c45b831f006608bc52784cd06661e0c32a809500c600042188109061602a402b894114ee0394093839d038616f41e9870e80ab015452c4197933a260c061405594be294c21e83c3116e293c26686f51432140438e86551422018c3a88b5d0c8201541e4407b99ae294463888230aa5012e0378cd714ae012c03d81d680c7297c4ef84310ea22504320806311ae0f5207eca4f14b2297c27f80fc81ff397c021819681fb297c4ef83330922293c2808a19099a1bd41e1821b107a02543a8888f0c06190426883d507a22d7407e80ff0d6209b410441b780c62bda0c8c43104350256527850114be133437a89df012a27840c841b594be277c10141b39316293c45b8a7313ca1ac208ac115036504ae458812a81db39bc07641a78066293c18081a682fb05f40ce41ad95a217fa066c22f019a07441cb8044832f0c5c0cb41a7845e26520d1c1630e7a0f747038e0905aa2f040eb41398ae204e20cfcb13026506764ef843e833322dc10640c3818202ec06141978f9626740764191949e0ef4225418f949e297c26688b7041a205c52f89df116e087c10687571196215427b418b8a422b7c195418382fa293c3ae88b713be25c42dd8785087e13e426884d90e16132427d89190886221444786c1030503b672f84a301d9061e06980c9178d015631f8054815f1cf405783170f96267452086af01020d6403b80dd0b9d060e4528a6e82f728a441284f1011205e418b8ddf0d5616540bd417d949e1c0c1d4417994d205f404581788303377c534416f9d0a05ba0becdf302c905e618b817881db1aac07641798d5605e20bdc7cb02f302044ce83591482037403b417786a6152c6cb82ea809f003402740cb8cd6032c0834173932e194411a416f9d1614aa03cce8900f1037674480dc82db398c36641699b2e2b02040ce91010102265b3808882cb1a54044416388aa02220b0cb670d2d057634a8696802b00542c54153951a162a0a8c64f1bd1053e54f8de88223044457141438ca62972075c14301d500c60188a4e829b195c0c74075861201d201bc62b006d04164648104828b05a453140178022005c11c405993f201620a1c06f0d9d04fe18f8afa812b297c4ef8094826b256431241298ea21902091cc971932068c0d3411f8a02293a088c111027d042e6d08026819b08bc06641058be217ca07bca510e062642066cabd053e18f2063c45f07a101be0378106806700cc52e408d943e298a01bca53190a047a019ca5b00661d6452a89df14b20abc52786f5099a222c01b89c90216057413786a0806729645ba8a590066293c52a86f5006e27243e1403394b2295452d8a4f0822294c01b8105011a293c52a8a590dea272452f81ab14b606a44048501057200cc17680250e460a6445b8aab0252000418f8a3112de05c45278a550dea296c2a6812f07d2169c5bc408d94aa293c4328a568067296c01b8a5514be293c52c8a53020a219452b86f51392140415c82dd01ee377c5f4866b190a032c45980851b16340421c8bff0af204840cf870508aa208c0eb83dd0e4236540198da11b52287c52f8a4f14b629640638a5514a6041414c8037116e06a40d588090a022aac70e8e911cbe023406689db13aa159a07bc1ab0532294c1d6803d00b61b9437088b710f6084c1038b7d161603da082ca5900cd031e52c80c7149e296c2088a54818f293c52a8123006e031c52f8a590dea272428082b905ba296412084230532219438e8a5714a6111450f8147026a05ec3d740c7949e295452c86f5006e272452f812314b6108c28082b905ba254c12082991a02377c6c58be90cd62ffc2bc886503d600cc38e872114ae335c5298c850f8e2acc0d581a91046051c037812101e632fc0eb810504e2397c439884b1b2a0f743828791050611540a981351c3a0c5c0638a53028e0cc40a6812d11320e8c5858797042626c40b2816103a5031e73786ab011a273c58584b500b610dc0d68ceb14762adc6f3808b133a290474480c7028a398c4c18df31bf5023652a8a5b12de05c401b8a4f0dea27241b483ed025e023426083131126221c0c18418826b2964511412380ce296208fc823092d03366ef80cc806f00dc0338a588223062c41540fb96620f7406980c9145e075a057c66b01f622cc00a858b154e0f74598811f1375027e66b8be901f6293c5ff8367002a061a048c01519bd01ee4118a5080bb260c4e2815e80b3195c35b85c910c100de52d8a4f14aa24cc01b8a59084a0a6402c807b00b9016652d8a4f14aa24cc14c803714b2109402e8a5d14b6234452a80370b720164198891f14a60e9c5278a590dea10944b788e30e9e24cc14c8501004a02fc052844102e6169c3918a0f0436088c25a8163057101ee527893311a22f5c46882990b721bd4212861b139625bc0be88910a1e027c32f8a0f142e27f202ec0bf014a287c1b184e90e8901665278a590a02296c4b78a5914322844527803711a2294c52a8933053216e405f80a50dea109448f85a70e8a238c4ea861b0e9e0094391821b0982282403d884e806f296450f8a5d012200dc2128a5b149e2954499829914b209042808143063e28c40918a5514b2024401b842514b6293c499829907ca017421e81770482050c18f8a310a021bd44688341067e) (q (ReplayFast.packedGroup 6 0x295201ac0a3060500b652c8a2314b2019c527886514b22dd46808be90cd600cc01a8a5d027e2ffc527857900de18d455388731be629642cc8cd714ae387425188b7143e3684306804b006600d452e813f1c3a0c0414c8069045e26ac52c811f0efe0d4418e8df3114e00b4022404b94a231bc20880f706ce02446c680191452209427881651cbe0c5c65f8080807b10c432a402d9cbe2fa46808bff131632140908a4f0af2012c4c2866b00de18d455388730c1a368452c8a1f0946286401985991422024c49d898b14b2287c45b80330b32295c6808a4f0dea00b4478822100b62bdc03d81bd0079024e737802502f61ccc6c680f1031a377c01380fe808b29645088069104634045f4866b006600d452e813f17fe293c2bc806f0c6a2a9c4398e1d053226ac08f8df30c1a368450f88b709462864453859914ae397c0498a59006a297408f8033143e0a644d5831d045e0d44180877f00d2295c52786f5005a088402d8045007a2a543c48a0e808b387401a8033053201a452e822f027e26ac52c811f06a20c746f98da11a022fa43358bff149e15e40378635154e36345148cd714ae287c65f877d1cbe21cc30684a3114e166437a807b0e3a1f0c3c1854f141e2b341fd80cd138220942788165062e011450888b71432250452786f50e3a1f0c09c86e30152283a022cb3f086201146ef813714d2030a049ce6f004a024c45b8a1917d2293c1b3812118e232142dd89710e3a1e0c09c81b30dc62c440d6409383ae05ec6c6896f152a1e9c3d4809315ed00b652b840b025a0eb4019822d06ae1b941a486e1159a00b41fc83fb13fe078409581e481871f2c6fd819680f736845f4866b17fe293c2bc806f0c6a2a9c6c68a29197e397c439860d116e128c66b8a59190a01ec090804b104a13c40b28317010101ee6428be90cd62ffc527857900de18d45538a291046335c638836703ae20942788165062e0a4c03d8151011637ec4ce805d0185020604089df17320b22040cddf14d2022c6fd899d013202041ac807701ba03040af898301de2ae2054c1af15ed027e1ee80fe807b2cdc15c82dd007901a601a8a5914a601a4528809f131600cc45b8b750d52143204fc06914a6294452c898b14ae00d414c8a4f00662974280871d0f0610b45e1818b142226ac4538813043e1d9438e8a1914a2262c45b86e30b7625c40d6406994b200cc01a8a5d00d204fc5ba40699a02294c52c8a4f0dea1f0c33088b70cbe262c2818d8d17d219ac0838635154e14045ba871d1b4228a4641812100d2377c07d88730e0a37cc2a78b431c3a397c0548d01006a2fa4083866b0c6a2a9c4398a59149e294c37a87c30cc222dc32f898b0a0636343828a5d006614045ba8df3190604840348ddf0346387418b8a57045e0a644d5871d1026368451480fb0a9e116c18e83510f062d0c2bc8bff19ae2b3465f83fb023a03ac0668a3b104a04cc55c808b02be027a054ce6f17ae176407f409f933a030a034c033006a0c0452e822f14b2294c52785010dea1f0c330829916ea26ac38e88130cbe36846f98783168616646808e1d17d219ac08388730c6a2a9c45b8a53131629642818d8d0e0a293c280871d0a9e116c5ba85791cbe05f41068c711302250404f843102f60ee4737804d159a0adc12a4035949e219401a4055949e10d45788448806b296401a8b7480a7036c07f403594b2286452e80a9063e293c029850b044200cc1178a5714be133437a88b713be03dc01a81e301960424442830b14ee039415382a307b620f43728127038607341e9870f0b7a13d431789f709a2031a01aca5f14ba02a418f8be90cd601546808a5900a60abc6c68439149e142c1108033045e166450f85951bba38745298107131618d457e8aa70e0a01a4084830b14ee03a407283db1be600d473780ff166236845144069949e297c26686f50e820f5403440fd949e117c1be40cb94be032c58b806881532fa433580551a02296452f8053055e363421c8bff149e15e40378635154e1c14285803314ba166450f85951bba387472f84a313be03dc054882301fa2c5c03487f3178a37cc638873d06ce0c5c0eb83dd0f96267404c808106b201dc06e80c1130637ec5348da1104903f60298a4f01ee2964054882314be277c2518e5f17d219ac02a8d01055e363421c8bff0af201bc31a8aa70e0a142c0198a5d0b32287c2ca8ddd1c3a1bd441e8df30e7a0c5c07e8c7106ce075c1ee87cb133a0264040835900ee037406089831bf629a46d0882480d3297c4ef88b71432293c26686f50baa1d0439b8069036a13442bb820d0dd618bc5aa88ca81fb293c232875d1181032e45b8a19149e297c26686f50baa1d0439b8069095a15dc106883f119502a652f89df116e2864527850b0dea294c4c587c30e3a24e457e8a110a9e15c426885751536063c1e289e70cf2093a04ac12914bd015665f813a80a7014c52c8b7480a7293c52f8a5909fe03f452c8a4f00aa014c52789331b1a34045f4866b190a032c4398635154e1c1452f89df116e00cc52e859914ae296450f85951bba38745cc8da114a228a41768df300c5014e46a821b149e24cc6c68d0117d219ac02a8c85019621cc31a8aa70e0a297c07e8a5713be22dc0198a5d0b32296450f85951bba387437a86610972014c1768e6f1be603fc0928b3080c7) (ReplayFast.packedGroup 6 0x8ca015ca4f14a60094019802d0726012411886eb15ee281c103802b040e00b452983a7149e1bd40198393046205c43a5825d04aa09ac46c82670b7d00ae10f82290b7201c4472802b09d212d4028803f09f901362518be90cd601bc43988b311a62a9c05e873d062e1aac1ee87cb133a290404f8819130637ec5348da1104900c65c9802d149e29444ab804d006201340168a4f17260124019805f1446296202fc85d022e2bec05a88a7102604e401a8a5300462962018ca5f00be296407a8a53076200c4283850b01022352018c07914b2297c528802d01ea294c0248a4f0e06131c1d880310396293c07b819080f3294452c8a5f005a293c07a85010306294a026c02d1286293c528870300f200b44a98943149e29443818b93009200cc2dd85dd0f620b7c587804d14462962026cafb033a013203cca5f14b203d45298829033100c6019802d0462293c15383c308ca00c202fca2314b10136527804d005a00cc1808049053216ec11886eb11ca2bdc2748207034e014412d837706ea0dcc1db826b16160f7c2fc8a5715e6017a024ca63009100d652780bf00690186053897f00c101de41580c90221018e0048a590006039a00cc161115a057200bc079103201da004ca59011a296c00c8a5d002e00e44138ac9054e0a640048a59002e00e414c8a5f14b6297441383330006294c15182a5054e2b2411783090032011c1c9834704ae081c06580b50e6208944a1895312ae248c32a83b9127203e40db403d94a6122408187608013296c0238a5f0b2a296450f800317fe265c529871d1bba37cc52e822f061238744c58599034a36346418d01087a22dc00489df116e29640018a53087a397c5088595143e2ffc4cb8a1906661c746f98a5b14ba08bc1848e1d131616640d28d8d1906340405a85010a2e271c1788beb007a020c3b38751114e36844a08c71177e20d43df88e70d2603cc00e820d123214ec5538a33091202bc1e4849f018639ba004c09d15ce36841a7869300fa260410680bf09962104063809501e6195455380fb14520024031407d94be277c45b8a5b14ba08bc184804714b2000c03e8257040e0a2c3df8a27085d032e11782f104d609a411d84b51619006652c8003190631bc47a8a5314a216b42ed8a651316297400b8a5b034a36346808b931446287c70e8827054e0a645ff8df314be377438e818b0666037459a859507aa054c55387050e7a031c00c83dd0f9626741d780cb14b2000c5298a5f14a2262c0c5871d01ba0f5450c8a111286254c4ab8a51076206742dd8431007a16dc26c84f9138e24e4318816707f9032e528898b01da273445b881512e216ec00480df12ba283c3ea40c78e3a195c2e8840f0795027e03c807782de01da00bca590006294c5798a5914b6000c00b80390612297411782f517261dfc17b80b5114e027c52c8a5b14ba005c01c8309045e0bd45c982f70efe02d4453800314a61c745e186d7033a277c45b84d9173209f4507409f94a2011c04ec33314322844529871d1316277c21e88b7013a250404b809f127209f4392810302b5027e10d83c3035e1d9c57b88350dc50276529843d0e3a296c59f803d04ae24e413e8afd0516040c26c842e8107277c0ca408194a2277c4e68971013a16da03bc07706b22e4a00eca590006320c6388bff166a265c5288a531a020072029cb3501d6209453480c701a6032455d401794b2296c0d28d8d0006320c6808a5f1bbe0c4452e8599002e00e470e822f14862ffc4cb807b013e011c43788b701962e4c0408df31cde033452988b717ae39bc0658a5913161c746418d011786020c2ec80f3154e1c1402940cd98e22cd40828a590006320c5ff8c71166a294c45b8bd71316265c68080cd0cae335c0f88cbf0ef9033652c800319062ffc59a899714a61c746808b37019a2fac00e4105820a320c529815301e628bc4fc81c4820b2a9c38284a31cbe36840bd401d99ae0072065ca59143d027e52c800314a6005c01c8a5d14b608bc521871d14a22f0c065898b1b1a06946808c8317fe01ec4cb8c6f166a16b40a98aa70e0a15a470e8a5f1bbe2e4c0408df31cde020c2ec8019013d0206531822d045e0c443bf804f17f602cc0d48144802f297452f8a5914b6000c1188039051e123453183bb08462bec05880b3016a229c25a8b0b0102011c00b838904c2251a040ca5314b21c7452886f30b76254c040870d08f213d207dca7914a503be52f880f12c103a6103864081cf294c261813081cb061453140e397fe335c53480e30265024e43380e68107294c32b87170126033203fca5300fe18941968082819b294c2e880cc8053270409e80291381037652986331501030e2508008806f335c01b8a571906294c0c988da8033335c52b8c8314a231bc0618b35003100a603480dd005102a62a58143105603244a4406188de018200ec0a903e100560a98015003a200c56240dd94d62a8201bcc83166a04345358036815302a440189b481b722dc0c440cd8fca06e2065ca531316062a063ca69030e067a061c9971906294c5288c6f0b5a2cd44da40a997fe03840ac4093923e1712048ca5f149e134455783d50209022e57c89148103294c4c587850281002e532800a80f705cc5324069979226da02dcdf30089012e3e5808b0b2a0602022c14f011637ec5d7402d805a))) (q (q (ReplayFast.packedGroup 6 0x297c199802b04420a6452f800914b210f43bd402b8012003414c8a5f0eb2296452e803900460ccc00880a105460224529871d08460124120800507b62ef4112896f012e0e4c023873b07121d3445b803302ea0e9c015400d814602245298a5914ba00e4011871d084600344e48021003e0edc18482410efe02d436b82b914a2077c32281fd17f6019449240a3801202245298a5914ba00e401188270e3a108c024830904821dfc1bd80b5016601b4274843d01460024010801f076e2964011820512de191452880a70b761ed446e40a394be0ccc45b8a19142228f44d6877a812f297c528809f014e023c1e180c8801b296404b829901460f8c15189c90846008c00686e5060d028e52880a7011e0322044c00314a9005600a8a5300062952021c3dd008501566f98054802b295452c8015066600244c58089142e2a5204dc3b10065022652a843d14b1020e16c889b00761602040c00314a6296438e89c70e55019e52f8a590006294c068843d0785012e52f821f07aa1d4c06b402589e2012a00ecbff0006320c638830f1a02294c00e8597004901560b080890b2a149201bcddf1be6058a016cb5f13422a1200ac01514a6000c52a4015806e25bc0338a5f053229640168b9314aa000c04089c9014602c405980b5015a1c7450c8a1114ba005473786e1116e262c21e83070a0600f41d98b0b0dca137c1bd809b10e215ac103857d041e2bda00ac083005a019c5c98a550102028c52c80b5139202b438e82b9197e297436b806b1a0231c459b8beb17fe000c641807b061e0054553899700160dc405e86ed1422286401c8e1d1cbe00dc6ef8e071c120b54078884d10a60a340d08ad312562a742a58da102d22a2402a40839be6019c0408a59014602d452a89c9005a02b438e86d700d634046388b3717d62ffc0018c8300f60c3c00a8aa7132e002c1b880bd007238745c98ddf0216377c04140a380ce00e45c98a5f053200b4182877f14b9020603380391726297c14c802d060a03746808095197e2954001802d015a2ffc4cb8637154e297c52c871d016a02cc05880391c3a320c5c9803712de377c45b80af13162b1c21e8da10122140c3c4878f0cc237cc3958307166e00f4638808117d625241878e6f14e600942ec80a281bb1dfc52e40a3804e020a033c06714b100de0048a54800f001c001803680c30024051806081b7066c0d8811480ab280c02a817881ab2fc400440318062294a00ac0e1002901ce039800881a303bc00440cd86da0022065c6d50011032622c800881371cd40044035813600d2014c029149d006600c8a5c818f062c52940c38e8a002200ec01d000d02e65d38022816f036c00440af82e20022053c41b001102962d480088143203c004408f811e002204fc469001102764eb8008812f0a9c46140918c6e121c3f6403b80760a8c52c80908077025c14c803a812f027c008802314be103c52c8731044a02d43a6809d012d027e0048a54812f294c04b85d113162be4406409d8006295204bc71914a6299c2e8898b055218243f4821b02d6134a01dca5917e5004615388c2801b00e41848237001a004401d80b3071209cc1784095997e29540018c83068900260048006802f015400b4091943e298a046c055013d022e02a80e48107015407f408180aa051203fc05506ad01f602a853480f301544f1407180aa2c12037c05507e901b602a89a280bf01541f540579be61654512405594b2287a028c00f0022092c068404d969e20ca024c023001a004c05889ec8077052c059803a808311e427b4033942e00ca01aca570142104a019c775077100c64c584f280570ed403f40038006001a014c04101a90096638802914a1000e0018a5880472954003ca5d000d005e5208016800f29645278501144600cc016823100620e4c0158023004a294c003831f14be210452784c71726012449989df08d602dc05c84b5006a0a9c151838901d22d9201ac02d006608c401883930056008c0128a53000e288c52784c714be2104024831f1726277c23580b7017212d405180c5017e053452b8a19142225344a986f514ee266c2538207086a01b4586821515a22b2c20f400794be293c0038b370cfa1322012c02314be288c52786f50056131c06280a3017e00cc016803107262e4c02482310b1e2d34012833f0682015c4ef803501220f0445382a705ed008e511802b172601240168033149e217457d804d114e204c52980230069001e52786f5098e001c52f80c5014602fc5278571012224e41e1404d805a00cc527850110ba2bec45381388057296452786f5006200ac02680a7014a00b44ab894314be00cc1c982311266277c2188501066603f416d8a70809b00b44a1802b14be066201fc98b011500ae52c802d12ae254c4a1803300620e4c5c98049149e284450c85011446217457d8301114e00ac59b871d087a1b8c33084510a9e2bdc5eb8207043e05c43a58a3f077100ae0168a1f1446293c024803310ba08c45c98afb114e37cc18082991a02045c70e8501143228444a6895712a6250c018839314a6163c5a680250e6600ac0cc818d13be025c02a80a5179e29c2015c8a7149e294c012873317fe2fa42bc806f10ca3214090882303ae39bc01681471cbe295c01985991bbe00ac05280a709ce0b7413889a1009a363409788870f66) (ReplayFast.packedGroup 6 0x262c52c858106360c74453814b155a38746f980051cbe10f44e38033000e29642118039000600341208a5500461cec3f580170002294c21e89c70066002c03784e90e3a1604453848b0956030a003c21b0036283c0408af514be377c59b8c711b4202441fd83f917d6048c00e8027006e25bc18b80130002296421e89c70e3a0ae40ef8b3717d6008c18284e917fe37cc00580051a02081c15a8201055a23740148d8b1c0e1a1c31e88250f96299c071899d19ae001c6fd8983001e19a432e80c314d601da009c01303f609946da825f116e030c2ce8d8b14e602bc5358cd7104a17645ad80a900a60a74333805d008a003a00bcd010016003439d802300721fac5ff8003190601ec4cb871f0846052c3728021154e00140a48731010e0684111807514b60cf452f806f09d2294c4c58a590e3a005c52a8cbf00d22cd4638815502ae007c5e180c700961f6404d4017884600340a4802300720cf452f8e1d00161cec03a8d8b00061fac0a58da1104a377400c8a6900ae34045ff8651190601ec04284390b2a01fc7378df30e0a0f7402187cb133a0ebc25180bb1cbe005a010ccbf0c6d0066006814900461cc439d800b02961b9438f80870072108c03a8a5b067a000c52982410fd616044538a59019e2b4c26c827d00ce2952009c00b084621ec03f400380062952006c00d14b9003e0558e5f0946046c007400d94aa22dc52c8a19001a297c21180230006002401c8a110666277c05b80d514a61d343ac896f019a28f44bb85170026246c0398093015a24e2009c8010011003600689fb14ba0904011842300160a6452a803913b202d40018a530172296438e8051009e12d44d786d714a227e466b89f513ce128c6808cbf012a2ffc4cb8637154e368403e806b16a60d4403783fb060a10841fc81230dca0004638800912de0f7c70e809119060dec72f8df3000a22dc50880330f06035400983690011004e06c829117d62d6c01885d902ee015401281431bbe29a418b899d0cce197402e80990cd20304007c16d0119003652e82410046108c0058299001a0cfc0378a550072276405a80b9004200244b784e914b2294c38e837b0066286445b80c314221364026870d08f206ec221881f089a08542bd817e801b297405c8bff0042320c03d899714a6090414c802308460dec0058da1000a340452c8035044a004c0078341035201c4036808b00be295465f84e907f610244c58009007202444b789d906a202d40178a5118e20464091810100662954529898b001a02fc061400d9a022ffc4cb8c8300f632fc31b8aa7166a01a45a98a550072387400484a31cde089472f8df30bb2006418b86ab007629540048b5f14a62ffc4cb8d01197e320c59a806900f618dc55380391c3a37cc52c80c5027200340158b5b17d6335c6ef81770286009c016805b002d00ee10f86eb0eaa1d943ad81f8806b29742118023067a00e2017c00914a61c742dd80610dae0cac46e86610eaa1d3c10d821f09b209f2010c00314a9002e0058a5300062952005ca5713f2002c0108a5d14b2295c38b8a550cae284401d88a7063e138c01a82a104fa1ad41e18833005e1ef201dca5d14b2108c52a80390482295c0118581002200ec1788a570ed2018a017c489110204d2005ca5713f2297452f80b90846295c12084e30532008c1bd800b0912296438b8a55001200e432b84d713b20a8405a8b3d12861a1c3458953005d00860018a548017296438b802309de002c4ec401f94b229543798a5f0482108c01184d9099602942fd801107861fac1bd827c801b294c38e80590fca0532005c0b5152e020a002ca5514b2002c14c8a5f06660044050800d14b602245298005087a02dc3a6877b142e09dc10f400b8112294c52c802314ba00e43f5824108461604453800d14b60014010800b00f201c40248a5514be1d34018400b8046297401c87eb0482108c2c088a70112294c0028a590016007c4ec80b50f76295402c814c803f296401c802314ba09042118581114e022452987eb0016138c13e800d14b6297c1948767101a007c533403194a610f438e801b138e122c01980310b9900865798a54803f294c52c871d008222dc5eb81130d85006e21e865480170034044802314ba00e43f58241084616044538a5b14a6002c0d581a90092297c52c8a55066610f40028064801700e42118023001602cc028804714be00f44ef8a54801700e4211802314ba090404b80390846008c52e80d30042007c680800d1b16022464187eb17fe265c005843917ca36840798aa71452015466b8e6f14b637cc00d8aa514a638743c8800514b202d405884b500da13a401f8ddf1662295465f8e5f0f961df418b899d0d56005c45b8bd7005a00cc5028824812f276452f809713be295204bc0470079019638e88b717ae1d343bd8a17138e122c52585cc8093014419e84b503fd011e01c842300462974006824113b2297c52d804194b2145c289874d12de033452a403d8072108c0118a5d001a02243f5824113b2296c52f8759088e294c52c871d0b02229c002803f11a2262c5eb803d043e0f54020403f8846017c4fd802314ba00e43f582410b02229c0448a53000a296452a843d066600cc01580bf0b8e00fa019ca530e3a262c01e402b8e3a208410f83c30916043a006ca550112294c52c800d0532)) (q (ReplayFast.packedGroup 2 0x108c52c80230b02229c38e8bc3000e01444ec804f016a12d403784e914aa0024047809f0b761b5c4bf872b135e036c46e400794be0004528809d14a90016528809f0dfe032a000c00d070a340401c80030046003439d87eb17fe265c641807b197e18dc5538a550012005c000800b084601bc2748a530482) (ReplayFast.packedGroup 1 0x52c8bf3002a2974003829900220004528800314a6296438e8bc314aa297c19980a10009001e0008a510072000c52982410016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a000804000000004008000000000000010084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a000804000000004008000000000000010084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a000804000000004008000000000000010084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 100, 159, 170, 206, 215, 229, 231, 235, 251] 0x80008a000804000000004008000000000000010084000000410000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

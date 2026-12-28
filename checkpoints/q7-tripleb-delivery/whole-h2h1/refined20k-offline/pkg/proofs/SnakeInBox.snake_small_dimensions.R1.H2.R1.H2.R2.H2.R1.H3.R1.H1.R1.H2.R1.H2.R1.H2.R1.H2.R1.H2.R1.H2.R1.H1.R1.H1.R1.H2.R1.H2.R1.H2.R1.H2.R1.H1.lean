import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374668c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1141d9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ca38c62865)) (.fork (leaf 0x11518f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1942a845)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb6565234)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x10b139) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214426811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235462855)) (.fork (leaf 0x1021c434831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10e195) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ce35c648c7) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac3284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbf57723a)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1341680d)) (.fork (leaf 0x1101b9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ca31452865)) (.fork (leaf 0x13625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x10f1c5) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61ac2582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x10d1bf) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x85)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 30 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb255d2b8)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c456891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x102159) (leaf 0x1da394568a5)) (.fork (leaf 0x19a324628c3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822e45b899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xc357f23c)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x107147) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1762d4598a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca33462845) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb8569236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x15a29416825)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba35462855)) (.fork (leaf 0xee1d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234466851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c631c61883) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x6a054)) (.fork (leaf 0x1722dc5a899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xc157b2f4)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x104a07) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x420740c815)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c436869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa25449815) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ae324638c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e234467891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c69873)) (.fork (leaf 0x1da2c45688d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239434865)) (.fork (leaf 0x2023045f8b9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x4f01e)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbd5732e4)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1101ef)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5683d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10ea1b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb4561234)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c456831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c629451883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc4d82302)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2d459893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1da3a472865)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca354668c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15422815) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722dc53897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11b806)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10e1ed)) (.fork (leaf 0x1111a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c1081f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc728e3)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639471863)) (.fork (leaf 0x10e18d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c631461883) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x6604c)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc05792f0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b452825) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1151c5) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622b45288d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846e8a1)) (.fork (leaf 0x19626c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1141bf) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x87)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xbc5712e0)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(bitC h 33 1 4 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb355f2bc)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x108159) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca324628c3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c48821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xc3d802fe)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3344684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da39452865)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3883906a0cc19031442044) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd219422825) (leaf 0xb956b236)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 98 [100, 102, 106, 114, 66, 34] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1141dd)) (.fork (leaf 0x20220430841) (leaf 0x131832))) (.fork (.fork (leaf 0x107151) (leaf 0xde19c17827)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61d439853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb155b2b4)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c634c61883) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x72064)) (.fork (leaf 0x1722dc5a839) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11e88c)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43d83d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762cc5589b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ae33c648c7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x2023045e8b9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5702e)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11d80a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1161ef)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba15426845)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61dc39833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x110197) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb5563234)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e1b1) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b839) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1c629c51883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11f88e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3346288d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca354648c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4778b1)) (.fork (leaf 0x1762b45588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde19c27847)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2e45b837) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb6d66234)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c428831) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722d4598a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ae33c638c3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x19631461883) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5d03a)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbfd782ee)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3986b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1131c5) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1101bf) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbbd702de)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(bitC h 33 1 3 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c456831) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x104159) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1aa324628c3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b839) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4c821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc357f2fc)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e434859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10f1f5)) (.fork (leaf 0x1762d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1da39462865)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ca35462845) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7c881)) (.fork (leaf 0x17e2dc53897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xb8d6a236)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10e1dd)) (.fork (leaf 0x20220438841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x112a23)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xb0d5a2b2)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233448851)) (.fork (leaf 0x1da1b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c632c61883) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6d05a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11e80c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce324638c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2b45282d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x2023045f8b1) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5602c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbdd742e6)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x114a27)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x20230440841)) (.fork (leaf 0x1822f45a8ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61dc39853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb4d62234)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d2394718c5)) (.fork (leaf 0x10d18f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca354628c3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc4c839) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15629c51883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11f80e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3746688d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239462865)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1aa33462845) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762b45582b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb7d68236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1161ed)) (.fork (leaf 0x1131a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda19416825)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35462895)) (.fork (leaf 0xf61dc3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1de3ac738e3)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x19631c61883) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x6704e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17e27c4781f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x102a03) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x108a0f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762dc59893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de3ac678cb)) (.fork (leaf 0x19e324638c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d639c728e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1161bf) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x4e01c)) (.fork (leaf 0x16e29c4b837) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xbcd722e2)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10d1ef)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xb215429815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11a804)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b448831) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10c159) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1aa334628c3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc4581300)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1a22c448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c668cb)) (.fork (leaf 0x388390660c818a30842044) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x116a2b)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20238440861)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5)) (.fork (leaf 0x17e2dc53837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 98 [97, 100, 102, 114, 66, 34] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1151dd)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c151) (leaf 0xee19c1b827)) (.fork (leaf 0x1822f45d8ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35462855)) (.fork (leaf 0xf61d439833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb1d5c2b6)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b454831) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17a2d4568a5)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43683d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13e25c0f817)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021c434851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ce33c648c7) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x2023045c8b1) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11d88a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4778e9)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda19426845)) (.fork (leaf 0x17a2d45683d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2e45b897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb5d64234)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1101b1) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea394718c5)) (.fork (leaf 0x11218f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xee1cc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xc658523e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9ae2098415021d09a61e383c501e909960eb82cc84c72444575425f92262baa12ec47714222b9212cc415025e0f8212bc40b165a101212acaeb1122176448542538ce619e457d4251953a07f4570424f8faa0432126cf611ec629d4574424b965606e2124c96f12da0432123cd1d1a6503fe07f8ad8848b22ec574424391ba2da446d424195ba06f459681ee847f18242ff41259e9604947a6423b9e2a3c5c4e789d1022108e656c8101846e0402119c10115b103ee56c8b1d01f5026604c85b715b108c672c8e6c82433b340908ece845b3db4116422f8dc62b82110c2211eed08b61108f748457270c4e08afa84533c5420b8f1684433dc40958f72843f24dc46d41bd837a2b7210eca8f152e2bea109c151090a06fa06fc0df15d1083e3e889f4813302642dc8ae08417136c57742078b3a2ba20ffc3db07c6017c209810e83fb2b740a884850279079615381e483f7054420041f995de1a440fbca7314c107d65708145041507ce08d86070c8217fa0f8c8db171a23620f7c1b715b907b61db84ff09ad07ae498893915f5079e47181e683d3247448b8afa81bf037c45b81e791ce04420f2c2a501e9078e57084ff012e08020f0cae115de135c010820083b7040c082810e81bf2ba445980df116d056e575886d02b507661c58aeb10da24420ebc3050616043a0e9cf931f45050e0a18dcc83a3050c6e541c3828637220d8c1431b8d06be0a18dc481c7038c66f41ad81c633720d0c0e319b5067e0718cd8833b038c66b4135826a33420cdc135199d066609a8ccc832f04d46654193826a332209bc1371965063e09b8cb0831b04dc657418b826e32b20c4c137195506160ac8c5083030564627417f82b231320bec159189505d609f8c2e829b053460f4173829a30720a7c14f182105760a78c0e827730040ae813b17e505a60ae8bee82cf2b542bc416595a2158a0b1cad10ac1058648f8aea82bf2bac4868b951221056e49b890a82ab04642cb88790b25054e07d8ad8828737040008dc2828332d430a8cb6827b06cc56e413992ea25dc086401b95ca0b2c00d82d2826f329c08d8ca8826b3314663813382a62b72075ccb5165232da071ccd3023e3352050cc7b01c631f2005c00b191a31ec63e80eb0016055c0ac8c8d014231046288c630016323c6358c7481d731545918c56814331f463d8c37163e30e2005c15f014205646298157188a055461a814d184a03ac09a8137027204f4099800b1f423e7c5da400b80162f0a099c13317a104f60a08bda827304f45f4413782722fe209ac135181103ae0a18c16814305640ab813f029a053c6338c6918aa315c6288c41188630dc61c8c31183e3044075813b026e2fc45f98bed17c202845ef40eb98022fec5fe80eb02b5057e6358c7882bb05745ee811517bd057609b8be082b7178c56c4159988e04746244157827e0554619413f82ae056409f813b026e300c6028bfd17e22fcc5f68be1013e2f7a0acc14f1825055e0a68c2082ab05540a78143182905560a68c22829f302c0018c0c829b306408c8c1a828704d409f8c06826b04e409a8bf6827304f409c8be6827b050409e8bd8828305040a18f9f1f3a2eca0a1c00b178105060998bce827f04d409d8bf4826b04e409a8be4827304f409c8bd6827b04f409f8f9d1f362ec209fc00b177d04f60998bcc827704d409b8be2826b04e409a8bd4827304e409d8f9b1f322eba09dc00b177904e60998bca826f04d45e9813702723e5c7ca8baa8273002c5dc413782662f1a09ac135026e3e647cb8bac826f002c5dd4135979204ce5698bc480172b3c5db400980122d84005412d80122d7c005412b80122d74005412580122d6c005412180122d3c005400780122cec0054005800a2c2c003411f800a2c24003411d800a2c1c0034003800a2c14003400180022c0c001411b80022c04001411980022bfc001411580022bf4001411195aa2b4457b410f95a62b3c57a410d95a22b5457940f5959e2b4c57840f380162b2c00440f1958e002a077cab5001503b6524800a81d3291c00540e78f92001a072c7c7000d037e3e0800681a71ef400340d18ebe002a067c75b0015031e3ac800a818b18e400340c38c6e001a05bc633000d02d631580068167172400340b18b86001a057c58d000d02b62c580068157162400340a98b0e001a053c585000d02962c180068147153400140a18a92000a04fc5470005027600385450009026e00385430009024600385410009023e003853f00090236003853d0009022e003853b0009021600185390001020e0018537000102060018535000101fe0018533000101f60018531000101ee001852f000101e6149800480ef0a440024075851a0012038c28b000901be129800080db092c000406b848e0022034c2450011019e120800880cb059c002406382ca0012030c1630009017e0b0800480b3057c002405782ba0012026c15b0009012e0ab8004809305540024047823a000201fc11b000100e608c8000806b02dc002403381660012017c0af000900b60568004805702ac002402981520012013c0a50009009604280008047020c000402180fe000200fc07d000100760388004803701ac002401980ce001200bc065000900560028025000d004e0028023000d00460028021000d003e002801f000d0036002801b000d) (q (ReplayFast.packedGroup 6 0x3b1a090c1211da90d2673983479cbe0d1672783439c720af671182a9852a38320d8cddd036106866ed81a0833f37640cf42a39baa066214ac1af05460aa46e982951bc50aa61548df085470a8c6ff41439b46050a0cbcda1032d062e6cf818a8557366c0be41af868206bc1558d99057a36a2155c2ab1b6d0d066c1833f9ada0cf66ab833b9a820ce669882d39a360a5e683819d831233ca0c9cc9702d1062614e8297033a064c65c8c9503110a5e14b8ce4853b31fc14dcc5918d905765f6815c83a72fac0ae418583a6061414d8f88830b06147c841d383a60a7414d8f86853b06147c74125824a3d2414e8f3e824b04947a942ad855a3d1c14e8f3c855b04947a8429985323d1414e8f3a853304947a741d183a20a7c76541d182423b620e1c1c3053e3b220e1c1211dad06de0db829f1d8906de0908ed2836306c40db82951bd506de1548df883630a8c70341a1834206c414a8de883630aa46fb41a1854638120cfc19f03420a546f341a1855237d20cfc2a31c0506660cc819f052a37920cfc2a91be506661518e008287050c0cc82bd1b6106661558dbe832f07440cb82bd1b5d065e1558dbc8317070c0c582bd1b59062e1558dba82fb06c40be82bd1b5505f61558db882e705cc0d0814f197a06620b9c29719d105a60b4819f032e062c65d4169852e339a0aec17d036e0a640b9815d02d20ab212dc04315ad01d67588eaf02c22ba200dc00115ca0b4c00d807504b5048e08d81770296048a19bc0010fbe1e943b7420f941e083a043c1190176025c043423f823608fa19aca99153a2a7c0fd8ae0866704d43a741ed83da2bba0aac5d90d16055208ecadf0d722d9c35b40fb81f603fa05cc11d01710cc626b8aee865f1384577432d8dc22b82195c6b515bd0c9e3598ade864b1ae456f4007800e1d8218ec66715b50c6e000876e825704ac55b412d825a148206cc0d915ad0c663928ae2862f1c845714315823a172a189c8b515d10c46000825a861f2064572430d92262baa180c90d15d50bfe08d81228597046404340d581aa2b5a06bc0d715ad036e06d8ad6822b0b2c5724031822a00c20dcc1b915b90b261648ae4836b06d456e41a7834e2b6a039c00300e5068e0d18ada835306a456d41ab83562b6a17ec11b0bfd08161028ae08407080c570420984122b8217dc90b15d50b461688ae4859b0b3457242f98cca2b6a17bc65f15b50bd64088ae485e304b456142ed94ca2bba004c00915910bae3938ae285d31ac456f42e794c62bba172ca6115dd03e607c8ad881ef03dc56c42df89b22bba16ec1190b2506363918ae282ff1c7c57140458012149a021c04500862b942af8ada829f06340bf8c9b193a324c6488c6b15ae042c56c8c7b190231bc0a78c5518ae0b562eb8aea82ff05fc63d82d515ae31ac637814f18aa02fc62b41a5834a2b6a16ccadd02ee052c09e41cd95ba05140e681b484272bac4858b9104c500761d880f48033007400c821281fb03f456c42ad855a2ffa0bfc17f190909361268f6685af09347b242d582fe321a14cc299185506de0db8c3a859f2b7c2cd82c795be1ba435a42c59c6a0c3471b42c39ad21bb46b542c19d0a23a474342bf95ca0b2c03c82cc800b001408742bd9b4e04d46d242bb9aee35e46b48d6b1aba2ce46aa42b99c6a213c71b42b78db22b8215ac91f12362b9415082ca8567175438f42b18e621c82157c151081100fe57282d3161e0b3a01cc03f007204f211ecae104120804204802904d5017602e857115b106ee504828c830306ec56e417591ca238457d415984ce104c1ef41578b3a037656b80dd161e036209fc48902de116209bcab90ac904d65718135047a2b7209ac74b15b103ae325864d0219038e1d6846107b5038656f86b916e61ad2060c87910ea0432050caeb121e2e6c485400b81d60abc0718135029a330c09b818102ea002c09f815702b2328c6488ca518aa31ac0508c551922309c0608ad6814330bc62180a118ae31546498c91186e30e407085df15b102866288c3f189e319463a80a1191105d60ba8c5f18d631ca0c0cc6b030231d4645800b19490abe14b8cec81d7340467f82af19de03ac67842af829a32fc0cd81ad031f0a5c675414d831e0abc0bf8c8b029a060463b42af994205fc6428c7b18fa327c6498b25192105fe0a68c6b18e5053e09d8c5a829b04ec0ba8c60827705fc15782b1029a053c156813a85630a6461642af836e30f2156c2ad15b22fec2b88bfc855b2fec02e8bfc855736cc0038db4855337b40028dee85472bac6fd87ef1bf90a7e5758ec1127a3afa14ecf3704ba3ce2126c24d1ec613bc7b0424d849a2bba14dcf83025a3e120c2cf8b00123e320c0c17518ca06140db8157188105d60c0829b053205d214dc1b7187d0a666138adf1852081a14bcce115c6193c67142959bbe1ebc6f0420184022b82149c6130d610a4656e81c5009e07ba0dbcc37013230e20d9ce2f1c86391471a8e371c522d2c70f404b95ba06cc02581b6851f044408e810e851b27e45cb89f285171adc56f42898266026436b8200850f213c57242858d5e2b7a141c329063e043a140caef153225ac52f427f92c2258c08642798c8e2b8a13bc87b15d501d603a810e84eb11742328af884e71cc439a8ad715b6010406b42718f5a2372136c7e10fce043202ec05d15b9) (ReplayFast.packedGroup 6 0x3e607b8b2101f1116e04c88d280f72b8c2ed807a81f72a74534407b80fe01ec22d8ae280a3014407d445195b611a4228445b8e620ebc18b44578d1a29cc534444988922b72228c0410349099657282a104c9112e3d4831a840b2b841048b1d040906e656e81b9162606021d1c7d5074509c649b82708893013c222c23702790b5656b87310e6a2b6c01d80d6817f02fc16a8ad881ab387c71f8e410572382c1bf402d81aa00b406b4443820e042457c442995b6184c50482f687ab1f8c1ea41938276064c20f8c7a85a32b941648b4705a10f564a085d505f501ae1c889470619019e035806703dd0f3e08f811086db0f3c088414f8282341456e8adb19e207240a78d0d1a4101d603a836c836f10a403a81b685330f5414c412180ea04821a8c14106a10a8e1f882a282fb05041f8815d02fa38aa0cfc3f1033d0ce60a0815d0672362a0d0c3f103410d6e1f8835a82e705040b944418282053a0c4c15d028206220a6c14102990a560ae83f102820a5473a419982820fc40ae8198868f05040ae8346863f05040ae831e855305741f88141055106be0ae814107e206bc728433f82ba050419f433b8282057419d443f82ba050419c8d84852f05040ae8296833b05040ae819c832705040ae8192827705040ae813a85a705040ae82d31abd06b600581ac871705041f8815d07150d2e1ea834a824b0f54092434f87aa0d3a156c3d505590a7e1ea829e86e310a41b8436f88520dba0e1c0750385074603a8ead03a110ee2148ee4887310a4773426f84de2ba221bc151041110d615d8d3d1a8d036e38587070221036606d8b0d01b106f60da8b33037910ce71a828f1c6d081e1038ade886305740a08d05052d10be166842d860e0c2457c4427926e2452212c1510301066e110834d045a109a005c141033610b4681842b084a002a216c173001510ae0e48cee88533b6c1d58edc828332d465b842902822b7a214c13115b50f561ea8adc82bb057456b43f187e22ba2213cf81030910960a7814c8847277c4ee81108843124424289f4883f324c0858c9083e70434124861f03e510764af8a6888372bbc54e82e68833121422c40b785d202dc195441789ca138a208c2291e41103e3b9831a881b3c2478e44059a2e075468c44039a0a0cf21ffcadf0e761b9408e41d395be0c9c5b7832a827731ac09d415d83a6010c0ae43fd9a2e19bc68c41c99a2e072468c43fb880a2d0c20443f99a7e351a1fbc49115b902e604a80b887eb20f45c4883e87e7013c0da43f19b9e09bc6e843d388220f4a1f6c6e507d90ec657086e70761045e10380d48227324c6488113022e043a1f7c79d11bd0fb63758afa87d739f474943e9878e079c46c43c796d216b41e340ad85ee02b417c43e79406283457d43db8f5a28bc42143d59e8212447a143d3881e2be21e8c6e902210f3e37483148797166c45e43c9881e11fc20443c783ce04443ce88dc815f1e1417a80af061d0f16231813e87872a1c57440b185d202c41454033806600bc06d43c1945627fc4fd43bd95ca11a40208114876318741964009946200220d3cadb057e06ec0d343af8c8618fc08643ab92f20f0c57743a9859a2cfc168423f8c7e08fa1d3c95b12ba04321d1c77906350e8639886450e550cde4ad8336873f018c1f0439d938a271c088424b95ba092c0f7439b8c8a28244fe43378ef60cda00ec3af00390e660ef81dd01e90bfe0a582fe8347068c59881a4837707040e2810e806f19140dd4031806e05e401843978b9a0b721cac96712d204321c9c7a306350e4648f8ae884df09bc3c38ae4871f3bc478541b79dc23ad40db438d9d163a7a1c5c2951cf50e167308e7a8707398473a43819c7639421bfce0f1c490aae7078e2a85470aac151437d9ade36121a4cd6f1b150d1e1698d58868b350c6ac43439a86357a14bc2971a6506260c48d0e868333d4687433f8312342219eccf51a110af615483491d190aa614a83471ced0a5614a83451cc50a560d783431ca506be0cc82bd1c7906660be82a91c4d05f614a817d033206bc6eb4295852a38420bec33b02fa0d046ce433b86720cfc6c34339863e0cf46b8431f85a60cec6ad42d385a60ce46a242d3852e0b4c69a4297833a0a5c68f419d8312067468541898326062467b42b195c605bc0bd82b115b50a3e194885510b60c7c147437b929e160214ecabb0ea50a6e55d8710849b2aec2be41699572289209dc13b190205a414e8c98832704ec0c9829b19050496092824c869f04941a7434b86960d3a1bccf131e4d0dde7888f2686eb3c4c79243739e223c921b8cee91dfd0dbe7748efc86db3aac0e8436b9d063a621b4ce811d310d9e7418e9686cb3a0474b43639cb239ba1b0ce311c8d0d7e7198e4686bb38cc724435b8362386a0a1cd9102850d666c9814286af359c6bd43559aca35ea1a9cd671af906b669d8d4e8017002c695419b801634a209dc19b027631720cdcc5918e106167bd8184831f3dec7bf414d829a344a0b9c14d1a21002e0a6800b1a29053e0b98cf8829b0d4c0c781ad0336053c0a68cc086a705cc67e435182e633ea0c2cf7d030908867b78220849b3d7c126434f9eba093216bcf5b05ad0d367ac82d6824b3cd4092434b9e660492156cf3105590a7e79782ac85333cac14c41d19d7a07420e1cebb0385048675c8121053e))) (q (ReplayFast.packedGroup 6 0x91e6788adb15ba34140e4824681ab14ac24580d48aaf38a42a6455595d6246c3ec83008aa736340cb45519a42149a2a7c9f5174627c22a6ce3f0a55091e19e82468a97251c12f45498fde2baa1c0c2471a910df6123834485af0a64116c2d704590d5e1be82a306fe0d5c1c04547868a140a2a0c4671eae15022a2ca6f14d1150e6c4818a8a833c34790853f853e066a19dc33b054514f622f84d08a770e4429745398baa250428b45378c3e129a29ac055017a00c2299c23502a514c6301861b05f90bfe0ee82fe849b09342b3452f926e1f8c12f452d8e622b7a28bc91b0fb22452153c5b1054d115e4b58a9908ad14461bf83808a171ddc22542498146092207cc0f915b112ce5778a7309650a4e56f8a83052513c66b4850d1ad5137e57186450d1a0c5a154c2a905820e320d7c3e307be0f0c0d743c795c6191418b439389860c5a1b6c4df078e079c1b6426d84da1dec4b08392899b1dec1c944178a1a043a1f8c9eb05c90d3627c8416825b13a409642bd90aa04420dbc34d0459057627284e915f1050628884f10a1613340db83f102ba050415e8e9e8863142c2788430870314441c0417d8a1613c4266817c867313c4285833886c714441b142318a2208c20c4c4f103110a5628884f10a16133414a434789e2142c1a3431f89e2142c18f42a98a22142c27884cd05510cfe278833e867713c4285833a887f13c4285843e852f13c42858296833b13c40ce413b89e204ea123c50b048d0b4e28584f105a506b628581ac8017142c0058d3b1aa10e2e288850b09e213341c542218a2e0882116c517045914ae2888e548a53142c69c45278a1634da292c5111cad148e07589fc865f2bbc1978b3705bd0f4637383d0835f04c417441998a1614442788199070214640d7419b8a2e0d3c0cd4521941219144f9451f87ee12144f843498a1613c419f824708560a5a0d2c349031504a656d804115b604a423a81a48a3b019408743a18e8a1a041d0451b95ca11d416445199c3e122a28bcf69092a3daa288ce4b15d6221c726450f9ac60aea286c6ed04362b8217fc12905fd142e69684c31a5d10d65708d551ac210d2284c4671e19141e3ef87e50219140e1be82a28a0335a410b8d6a89eb13c456c8c7d083e0672279c8d7173a235218dc10d08ee0c6a0c9c19309e3315405f8c5689b735246ae84da8987130c57144ef887638b2276c6890d16043217ec64b05f913ae71a82831c6d0d5e71a83cf1c6d0186030810e858f0b1c1ab418b899a062a151c4cd0545065e266819686b313341ac4143899a050a0ccc4cd033106be26681ae803b0074230845883ef2bbc43b81f689cf258c25343f99aee0aec16183f889c7036c56f44e19a2e19dc68c44df8f3a238c12144dd9c6a216c71b44db9aea34f41a240c5815a031417c44d995d6246c3e7825e863b0c745b182f8826304c456f40df8b36037a02fc0e308c2017c1f1446582a2119226bc133040913561fb8a2f03f5134e04a849e88030bf4099861f15ba123c20044d195d61f8c0ad44cf891e07ea266cd97044e36520a6c14d1a0a3432265c5f30bea0442264cadb0e6210a2263cae508c2098408a44c58f5e09f441c41fb89fe07ea261c68f15bd0cae57d86eb14f60caa260c8d31732235225fc9fb16f227c221cccf106822b6c6908d230392340c19e4357816e04421a9c35706a635a46b58d611aaa2ce46a9442f8b9a174409c4371817e0c5a0e8cae504ea10ba03ac07506e1067e0e883708317062c0cf417382e634920a6c14d1a4d0dc621c8370836310e477d412182423a2c75241a183420fc40d88e1c897b068470c443b8342385a090c1210875070e75481c2892b2aa42828ae0844f12541138ad6892b2b6c39f8ade88f711ec57540838106125205cc0130171129643b845687ab020c2524325864a2b7a07dc87101f50e5e1ea8aea855f118423a825d15b6191414642a78d16165c1cb4031854e00c2042c4ff055d02060428080879f2154141885b079d06f60de8adc89731a24303863f05f90ea61d48ae4866f21d419b434186a20d0207ecad9012a03f20f9c68503e511c63f687eb021911b6238846d15f112de53982e687772a7417343b987720eec07a44b38d1a0b92258c78515c912be75381c283f32bbc4bb81f888372bbc4388a730d0e106a251c8710945129e30582fc894b01fc43787a909290bc654082f0894704e407d43258c061b9c19240fb94e61a1c07d43b38102043216ec3b3076a03d20f9c59705b90206040807d0d0607ca05fc0bf15ad03fe56c80fd162603fa1b7c07506dd12861608ae8893f2b6407e8b15046512764ab8a2f0735126e747849988763a8c09042539a2e094c68c40c5818a0442089c0130022044c56b449794fa0bc20c6c18d17020c5a24ac27f09271dec18d449185722b92245ce35169638da1c6c38d036d121e575888705f5120e3f580ea849f1f6c12744818bb61764124447f8c9625bc4f8447d82162b5a1e1c3c315bd052620a814907f511ee23b810d0fd60bea06cc0d915ad11e65708d53058635746b9419395ae31ac0c940b983b602e2204c40100ee102223bc881110a043216ec8850b660b7215dcd790576354c6ae44739ad2036c6b5446f95ca118413241318262185456d446b817602f407a446788723be2232c4850801117e2ed85d90219) (q (ReplayFast.packedGroup 6 0xb143228d3d035a0f146778441029a352c1a982c11ce22b7c398826f01de382c11080cb004a008c0108e9b03260bc40b68ad918fa351c02d841f1ac60aec2a9843b06be08c41b2818d1412278c776836f18d610c42ca85431c2606cc2948e7d1d2612bc233812d003a08dc11c814501f2041c084838900b2078c09881cc831b2b7c3988aeb091219140768b3f08b209840bc811901960bc456c841f00b634f41e28cef032605b46a38c7d1d36008401180ef1c16396c162826f031a007411b8239028a03e40838109071205dc09886130399063673882c11a7a06b46778441029a352c1a98d7f0442358c15d855308760d7c11883650c8a2b7c3988ae108f2150c6828e1318d60d240d9818f0a520aac73e854d1d2639942578e79033e3a3c24c81b1023e184c3038eed0319016610081f50952019402c83e083c72b7c34082eb0d8604720e6c1cd037a05741cf4177804a078c08fc0ad0845032e69e81ad078a33bc220814d1a960d4c24480ed167e11646bf8aeb04c203bc705822102f204640bb8e5b058a19141608e7115be1cc4137811f1412278c7768e9b03260bc40b68ad918fa31ac6a3805b083e11ac2188d63057616542a985430876384c1af81b3046214a41b28e7d06de3a4c2578467019604b208fcd3d035a0f146778441029a352c1a9848901da2cfc22c8d7f15d609840778e0b044205e408c81771cb60b1432282c11ce22b7c398826f1d36064c0b68d471ac60aec2a9843b06be08c41b282f115b231f402d841f08d6047c30986071dda0dbc63584310b2a150c70981b30a5239f474984af08ce032c0c6411f84c2122459f845902ee2b64235817910da0f1456f826f015a108c570855d003a025c0ef811f06260b2a096c64515be1cc4570818d0d02181c17e811d0d7a0baa065c09703be08dc11c82cb01f20d340838109019603340648389025a07420c6c4711afe21b41608e7115be1cc4570818f0d020634155807b08be15342518e651eae39e474784991dea3c3c1bc841109e7066c156840d0902112a206cf0104521032189c1e7040e0c4a211cadf0d02166408e82eb11c61afc36084f30f390bc649d85d50b560284344847081df21b449b85b881db2bac57287d9123621b412f893681a7077409140d190da0be407680ad15be2a0c058828b018a108c07780d101a602145708243127207ac0f482f082f305e42d745bd809a018c0dc45bb826604f22dccaeb123616e211acad908862be411a849e8b731f6412f45b795c208dc21b45b582da16ce21585508b631d04175418d8c8a063224ec7e3093908ae11589be886f2b8427f81510401100e57084ff086d0c0e39884ed062d04fe234813e82db0d04201852680f32b64025816c80e3246c127854a80632b64038816c803b2b6411b805b00620a842448267003a076c04b849e80e301c403c830289a72b6408184d28aff0f4c2bf43fb828e10541fd401d84c200742d7c17701e9148e50389570a45165669e8d470b2a2b7a173c2e717520b9207ecad9020603f22d5c31716d60baa2d4cd73032d169e1268166891703ac24544f595ae31ac27a45a59c860d8a2d1c50305862b7a2d0cadf068e168215cc2b91c1516861618502896312c417a45478f0a206a0c7cd530a8e2b820c2c18f0309167e46c8b8911ad15de2ea85768663130c34683308abb0f0c539832e834b1a3405b418b834a15740c5459d897a38b2043c1df010d0f2e47383ca845f2da411745998d020f4408e45958686136a1d3c5db0bb2117c1d3877b0895164e34083d10d75164606181e68b1f11e42a144cb9926132c648458d8b3616b418a43b592c20ed22c5c10b04e5162609d833c8b0f390c29445859ce20e0a2abc5571cc914ae4b186950c0a186417e437f8a9a14ac26e837f08e6140a2c1c1c3033d151e56f8d3d0586151a14cc58315d508b677b8f091e460a7c092818f030a08b414c8f1d0451160e49b84d88b0339fc749457f8f5e095a2b1c1df0a61002655280088a7f040c08381050ac5098e575893b0baa098a29ec53d15d509b6325826d01d514c6570823703c5107654e841c8a4b06c478682291e420de429f435992de1a2429841a186b206820a1c14303410d6e1ac835a8443050c1ad418f8442063a1b1c52506c514be2928e6a8a531494734417382e614a20a6c14d0a51065e6c781968a4f348c29344cd90da2baa159c2b315c50ed643784cc810714bc575407f80fe020a05cc01101710bfe1da82fe87bf25741ef4575807604140e2804f00e50a8e2ba82a2884f246c213453395b2110c2998af880a32b64082805082db076c0a9416b82da05ac07a443f887e0a8a2bec3d501d515e63f189f08413080401482088ac335cc0d244db8ac2136a19cce711cf1062e19c818a87b724dc1ed45779276145a2bacd3d087d06ae48d87d9061906a60d58b0d0351053e0a78526887310e4293452b9c8214aa2b9c27305d515c609a82ea8adf2bbc09c84b28ad30eac1d284b28ac704242b145658bb211c22b1c3a502ba07fa2abce130aad15862ae8d7283332b7468281c90331157e575891712660c32195c32b15bd15761618d54882f085c20b42ff82d60bfa2acc23701ed14de6b48d6b08e6086c10b800489171f8c2a742b38e8a0aca0b3c05d02cd0f7e341853687b30f7c5a983d8857b38d471b84dd0579) (ReplayFast.packedGroup 6 0xc2c1828489075a19140f78adf0e6202cc56c805b004a00e40be8ae5003a118401f8307060a12241d6864503de2b7c39880b315b2016c01282eb026a019c183830b060a118456c805b075a12241c482db062205e4049805f02ba072c02481b480cf054c08381db00be057428a84fb008900e622c85150a260bac09a806300ae00e40ed831105b6012a031c30715b2016c272815d046a110c02681d700c6072c06f83d8809b009c03380dc80732b6429a805b0912015c0718093007203d2024c04d00920f62049cad903b6043c049849e82fb2bac436829881cb21b414c405780c60f7402b80df809206fa068c86d01da047c46d81f115c21ebc0fd40c590da0a62031c063009a06fa05ac60d0b2502ce57585d515be1cc41e3404b95b2016c2b88152804b191400e848915be1cc41b882eb15d616ac18b807b026a2b642ec8ad700b6012c2448adf0e6216ac56c805b05d600940fb8aeb062e176403d827f0165012e5728461007e282413f8305009602d2059caeb0bb208fc060820108bd00960598adf15d61cc45418613003a05bc21e802512fa260417b886d04b60ad40768244804b02cc21e816f15be1cc42d58ad900b62bac56b82eb026a0c5c1b885150c260eb400e80d115ca07bc01f8307016a009457084d303ae05140de80570396018c0ae83e4816b21b454186130e6202b417b82f904b60ad4062877b0f06117c25c80b501be0442062ca83133e0f2c12288e3018903460b78adf15d61cc45418613075a12243c28a1b133e02b410940b395be184c24483ad14121cc41e282f715062bac0598aeb15be0ac403d85d904fe2bac24483ad14122b7c3098731078a02b454180b102fa04443c180d1133d02ce22c846115ca1e1448d855b0fb20c3c10a80e5018a166c35d80b3099a22f210ac99f04fe165c1494213816203461ce80d084032bac48d824f07460c3441741f7826a16ea073c06f02f1034656f8a830162031407380d08197032c57541f595b22b8411b8ae5017e117c56b800103de00fc2698179060e075c04b8145040213e411a41f38baa0e820f7c45d061200fa0f1c42d04ea16e401f41d1928e02820e6c16f036706ec0df402390da008a0d6c59705250686398861305f1066e3a08174831f19cc0dc40af815e2b92069c07f07aa034a0becadf0c1a0be4061811c82db18342cc412d95de1a340fb412795de1a3453982e682332a74128823715c104265778699077503be0e7810e803b00745778aeb10e22b7c3468a73096624dc07785db0bb204e2077c3f101410336577868d096d021e0ba88d880f3025c0bc40718ae203da00ec01d15d60a84572886d053101661508aeb15ca21b414c4031940627f200ec3ad0c8a007456f873104de03bc59f826104ce396c56b807100f2130c34086890d1600c456f868b15d61cc4178403195b214d40b680310c262b8456c823715be0f5c541812301ea11ac0968097050a127c10381db010e051425d820080632b8456c82370a6a016c1338261167e2bac436826f0912016407a81090246176c23881270142251c018407995d621b428a8adf0e620dc4175807b0b560c5c09a8ad90bb214d403c8119021204b408e898d0c0e016203ccd3d15d62b7c635819306a205346a587310b5631f456c841f031216d46a38d63057606b41a98d7f0aa6068402d83170bb20bac09a807b06e20b144368e9b058239c42448ae11aa611e416185431a0a012c25e834919de0d7c0c782311c2a0d940d985291cfa3a4c257819f00f2263430386571dda043468c846702fa15347328e791d1e126477a8f0f08220de4251847113c63d5c22580c880f32b7c575873105d61d1c3a085ab15b2016c18b85d9026a0dc44368489023a1bac35e807913c612e203cc45507ce11c403c89170a9501c656f801d15d621b407780cd00e21a04261848903361a2c575873105e1066e56c805b0a6a08dc0cd8097086d066e13082d901e9065611b81fc831b17640f9416d817e1342084c0f5023611c44f1810d0636112c069c7af099d03260cd840d0559009650c8a13004901c61338261167e2bac28a8adf0e620dc417585ab062e04d456c85d90a6a046403881310c26181c02c80d301e901c656c853500b604d413382610912047409682d901e9016656c805b09a62bac2898515012e077c24f80f9020e04240ed80710192051402c8086825b2b6404b81df093e076c10b81f482332b6402d8adf0e6212240f182d90262184c07a8097093e041c08481db028a0732066c0ef1cb6099c162801d15d621b46bf8e9b058239c469e81ad15be1cc4137848915c2354c161868103260acc1aa837105d601ec18b83511a0a2b6463e813518d617640a68d0d00b6107c6a585b5069235842ca818f07f2065c2a181a1097a38541af81b3046214a41b28e7d1d2612bc0cf811915d621b448d80cc8233382c155854d1cca39e474784990362012c08f86130c0e3bb40868ef51e1e10441bc84a308e23d5c279404b95b205bc148804b03de076c08781950466009c06e40ef95d621b4572829881db047417c80ad0b21033622a87d90a9601e2064cae1019a03240e88265042a07d2065c50702b500964368adf0e621a041ff82eb023a1d1c36086eb0d7e05d40f588d880472bac49d85d50425007656b848901da2cfc22c8d7f04c205e408c8aeb1cb6)))) (q (q (ReplayFast.packedGroup 6 0xcf2176cadd02a21112174cd7f0aa50b9e2ca8d7f0a850b6e3a383ec809317642ed804905090aee17182cc838b0aac0e242699ac235da0e2c2bb06fd06fe134813e834728bc3f189fa80c31f6429140538262068a014c053038a06fa00bcae102a2005c2018437005201820fec15100ba0b6c0fe854e85cb02ac42142df95be1a3414542db80ba0fdc09e42d98c2619a203ccd3d00f10b4e32583de8417082c57740058a020014239423d95c2054411e42cb95d61f8c0eb4039895e12640cf8038858b08dc0a881bc857714642a642b79c52093e2a6824f1c6d0ace0c98246809b0e4402642a7817e0bea14cc3d103ce1634088421192da0842069c0d315d50a5e2d688e711bd0a4e4b687eb13f50a4657184c30a5a0162142c10d0f460c6a140c27f0735082e4af820a80c301840a3810e84f724dc069c86d01a509de0f3879d10da057a105ca71041509d65158a3107d901ce23481e5044100ee0e2804f020a00ec00c807284bb2b942348041057d096e572891b0961052627f83a50291094600e813f15b507fe0ff8432849f15341bf88551c6909162c28e90847f1f841da423590e2257c2a2422f8266054415b41c195b60ebc17b412f95ba1214212406395b604bc0e08062844305bc20c4171862e0c6456e813500b604f413c817115b5024604d8091083e132c56c417382e6345c0a6844119e233bc59a8d1884330974511416395ae010c0b1416595ae010c0b241f7890607da03cc07915bd085e43683a681930a5c0644177852e05da026c04d15d508562cc8ade8427220c20e4195832a2b720a2c14515b1008e4368022827f0a8409f421190de142a106c87108ad082e57782ed173e0b92100cae1045e0cb202cc5ab15c5003e43982a6801b003c006805883ff0054008805883ef1934075864b0182124a0fac26b0109022656b8103011203620d1c1a315b506065718645060501860c0801700c100d657183af060500be0178027040500ae01a802b040507be02281e39e1a0dda0f0c86d0aed005e0c080170279075e57585d5128202820e5ca2f090215e2071c0e313e906e60fb81b5966206d20d6c27b099d06ae19c8e94835306b456f41a7878629c419740459e0206c4786804482830a541c6814105823972012c025021d062e087826703fd05f656b803d020a035a0bbc0c90a85057e49b824282af116c1194145846e134a093cadd0376043c0a381b8823f054411b820c8233017441c410990b20fd207bca71072a29a2077c0b90422086457c40e58a1a02e2071cba713e5037e1a88add1a0a34342da40dd9a8e10d46b183f881a706ac57540d1926e1f8c3d68838819b089c2618316805b2b6c56b8ae5008200b40d340c983260d4468685511a920b4c26d8ade818b2b740c08409037502ce50489f2812703145754079863e062a034cd55087d019e56c80970ab1018e0d48ada80bf2b6463e841f067d016668b8d1915ba1014077405795de220c140404d82be0c34024c7df08bd01167808ef71e123c8c06440399e021492010c91d092d007602c801d15de2b7c01083ab10e212ca010c01d15de2b7c0108871024d008600e8aef15be1cc401084de804b09ac13d840a80432b5c05f8adf003a2bbc244802115c2054443880cd0a0a0cd41fd840904fa009400e8aef15be21c421784b2804b2b6402d81db0472025c0bc8118804300745778adf14e6008408440238f9e109a010c01d10e22bba00ecad700420eb400e84890046009456f86810d121a2c5708aeb00722bac062403995ca07bc230803f08b211c428a851309a221b456c823700b602fc22f84d301a6075c0318056804b008456f87310d162bac32282f08047008426183ad003a2bac0118ae508c200fc1858305004a00e456c8adf0d021a34344868b15c208dc06580bf08be01142698001095a12a40878179028a0782022c03915b2008456f868115c208dc3448731004a008c572801d08c200fc182830b15d609e40b783ad017e117c2698001021e05e402f81450c2628240bb4039804a2bac01085d51276121c56f86890d1611c2012c02315ca00742308aeb0042130c1d68025004209e45758adf0d161cc4178402595be1a04344803909d200940fa868b0d12032a01ccadf0d022b8434586890d1a2b9423084c3075a082c16f84fd0a2607d406540258d022b8428a84fd0661008e575891b0042008c56c805b15be1a04344868b15c2093c11b886d06020c3405f845f128e03dc000807880432b5c56f8731004202fc1e340218c8a008401c8adf0e6202cc56c805b004a0eb400e8489008a2bac072404595ca118401f8459060a0c1c18585150a2612b4175805f07c604d40ed810f093e01341e9402180722b7c39880b315b2016c00e848904f20bac09a804915ca07bc230803f060e019c25684a909ca13a4022848900922b9423083ad0072019c27484e5095212d41e1801d007e0c1c0f78adf056209e40b782770e6202cc56c8aeb128e0e2416d81e3046a110c04c802102f2000422f860705d203440ab89e300d2100426b82fc808b01142994067804a02cc0b78aeb00922b9400e8461007e0c2c182827915be1cc4175813505620eb402f80e303ae024c09884d302f22b84000811f08be047435e89e30971012601c8277053100e656f8731007202fc1e3403982fa2b9400e8461007e) (q (ReplayFast.packedGroup 6 0x1e03f80a9014e001c01b40218e66281401040cb940e246c2a340a38362078a01bc7e3049a00da03fcad900ba06e201ac03515d5019e56d87310c26282432280ad04b900d601a856d006a02a4052806702ca2b6a033cad705ea01fc01a8ae901962b640518ae1046e02ac572805d0fc621b449b83db054e06fc128806709a601ac12540cb80fe2ba43f1833706fe117c26840a385a615ac19b818d021901fe01a80a9014a028c0658ad715b235fc17a8ae5006a029c05482c31e0231ac162831f18fa0d4c0a68d191926022c04682bd014a2ba402c8e0b00ba059419f8cf10a1e154c189807f02de04fc70f8e9b09de34140ca85a502ee354c70983470b4238a415b8511067a399c73f836b1ce20d7c16080fb1cf23a4c7ab8e8f095e34f424c8141036207ba065cae115b216dc04a8ae9013205540a88237051213fc02e81cc8147059456d407f806a02a4053800715d2063401bc86d0ad61f8c11f826d04fe122c14683c1106228c4502817502bd00d65748a8305ea00d457483ad053200dc14c8ae9019500de56c8ae1046e1f8c19b886d126e00dc0aa80990b6d00de1da80370146085c276835903e2139a01bc7e302b500d656d87310c261914214809f073a17540f98ae109fe0c1c13f8037006a21b403f43078e621a2c2cb86b083e3079c0f840cb85a60cdc22f818d01950a661d68ad915d2017414c83ad15b20bd45728ae900ba06e214ccae10b6e08dc27f8151013202541448155039b21b43f1823f04da122c18381cc83731f8c340827710da063411f893704da020c29e82a7060e0e444b184a70a5606e414c847d0ae50cfe1c08d05067d0ed6241857c875b2ba4165425d873a0bda0b2ca0902c906fe29a81be849705bc226844704ba092a09fc3b7027d0e7604f85a702c5018651780608693354c1be8d05067d0bd60498ae8800f1cb43a086e5000d0b6657587cf0c8a0e74126caeb0bb20d220b2c7310c8a0b6207dc95f01f5008e22f8022815f02bc17a8167049a059205ac08d013a02d20e6c1cd076e1022144c05d07ee04f20d9c209036503060608516837b017409981bc83e307c427f8288869b0cb41a6819703922b6c67782f100090e9e0cb82c30b51065e1c0819687472b8406384170e1d0e8605f8316873b281c13f89f280631914018419187f600920c1c191030609020cbcd551aba0e740cb421394e2084a0fec7e30c8a07f21cfc3c302620d120ffce0b03fd0406709810083ff07fc15b83fd06f907fe7058ae51c520adc2a681ff06f90ace43782b282030c6408040059aaa357457085a9032e00141cecd3d06f90e565158a0313e90dfe517847e86ef257425341eb9eae07aa1b8c0bf078d0d8e56c8095020608ca0e9cadf0d021bb408e407f8fc60cdc03f87af076e1192070c0bf0141014e56f8a8301c2074c029832686bf39c41608e791d263a3c2c1435d83ce087a1adc5010609034651780d08683192c4f943398a92251c17d430589d61242167c5a501760ce2080c587068202ee28c8e28812f2b6404b805b03b602ec080426795ca0c14133425987ee2b7411b8151009e04f20bfc4c3026a05fa0c9c1930a4e341417e418b84b2062a09ec13d15b905ce56f8681059e162c0b94053844e014a164c26f05910d5656f823f09da0434305811c81b7036c381870d10a22bea1a9c551085604ea18ac37d08560c220e7c1bb021e073c18a435195c20e642db41a183422b6a1a6c14d08690d265758937110a0bea1a2c3e1167e0f721a1cd5d0b5104ee09d85271a0a16220c4c32d03110d067228528867b391429743399c8a0d8a198ce430a5d0c0625e8300863312f4717431388760c020cbcd75032d05360a68d4c861b10c41a1430988620d12178c4311a91064e0c98340858b064c1a8413b82760d020fec1fd15b90326575800f05e101de03b8ae0802f005c56e4079819201e20bdc17b05d50a162838284856725b4189427b858a2b7213bc09d04ed09a613d8aea84230c6457141738b5a0c320a1c7d70421037e046830880b331ac005819301be35fc0c98351029a0cc434081730e62191402c400b9afe064c1a8814d01be002c0a18553056609a2198c00b0661092e0dd824a8567341456e8ad918fa107c1a441739a0a05cc0a7800b1afe050c2a982b304d102e601580b8866b05640dd43318286154c6a68434865f07e44ba845e865b04ec1a842699a9a3524287400d95c2354c1618268800b13c400684e10009099e133803e8017002c6a6835281bb064c1a8814d001634f46a5835306b6037c06e431f95b231f420f818880d30c7c034431d9c3e38a406a431b813212542cf43198e62137a18ac31d15b50c4e3f0844a83732b7409a81330371055e2ec845f08e2112a0a9c153128e055a034c5a300d107ae56f820d15d1019e56c805b00cd07a657581e903d6097a176c4d515b9075656e81d5062506d656e848f02a20bb411b805b03690c4e56e823707e5010e021804105ed091672e838504890c4611f853c85cb0b9441c430d8b361ba4473831481ab03542a642ed95ba016c24782ec84fb09f42674309813a138a183c3f7090a153a09ec1b502790c0e133810e843f026410f419b95c208043a3819a80130fb416d800880ef2b7404281fb00ee005a180c35d06be146471642e79a7a0372123c1930872091c17342fd8326) (ReplayFast.packedGroup 6 0x1cc0ba8afb152604ac4c24007806a2b9405d8535015212141db806502de001c02d802b002e2bac325864d08ee2ba40c6826c80572b840a884ff046e06b413e83990365005e575806502de2b94234800705421f8c0168036800f02a45758065017624dc3f180070a2a144c00b800715d601943f1824d126e01dc22989ed01d6192c32682851102013403d4017890a0edc570815109fe10240fd87af046e2b94234816f0a6a005c0ca812f018a077c0ee839900ba071c017802b03ca01b442080ef064600fa03dc26f077901de0038aeb15ca01943f1816f08d2114c01b802d95d624dc1138ae910da020c15383910e6200b201bc68105d62ba411f853d0c16139c35e811c800f02a4575806502de2b9423483b70fc6093449b80bb0a6a121411082a5006e029c03b800702360c44574400795ca0edc032846904420a9405d846b00f62bac0b78681000e1f8c49b80410136089c399845102622ba4541886d0abe08fc29d853d04e6045c295810b064e0db400482750211026e34082eb15d208fc29e860b09ce1af408e407795c208dc1cc807680f72bac34087e3049a1cc4309807b05d60a043a38a2b0d022bac574886d0abe00841f6811c80cb026c0328ae115b6184c39880bb090a191450481a1015a2ba457587e3049a1a04322893710da1344010807d047e14f42ed84e70a560a040998a2b1462063c57d8a9307d1026e0328ae115d62b6c398868102f609e43098a0915d202b449b886d023a03b410a86bf0d820fba032c0a9090a0edc27f81510812021405d8adb0c261cc4572853501362bac49b80a9076e12140fd87af15b61cc4032868102f61b4c36a84c115d1019605480bb15ca14d404e845500ca2baa04dc0b10d02030406183990002026c57440c3812a13fc56d86130e62047c0e98ae881630edc242808509fe0544204823715b6184c39880b109860304017802b01ca047457440c1889216f408740b1890a0edc11b807680cb2b6c39883b7090a07ec13c80c90bb2176c27f81510812021430980b10d1a29c4441817b01ee2a5c032839905be000450480c7038202b41998163026e1d42058cadb04f212141db84ff02a210240fd86130e62030450484c30732068417b80ad02f601bc0ea8163019e069c2b380b105160a6c14e80c3074603cc19940c985620e4c34680c080cb2b6c13c823709fe0544242820504120194504810f03aa068204ecadb013a2ba2060c15103da14c407340bb95d62b642ea84d115d102a657580c1015203240da80ba81832b841698ae901821342065c5db08ee055a064c0a915b6007457440bb95d602a45728ad9019205bc02084690176089c398845115d221b413182b507ad03260548adb003a2ba2060c565042d02ee56c80bb01922ba205dcaeb0baa24ec32589ef0c9a11dc17d40a995d22bac19b853d15d602a456d816f05962b641698ae1032a017406840af9d1e39c473c40a995d61272053c9e913de20e43d180ea814b2b846a982c30685019e6828199054635a46b580670a221c2c15e40a387ea21043d782ec813f12cc1978210813b1cc40eb8aeb0fbe1f942ea84ed0c8a0c5a04dc11d03521b0c1d782ea8123067418a408d866202ec19e408b861615d203fc731011a02740b640479c3e1674023407d95d61f8c2af40738e5a16c2033cd6b01be35a200ac01500260c12030c08b011a0af2029c09b013a0af2023c58705720402003c007006b2bbc346820a803f16cc0c94007806a130c0038adb0c8a011c575801e808f0a4456d86450992027c50487310c260be4056806702ce2bac1bd87d905d60f1c3ab80cf0bb20ccc0788280806f001c56d8645006a0a440238035006e2cdc56b800715b6191450487310c260be4261806715d62b6411b864500ba12740fe83a11666113c1b1815104f6075420481ce808f00d40038adb0c8a0a440038adb0c8a132404f82d900cd00de5708aeb003f001c56d81f300ce09a4574400795d62ba40038337006e0b2c0038ad7006a011c00f403795ca00dc03088790a71011e56c8237145e1f8c23a8041066e07740ef84c300ba24dc049824d10da14f407083b50916020c1bb836303ca06f41c882bf0375007e5748ae1000e0b4c5178957006a130c56b805d15d60b2c24e87e3004200dc19b8ad908ea010422f80a1128e20b4499893f00a607dc245817f019a05bc29a8451008e01cc00f80f880e70ee403940538b2e055402986c90d8a1b941154007800e2baa022cd0518d62b5c17e819906fa044c0488356800f2ba4022803515ae001c1658ae102a22b6411b8289166e130c02e8ae10fc62b6411b815110da24dc11f853d049a020c0e6826d054e01f41c880130022076c04a827f15c62b7c13984a715c60bac1aa86cf0436080a022cae503c200de57287d9140e096c04f878512360c3c4128821006e258c4b0845f018100de57287d9140e096c04f878512360e6c0574007859600d41618c6b058a31f456b831f06a6053417382e900b201fc05280a902ca091c18087e30156032c7058e1306320b3c6788d0509ba2b6420f81c909860174003813f02de387c0ca8e291a7a354c2a6833b067a35fc2888e671cfe0dac02e816f032a354c09f8e1f1a7a3a6c05280a902ca33c468284dd05863c040e4838b1d2a12bc0cf8e710582084c0a082951d1e3d5c09080a30089))) (q (q (ReplayFast.packedGroup 6 0x139424687af02e6110c121811104e601c2027cd550612382c70f832d02760534024850f09ea072402983a709de016404781611d36000c27f8151079208dc7808f29058209ac29b802d010a095c2b083c309d213941fb848d0f5e396c7098443107208c4714827301b2017403582070466013c0d2835c80eb04c41a24071913602da01ac03515ca024c57440359aa631f40048cf10276001c69e8d471aba0cb40a6800d014a001402c8ae105862ba4575886d0ad208a47808ad9083e3ca47768c6b061215841808071011600d40168e71009a12ac72d8d7f1d3609a411885031c1638540e2810100e901c663e832d001233c409d814d001a001c69e8d47014a01646a98d5d15c20b0c56c841f15d22bac63583090ac20c040c68f011e520b0470f859d1d3609a42688e0b0bb6384c2518e29059e013c035cd7f049d013e1148eed067a0d9c1b7837300e60614034829f1e4214242578e7107d500b623a818a80132ba40038aeb10da15a40028ad9126e1f8c1538009046e00b417f815109fe2b941e4804f15d600243f18ae910da19141ca8083123a02c2027c00f01060584038805d009e015413580f500d60212038c04108ea01c409e818702d6123406b82610a7d01ae12b83f70989014604281fb04d61ebc2ba803f1085002656c8aeb126e2ba443687e3054e19141ca8731000e15a40028ae10d0201440358ae508ea01f40418161123a002403c80410d021cc4574818700ce0bac08b8747065501e6038804f023a04c432d81590842049a038c47503060cd4120406b95d624dc0698ae880a304d4175400595d624dc57580050fc500f63f687eb031a0eca002cadb15d60014574886d0142097c24084bf090221b44d989b71372237425c8897019500160028aeb15d221b42b4803d099e05240d6810f126e1f8c17982a700a100f65758adb0e622b64002848f15c21a0432283a115d221b42b489370fc60e540388389070e01ac17182f305de024c03e808307522b9448e803d001200d413584f7080e04cc0a382010336043c09a831b04ce127c083846c80e3191457587e3072a24dc3988ae10d020e842478ae910da15a456c805b009601c40828099006a09ac24a88d311b21ebc41988e1080e27d4099822f141a0b6c0cd400595b619145758ae90fc600140e5815a800b31f41968cef0276053456c841f15d22bac63580490a1e13d43f1886d126e2b6c32283951c3e3ca416080071dda3c0411485691cb63a6c268809300fa020c2ed8e0b123a01640578e7101623554002808f09de08c41b2836f06e602cc1f584af0a123c8414f8125030a01a416b80a9081a129428f8d051dea2a5c54780850936094c20a8e7900f20c142ab40af95d2016457584d10bb61f8c1268e9b1cb6001c1148f0118fa0cb4677813b029a2b6420f8c6b0092143c79482c11dda2b846a980a50586128c0478231015e0d9c1b7837300e60614034829f1e4214242578e7107d502ce2c3835b015d02c65748aeb126e191439880878d0221b403382eb0e8e1b4c36a8086815f01246ae80470ac234f4184400389fe000c135808504ae0fdc3d782e480af2bbc3468056815b1f8c15340a98fc6095409c401980322b92053c32d029a0cfc2874019807a0064168409d80d2061203ace6500e901de6a98d5d15c20b0c56c841f18fa158469e831480eb01d473c836f00ee027204dc64506e2026c119402b827610ac015409d86e612bc2a0409b826a0baa048c07f0a81023e70f836105720c4a03fc46706e901ee2338f0e80ef39fc74a40759cfa0da2039cf57069501b67ab834e80d33d5c0db403b89a600ea033c68100e5019639880b480c301fc56f405380920c32026c08f04ed01260c982f0807f0ca4143403b81fa0d8c4a38118806f1a0401b4039945e12fc1248838806f00dc2cd82bc806f01840298433042a0b1c20a839e806735fc57082c31aa6140c69e8032806b123c0c8403398d60242016c3a50fa21914507820f084209640fa402b83121542010c02f006602e200fc3bf04f9005e0b782370075001e003809315d1003e57081510ac5001e00b8ae1003e1914325864d15b6001c574802115d624ec2ea800f08f500860da8ad8800f005c003801f0c8a33c4220814f029a10d456d81c90c9a2bac32584771a0a35547948e0b01ba3a6c70f89370fc609341cb831105f631ac13f8ad918fa13d472e8049083e065c6bf80791a7a0c4c0348e13008e019c118831d1cce091473f81ab0932070c1b581b100ea00840f58f011e1a0de411684a1071a39c41c1401f95d61f8c575802d18d634141628d0d003e005c570800715d6153c70580dd083e00ac0e481b5145e387c1268a2b006a17542ed8c7d00be09fc1a6828d01660c4c2778a0519e201e470982cf15d2396c43682c10abe011c1b38007002e2b840da83110c161a241608a831c1634146aa841f039201e470983471c3e3ca474d8d7f056e399473f80af1d2600e47ab8235043a1cb417580c705bd00d62688ae8805b2b6449d85d501422ba2015cae1046e00d427f81510a9e0fdc56d8731141214840d080e3075625844b181d5010a102422f8393040a082428e4017802e192c1888ae880433a6c5758f290072068c4c5401795d61f8c574800715d6153c010818d10da13442af823f145628c42ed82750a7a09fc1a08a830d02) (ReplayFast.packedGroup 6 0x11bc1ed82830aea0c0c28d400780062bac574800515c2002456d846302de018c43689370fc609a404182a715ca0584020800f1d36001c7768ae9058231f41968aeb00060014570800919e204ec0a6800d15b2107c6358049014a2b6c00584f500ee0c041348e0b1c260c6416781c900660aac06a808d06ce0dbc5728d3d1afe21b455389370f5a0a5c3f182a7145e118c0b7806305861a046a9820d1c3e0344172805d047634140228e670b0212bc03f80110716126c77a807b082201b40c28069055a3c741c782a91cb5004656c8015057a076c1d8813502a50026553886d003a00f404083db01a214f449b87ad010602ac159896d081e0a5c45288a700ca0442002cad900122b6c002801115b2000c0048adb08c605bc0318ae915d621b42b48005090a106c042841303b607ec3d7801704d608dc49b87e304d2020c056803b15ca058448e89e9145609cc04340118006005c0a88237090a2ba4575886d0ad224dc3f184d104d2020c12680ad0bb62b940b0856f0082021427f802104d50016780800704523a6c7768ae905822bac635800915b6134400582691c1631f41968cf1027605340068ad9083e0124052831315c213d403b8e1306320b3c6bf82c30392354c69e837d0a060aac06a808d06ce0dbc1b9818d0bb6128c6bf8c6b04523c0477681991cce160472d8004801f008c1324009800612145748aeb10da15a456c801d126e1f8c15384d109b2020c12685db15ca05842b78535002208dc04284ff03f610543d7800f10da1f8c04189370486226444d806503ce0b945158008801f003c00987af15ca1184322873100020a94130806f0a7a131c00d86070086278401d4013873205e407a823d02460f3400c401180062b645758ae9003a24dc003886d0ad2136402c87e3049a13442ed8e0b1d3631f4196841f18d600ac0a68e1f04523c041608eed15c2354c00684a3002607246bf833f0b1e154c682859d1c26023c02f82cf1cb6011c1b3836f06e60b0c7058ae50e6208a47808eed1a7a01841be81ff006e0042009c00315d200745758e1f126e001c436856909b2382c63587e3049a13442ed8ad9083e31f4677804909ea01dc7098e2915ca0164196802b029a0034052808f0b3a0b3c57084a31d361cc41148f0105823bb403080370a9a02341b3836f06e639c41f584af0a123c84036818500d20ab42068ef5093639e47328e5a8023140c73285110b0200161c284af0936142477a8f21081a01b4156809c80072ba41658aeb15d221b456c80030022004c002805b003e051404a8237012e02fc05e80f90aaa07440ec833915ca1fac3f6816109da060456d847500820454166826105c203d40b5814b0252089c0b8401f95d2007c05f84d0803f2ba4575801f000a000c011cad9020621b4134808315ca058423a804101b2009c07f82ef0575007e0028ae915d62b6c3988ad90006040c570868106e21914025894700b6026c04c886d15c21cc432287e3072a020c48e868110da0bac033874703d205d454988d8800b2b64001810309e2004420f8c7d15d62ba44368007126e1f8c1538c6b005600140e48e5b02b609a4041824d0bb62b940b0856f00b20104139808901b2081c0138d3d1afe029c6a38553011e08c400f823705fe08e402e805505ba03d4051800104c2054427f853d09da146c0178325051d007e6bf8d3d04d2382c3f1815b0bb6093443680831d3631ac49b8f2905823bb457083490b1e1a042518503008e384c18e83671cca0dbc2c084af003e1eb4517837f09020b9429e8285081e2294163401f9dda3c041148090800b2bac5748adb0c8a00140e584d0800b2bac56d86450fc60e543988ad915d221b449b82a70006040c002801f012a08dc0a884ff04720154004843704060d44261821b00020474303853c803f2ba45758ad900061f8c4368adb04d22b9402c8e0b02b6176c1268e9b000e15a41148f0118fa0cb420f8c6b0056053467780490a1e1cc470f84f11e520b047768ae11aa602942518d5d011e13bc69e8061006e0c242d285611c2638a42a6808d06ce0dbc1b98073030a01a414f8f210a1212bc73883ea801321b4041891d0c8a1cc449b8086800b21b404f8aee80072ba40018aeb10da04b4577897503f2117c2684003800e00145758ae90006007c00481b515b1002643680d1126e1f8c3d68a2f06fe0f6c172800909a2020c126853d0bb600e448e829302ce03a42bd81690431007e5748aeb15c21a04001800510da001c2b4801f15b221b43f1837f00122b9423a808b04d61344041853d03960acc38b826f114e06ba00fc003154e00145758ae910da24dc3f187ad06fe0f6c14b800915ca11d402083cf010614f40b082c9056500260a180228007001456c8aeb15d221b42b48035046e054427f8003091e007c0a481ad004a025c0b58028800700d427f8ae915d621b42b4800515b224dc3f182a704d2020c5728161000615d412c817d007e0c840288223044a210c246857e80072ba45758c6b18fa00246788ad9083e001c1348ae51a7a001401a89370fc621b42b482a70106013c5748161000e2bac49b886d0ad21f8c00182a709fe05441e48681009a0f440168575020a09640be82d5064201441118225023a12340ae83d300e900b63408ae902c2001c27f815107922bac436826b005a021412b83c309d2)) (q (ReplayFast.packedGroup 2 0x584157800b00062b645748aeb04d22b9429a886d0106247400284d1090224dc3f18007046e1eb451780570e620074004803107b60b9400086890c0e0d6425c81e706ba04cc27f820304e2047455080da80031344240886d01061eb456c823700ae14f40658001112e0e6410f843680172b6c0b7804100c6) (ReplayFast.packedGroup 1 0x56f8ad715ba2b8c00082cb15d1000656c8007046e0014575800315d221b449b87e30f5a28bc268826901060a9c01d848115ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800008080000000400010000000000000a0045000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800008080000000400010000000000000a0045000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800008080000000400010000000000000a0045000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 84, 86, 90, 101, 103, 156, 174, 207, 215, 235, 250] 0x4000800008080000000400010000000000000a0045000000410000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)

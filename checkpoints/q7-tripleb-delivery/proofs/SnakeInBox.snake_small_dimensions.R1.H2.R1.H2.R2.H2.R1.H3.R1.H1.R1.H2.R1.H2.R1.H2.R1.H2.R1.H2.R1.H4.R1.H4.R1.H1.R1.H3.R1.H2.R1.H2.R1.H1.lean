import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21a433849) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xf15db256)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6565234)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13a844)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfa1d439855) (leaf 0x1548f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10ae0e264)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd5da4246)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13d673282)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x79072)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xff5f725e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc6d8623e)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13365f27c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x17a2ec4e89b)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x114e22442)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xe35bf24e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x14968b288)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023fc778bf)) (.fork (leaf 0xf61ac2582b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf95eb25a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbf57723a)) (leaf 0x11518f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb215c2a853)) (.fork (leaf 0xee19c2b837) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110619268)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdc5b1360)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1438d6)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x131832)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xce595242)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x137e684ce)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a8d3)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11be3026e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe9dcc252)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x14fe9828c)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 6 1 4 (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1181f7)) (.fork (leaf 0x1d61b43584b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf55e3258)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xba56d236)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13b846)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x20230440841)) (.fork (leaf 0xf21dc33857) (leaf 0x15687c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10d613424)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd95ab248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14167b284)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12620c09803)) (.fork (leaf 0x1021c436869) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1025fd260)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xca58d240)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13f84e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5b8b3)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x117e2826c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe65c5388)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14c691520)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 44 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x4e01c)) (.fork (leaf 0x1da1b43584d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfc5f13e0)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f23c)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12f65727a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c440871)) (.fork (leaf 0xfa1ec3985b) (leaf 0x63e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13583a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xdfdb824c)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x146685286)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xf616c1d81b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1528f4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1328b4)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd1d9c336)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13ae6e280)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb255d2b8)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11fe38270)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xeddd4254)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1546a128e)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 21 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 42 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 9 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 39 5 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 0 5 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8569236)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x125643484)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xea1cc1a833)) (.fork (leaf 0xf21d42a835) (leaf 0x1558fa))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10c611266)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x124898)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13ee76282)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x640a813024043084)) (.fork (leaf 0x1de1bc3384f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1005f93f0)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xc8589310)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13466127c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac568ab)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1368bc)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x128820)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14585a)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 6 7 (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x5)) (.fork (leaf 0xe21b43584d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc157b2f4)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12d653278)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1021e434839) (leaf 0x2b9))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11161b268)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12681c)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x145683286)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e61ec39853) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x105e04406)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x122894)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1408d0)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc728e3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11de34270)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12a824)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1478de)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x10ea1b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf75e725a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbd5732e4)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xae15429813) (leaf 0x12964b276)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xee19c2b847)) (.fork (leaf 0xee1cc33837) (leaf 0x15787e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x10e615428)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xdb5af24a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14267d284)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1322240c809)) (.fork (leaf 0xf61d439863) (leaf 0x150870))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1035ff260)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x121812)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x136e664ca)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c668cb)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1378be)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe7dc838e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14d693524)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x5d03a)) (.fork (leaf 0xe21bc3382f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12f8ae)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xb215422815) (leaf 0x13165b27a)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3344e88d)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0xb613425843) (leaf 0x113e2043e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x12789e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x147e88288)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xde19c17827)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x109e0c264)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x123896)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13be70280)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb4561234)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121e3c272)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x12b826)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x156ea6290)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 39 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d21a433829) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf25dd256)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x11b806)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x124e42274)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x720dc1a833)) (.fork (leaf 0xea1cc2a835) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x133836)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd65a5348)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13de744e6)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xffdf825e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc758730c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1da394568a5)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x115623444)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xe3dc037e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x149e8c288)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 18 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12e8ac)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc05792f0)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x12c651278)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee1dc33837) (leaf 0x2b5))) (.fork (.fork (leaf 0xa212422809) (leaf 0x110e1a268)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdd5b324a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x10815d) (leaf 0x144e82286)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xde13c1780f)) (.fork (leaf 0xf61cc31833) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x105603262)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcf597242)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1386694d0)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc6b8d3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x138840)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xeadce252)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x150e9a28c)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023e47b8b9)) (.fork (leaf 0xf61bc3584b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12d82a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbc5712e0)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xae15429843) (leaf 0x128649276)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe15c27847)) (.fork (leaf 0xfe1dc39857) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10de14426)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12581a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x141e7c284)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18620c21803)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x102dfe260)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcb58f240)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13666527e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da394668c5)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x118e2a26c)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe75c738c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14ce92522)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x5702e)) (.fork (leaf 0x1da1b42682d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfcdf23e2)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13065927a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x2023f44087d)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11361f26a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xe05b9370)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x144858)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15a29416825)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x10960b264)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd2d9e33a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13b66f280)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb355f2bc)) (leaf 0x15623445883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1398c2)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xee5d53a8)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1488e0)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 21 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 9 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 39 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 0 7 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 17 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xf61b43582b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x104139) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb956b236)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xe214426811) (leaf 0x126645274)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xf61cc1d833)) (.fork (leaf 0xf21dc39867) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ce12422)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd85a9248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1428d4)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de1bc2782f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1308b0)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x120890)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x134e6227c)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec5a8b3)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11762726c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe5dc4250)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14be9051e)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7)) (.fork (leaf 0xfa1b43582d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfbdf025c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11e88c)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13d84a)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2bd))) (.fork (.fork (leaf 0xd216424809) (leaf 0x111e1c268)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdf5b724c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x145e84286)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xee15c1b817)) (.fork (leaf 0x1e61cc31833) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x106e06262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd159b244)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13a66d280)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11ee36270)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xecdd2254)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x15369f28e)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 42 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 9 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d61ec35863) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xf85e925a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11d80a)) (leaf 0x11018f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x12a64d276)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xbe16c2784b)) (.fork (leaf 0xfe1dc33857) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1348b8)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xdbdb035e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x142e7e284)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19222424809)) (.fork (leaf 0x1e61ec3a873) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x103e00260)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcd593242)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1376674cc)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c678cb)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11ae2e26e)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1298a2)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1468dc)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x6704e)) (.fork (leaf 0xde1ac3384f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xfedf625e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e8cc)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17a2d44e895)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x114621440)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xe2dbe24e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x148689510)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xda1ac1682b)) (.fork (leaf 0xf21d439855) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10a60d264)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd4da2246)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x141852)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5563234)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x122e3e272)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xf05d9256)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x157ea8290)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 28 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 14 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 4 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d21a433849) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf1ddc256)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb6d66234)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a8c4)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1622b41882d)) (.fork (leaf 0xfa1d439835) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ae0e41a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd5da4346)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13de74282)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2102202402803004)) (.fork (leaf 0xde1ac2782f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xc758723e)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba36c4e89b)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11562326a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xe3dc024e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14968b514)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 7 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 10 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d61ec3584b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12e82c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbfd782ee)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x12be50278)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee1dc33857) (leaf 0x2b3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x110619430)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdcdb2362)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10315d) (leaf 0x144681286)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e61dc39853) (leaf 0x151872))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1318b2)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xced96242)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13866927e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b8d3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11c63126e)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea5cd252)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x15069928c)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d61bc35863) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf5de4258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbbd702de)) (leaf 0x10e18d)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13b8c6)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba15426845)) (.fork (leaf 0xfe1dc39867) (leaf 0x1568fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10de14266)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd9dac248)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14167b4f4)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14620c11803)) (.fork (leaf 0x1021c436851) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1025fd3f8)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcad8e240)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13f8ce)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc5b8b3)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11862926c)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe6dc638a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14ce9228a)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5602c)) (.fork (leaf 0xfa1b42682d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfcdf225c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc357f2fc)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12fe5827a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023e440879)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1358ba)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe05b924c)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x146685508)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x7a0d416825)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x108e0a264)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd259d338)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13ae6e4da)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb2d5e2ba)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x139842)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee5d5254)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x148860)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 21 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 42 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 9 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 39 5 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf61b43584b) (leaf 0x14a864))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xf3de0258)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb8d6a236)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xc214426811) (leaf 0x125e44274)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfa1d42a835) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ce12266)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd7da8248)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13f677282)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de1bc3382f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x130830)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x120810)) (leaf 0x117197)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1346614c0)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1722dc5a8b3)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x116e2626c)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1288a0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14be9028a)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 10 1 5 (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x85)) (.fork (leaf 0xe21b43582d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12de54278)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x20238440861)) (.fork (leaf 0x1021e42c839) (leaf 0x2bb))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11161b434)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdedb624c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x145683504)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e61ec39833) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x106605262)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd0d9a244)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x139e6c280)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb0d5a2b2)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e635270)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12a8a4)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x152e9e28e)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 9 3 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x110a1f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf7de825a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbdd742e6)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x129e4c276)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xa213c2684b)) (.fork (leaf 0xee1cc2b837) (leaf 0x1578fe))) (.fork (.fork (leaf 0x107147) (leaf 0x134838)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdbdb024a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x14267d4f8)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15222414809)) (.fork (leaf 0xf61d439833) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1035ff3fc)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x121892)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13766727e)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac668cb)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a62d26e)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x129822)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14685c)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 23 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x6604c)) (.fork (leaf 0xfe1bc35867) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13e84c)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1da3345688d)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0xd613425843) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xe25bd24e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x148689288)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x620bc1682b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x109e0c416)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd45a1246)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13be704de)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb4d62234)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12263d272)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12b8a6)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1576a7290)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 39 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61bc3686b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12c828)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb7d68236)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xe214426849) (leaf 0x125643274)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ea1d439835) (leaf 0x15587a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1338b6)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x124818)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13e675282)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2402803004003004)) (.fork (leaf 0xde19c2782f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xffdf83ee)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc7d8830e)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec568ab)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13683c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xe45c124e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x10218428821) (leaf 0x149e8c516)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023fc60881)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xfadee25c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc0d7a2f2)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12ce52278)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x2b7))) (.fork (.fork (leaf 0xb212422809) (leaf 0x110e1a432)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdd5b3364)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x10c15d) (leaf 0x144e82502)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xea1541a815)) (.fork (leaf 0x1e61ec39863) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x105e04262)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x122814)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x140850)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac728e3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1388c0)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xeb5cf252)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14785e)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 24 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x12d8aa)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbcd722e2)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x128e4a276)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xde19c27847)) (.fork (leaf 0xee1cc33857) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10e615266)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12589a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12222408809)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x102dfe3fa)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x136e6627e)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c668cb)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13783e)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe7dc8250)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14d69328a)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x5b036)) (.fork (leaf 0xe21bc3582f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12f82e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x130e5a27a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x2023fc4087f)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x113e2026a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1448d8)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x7e0dc17827)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x153876))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10960b414)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x123816)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13b66f4dc)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11a804)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12163b272)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xeedd63aa)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1566a5290)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 25 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 39 6 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1101f7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb9d6c236)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x126e46274)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc1c837)) (.fork (leaf 0xf21dc39857) (leaf 0x185703604))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d613266)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd8daa248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x140e7a284)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x11620c05803)) (.fork (leaf 0x108a0f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x101dfc260)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc9d8c240)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x134e624c2)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc5a8b3)) (leaf 0x104a07)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11762744c)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe65c5250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14c69128a)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x87)) (.fork (leaf 0xda1ac2682d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfbdf03de)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc2d7e23c)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13d8ca)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf61cc35863)) (.fork (leaf 0xfa1ec3986b) (leaf 0x2bf))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x111e1c436)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xdf5b736c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x145e84506)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x152874))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x107607262)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd1d9c244)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13a66d4d8)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb1d5c2b6)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f637270)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xed5d3254)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x153ea028e)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 9 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 4 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023fc778df)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf8dea25a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11d88a)) (leaf 0x11318f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13c848)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c2884f)) (.fork (leaf 0xfe1dc33837) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10fe18268)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xdc5b124a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x142e7e4fa)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xda1341680d)) (.fork (leaf 0x1e61d439863) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x103e003fe)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcdd94242)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x137e6827e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3ac678cb)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b62f26e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe95cb252)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14f69728c)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 23 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x73066)) (.fork (leaf 0xde1ac3382f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xfedf63ea)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x132e5e27c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba3544e895)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x114e2226a)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xe2dbe37a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x148e8a288)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7e0ec1782b)) (.fork (leaf 0xf21d439835) (leaf 0x154878))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x10a60d418)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd55a3246)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1418d2)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb5d64234)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12363f272)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xf0dda256)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x149862)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 14 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4241f74e8d8ff21f8a745cdd30b0e16842c14e89831608d2743c235111a08ba742c36306be372a741c15f10693a063f388409cff1bac3728dcc9cfb15c44184e7b879239e624c846e9cef1d443a5884c9ceb0ccc19a8dc69ce715d44184e718576371a737c837093239b604281de9cd71bf43808dc89cd311bc733c331065e371a70fc6fb1c3d399637d87449cc70bc417b8dca9cc332846584e159c2a2bfa72fce1515f9397670a8afa9cb7385457c4e599c2a2bda701ce031425395e7018a109cab380c5074e539c062832728ce03141537ee6fd8a049c9f37ec5014e4d9bf62802725cdfb13fd39266fd89fc9bdb37b44f34e479bda2792722cded13c5390e6f689e09c8337b44ef4e3f9bf2264271ecdf9131d38ee6fc898c9c7337e44c54e379c0a25ba6ffcdff12bd38d66ff895c9c0338044a84df59c02253a704c9411c1237d44994e339c1224ba718c82f0a3138be41785169c5b20ac2884e2b905a0a62714c74111ba1d12713c7f90a8a17d2712c08b1c470ee40634e218e22387e3b4873e9c3b0cac6e34e1b907a10f470cc29505c5385e6e8853f0e0e14e270acaf31baa2bd2709c15b106938460638cd50199383e3c4878b1b9135ee41d82d919be0b826f8c31506be0a141ab4deb92ce01e44b44ded93b6374c4ee4dfb93f227ec6fbc835021620fa6f9c9e910ea27aa6f7ca15142e37f609e88349c07281c6ed8a089c1b156c05788389c17382c4dc89c69c17382c7068df91326381c4c28e0312ea37fc4b28dfd1bde37cc6fb8dfb1bda37ac6578cad11e937ae6f589029bdb37b44884dfb9bf6246a6fbcdf7125137ce6f989389bdf37bc4a44dfd9bfa255a706cdf91c0e38146ff8e01134a269c4ca8997132226044c1897712e2257c4a88e0d1bea37c44988933125a24846bd891e9c1b250405f893a9c1726a44db4e099c1224746e7891e9c1337c44904df9930e37644c44e079c0a380c4b94e059c0a381c6fc8df51be2250c4a2893d126224cc49689211af2247a703ce0112a538166ff89609c07380c7008dfd12a9380e6ff89629c03252c6eb894c9bff25646e8895a9bfb37bc6fc89469bdf37cc6f789369be737dc6f989269bef37ec6fb89189bf737ec6fe8cad195623ca6fecdeb120137ee6f6890e9bf337bc6fa89349bdf37cc6f789249be737dc6f989169bef37dc6fc8cab195223c26fccdeb11fd37de6f6890c9beb37bc6f889229bdf37cc6f789149be737cc6fa8ca9194e23ba6facdeb11f937ce6f6890a9be337bc4898df11be6329465188ea9be737ac47c4df19bda241a6f7cdef1be2329c65288ec9be337ac47d4def921237b641689049bd720a447b4de9801222dc0054de7801222d40054de5801222cc0054de3801222c40054de1801222ac0054ddf801222440054ddd800a21740034ddb800a216c0034dd9800a21640034dd7800a215c0034dd5800221540014dd38002214c0014dd1800221440014dcf8002213c0014dcd905e20ac4244dcb905a20a44234dc9905620bc4224dc7905220b44214dc58016209c0044dc39046002a6e0c821001536fe40f800a9b7b205c0054dbb902a002a6dcc813001536de3bc800a9b6b1ddc0054db38d0a001a6d8c683000d36be34080069b5b19940014dab8cc6000a6d4c6610015369e2ce80069b4b166c0034da38b32001a6d0c597000d367e2c080029b3b153c0034d9b8a9a001a6ccc5370005365e29a80029b2b14cc0034d938a62001a6c8c52f000d363e29680069b1b14ac0034d8b8a52001a6c4c527000d361e29280069b0b148c0034d8389f6000a6c0c4f9000535fe27b80029afb13d40014d7b89e6000a6bcc4f1000535de00384ef000935d600384ed000935ce00384eb000935c600384e9000935be00384e7000935b600184e5000135ae00184e3000135a600184e10001359e00184df0001359600184dd0001358e00184db0001358626b80089abf13540044d5d89a200226adc4ab0011356625480089aaf114c0044d5588a200226a9c3c7001135461e280089a9f0f0c0044d4d878200226a5c3bf0011352615680049a8f0aac0024d45855200126a1c2a70009350615280049a7f0a8c0024d3d8542001269dc29f000934e614e80049a6f09d40004d3584e60002699c271000134c613780009a5f09b40004d2d84d60002695c267001134a613280089a4f098c0044d2584c20022691c11f0009348608e80049a3f046c0024d1d8232001268dc1170009346608a80049a2f044c0024d1582220012689c10f0009344608680049a1f03ac0004d0d81d20002685c0e70001342607280009a0f038c0004d0581c20002681c0a10009340604f800499ff02740024cfd8136001267dc099000933e604b800499ef02540024cf581260012679c091000933c6047800499df01b40004ced80d60002675c069000133a6033800099cf01940004ce580c20012671c05f0009338602e800499bf016c0024cdd80b2001266dc0570009336602a800499af014c0024cd580a20012669c04f000933460158000999f00a40004ccd804e0002665c025000133260028023000d331e0028021000d3316002801f000d330e002801d000d3306002801b000d32fe0028019000d32f60008017000532ee0008015000532e60008013000532de0008011000532d6000800f000532ce000800d0005) (q (ReplayFast.packedGroup 6 0x40063da87b91d853ffe5b382f916d13ff66e883211f293fee54d861715393fe654d861d15393fde7e183bd01913fd63aa8f2f0e821a546e44ff38d6e143c4184ff190760b646a082da9fdf1a9c16387409fdb37746e54feb95b23f0c56b4fe995522aac54d8a9d151e223c5434fe796ce1bb45b44fe58c0e20da7f1c2dd10753f866ea83151f093f7e32086329fbb0a541fc4fdb82120fda7ecc7bd1f013f5e3b2873e9fab0c4c1ca83489fa702b426582369fa3058c41a4fcf9f8620d4223804b1c253f3608288349cf339e44204fcb906e07b40f34fc9888604a42134fc78b4216a46e44fc59032144a7e1c25d10693f060d681ab1b8d3b8677088409c1304c478b4df985d220f2703c5ab0b5a37227b4c4471ed138166e784fc9c1703dc2c988329c7b20ec34587bb0d7138fe38387031b9137b6065886b01a137ee1b0835d1095380e5b3830316d137ce3a188e10e7d3ef67de8df31c0637ec72389f71bda38fc71e8e0b1c0a381c6fc89d713b226a47048997139625a42b188309c1325bc4c18e09132a272405c89769c1326444bf898f134626cc4dc89c29c7b38f44cf89a9136138fe4d48e3f1366271470589d89be737bc5104fbd946a28cc7de8a231be628927dece4713e6393c72b8e019bde287a723ce471c0237fc4e28fbd1c7e26d2700c9d51bfe26e44e04dff9f7a26a44d84fbf9c76266a7dece3b1c7a268271dce3b1f7a3efc6ff8e011f7638227dfcdeb12d93ef67ce897c9f7724ec7a4893c9f732b946ef8ae69f6f2c7c6ee8b209f6b2cb43538b2e9f672fa41de8be69f633ec462387c918893ec641d8fb1188a1f2c6234fb19066311421a8c469f5f31c47af8c6e9c6f32446f38c929f5b32646f48c9a9c7f38f44d18e3f1f3a381c4c04e3d9c7a3eb46f58e369f5b3e744bf4def942a37bc41c85af142d3eae589883f052e2c427d4c1df106d3e9e7548dc90d321cfa7d2c835087e3e847428fa381fe05a40b14fa1906a05b401f8e829f3f21047608ea90fc13e764bb808d12f13e6e4e489cb0af615e46e64f9996c22dd45bb8b6716d22d6c44f8b509f2f20c42878829006d3e5603a806e9f270c5413e83489f2320ec34a87550a021ac27c7c83502b6344c0af4f8d8eaa3b2a7c5cdcd1bb2372a7c4c83b0eaa20ec285868f0d613e1e42087f50ba21f9a7c2c28f058a09da7c1c6150c2639fa7c0c7af11be1eaa7bfc5410be93df618786ed10753dee61483ff18553de618883091b953dde41d84351af53dc641b84a11ee23dd641b8f3f1ee7020c6e54f71906e04047a04e1d864e38727b7c1e9106d3db623a88409ed70d3c69e83549ed30a541f74f67906604c421781509ecb1dfc3c08dc89ec716ec4194f61808e0b8a6fecdfd0b4e20e27afc7f7090e21027aec18d031e371a7adc649048620ca7accd3b1b953d5e2b988309eab219c0eb4f53906604a47a8c83301ea05a40aa4f4f83de03d40ec4f4d831e01ba7a5c69b0d4237227a4c04d10693d1e1ec83d71b8d3d16215842d10953d0e37986f91b993d060f781e69e7f077c0f28d151e7b07c46e54f3b8f061ea279cc7bb0d221eaa743c83904a204947434f3787f221e41f94f358eca1db44264ecd89363b32799c71d0abe1cfa787c57d0afe2132781c5c50b92213277ac835107a3b9c2218ecf05c6056c69d8d131b953aa638e8ea8999b202441f8e93106d332e01788331062336c6658ccd106a3bd47818f0f01a220dc41c86590c8e16942ac86349e631a3c6e44f2f8e361a3c3a04f2d8aa61c743a04f19887a3c62795c6470c653ca639b87331b993c9e34887890f553c9643b81609e47188c4264f218d221ac278fc2e710793c765288a669e372a6c0fa8a9c9e330a541774ec390063b0a774c7551dd13c5e11688389e2b20d475c88791d053c4e75b86b29e2310dc4254f0f84a20342786c59f1e1716242c14f0998b2378c62d4f078b123722782cbb506ca2eda781c25501a13c0618b84729dff0c5c23a4efd9006201c75b4efb97162e7277ccbf31bc22fd2772cc7b1dc93bd641a886b19b6332c6668ef510723bde12880ca9deb00bc41a88311066191c2d28ef5106e3bdc32c82510ab218d277bcccd1996336c43580ca9deb33346658cdb10d621a40654edb9db620ea779c3c908dd3bc645184769ddf184441b4eed889e0a6a775c8390ab218da774c5590d121d0a773c83d08860b9a764cec919093b967648c829dc71a4c3584ee188f222242374edf907636c46d986ae9dbb20e411788871d613b6641986471db13b6e36686c70d653b662d28da3906616ec6d185b89daf16943d74ed5890a064423a4ed3890a11d2768c5590e893b3e41a84431d053b360c8847a9d9720ec35888d70d5d3b2663f8de519013b1e2f685eb1b913b1634987429d771c6475d4ec3900e2132760c5e90bce372275fc5530ad93af63448eaa9d771c5c6e44eb982ca20d275bc6e70dd2213275ac67d0dbd3ace41886471d313ac611588389d5f1c742f485530a713ab61fa889907ed3aae38887690e8d3aa638d8dc89d4f20f4752889705cd3a96175883c9d4737942564ea19072094411a4e9f846a20e274bc8330c8e169474b4e9d88e6210274dc6690d613a6641887550ab215b274bc8330a161f042dc4e95856e0ac46e34e93906a042421f8e129ce30b047384e919ba6176c2c385829d1f) (ReplayFast.packedGroup 6 0x2dba7d5cfb51f562d627dacfb51cb6395472c8b089f6b3ed45a14e5ba1b2396c86d8acea1b3435c86c8ab8a1af435486b8aa2a1ab434486a8a8ca1a343448698a76a1a339048688a689c8339247208a529c9339447248a3e9ca339446f78a2a9fbf04ec41c812902823f7c4194cb3996a32cc6e780471d2a00b2892c3bd0ee13e2e18886ef0de20c247c54f0d9ba61e1c2f58f0ca247197c2a551218eea148288fc7d10a3d447640d880e9f5f206c28e4e3784be02da7d8c44f00713e76267820c9c8f391c4de8f9d1f622742728ce471ca238dc4df4f099e123eba875cf0921d5439e87390eaa237309c61b5119984a30da88bcc27186944566128c34a227302460c51119812305a887cbd71be944365d98bc6a2172ec45e3510997662f12883cbb1178944165c58b9ea2072d8c5bc510196ca2de287fcb6316f543f65b28b7aa1f7390c5a64e159586385287ccac51c2943de54c8aaca1eb2a5c55650f395322aba878ca6f15013ef67de8a5e9c773ef452e4e479c8e38ec4ce4e47933226ba730cc891cc139166438e609c9f32246464e57990e3232877d0ef148d38068778a449f7b43bc7de8a489ca7394c51650efa1de380472b8e4f1c8a391c4fa50ef9ca628c2876ce53145d39866458e609d9331f47644faf98da3eba875cc6b1f5d40266349008a1d3319c8044f0998863c22873cc411e113eee61f8fba9f6730f47dd4e33987638ca6facbe51be938d65f18e349df32f8477c8fb317d93be677c8bf8a1cb2ee4871cba321c32e3c86fcb8121bb2dac7f5cb551f573ed459f4e43961e390a725cb0d1c9539365858e4c9f6f2c1c72a4fb59cb23ed47db8b051f562c527dbcfb716453ed67da8b309c2b2b5470a4e5f95a6397a72ecad11cb93ee65668e5a9cb3436c72c8fb915963fac56d4fb99f722ba286dcab521b32a7c86bca8921ab29cc869ca6521a3293c720ca3b1c9337bc5134e51939e3e726f7cfb11bde394472489ed139a39026f7cdef14313ec64dd8e37933226aa71cc92d1c713eb64958e389cc339847d68e37192d3eb67d68c9e9cc339847d88e3719293ec67d68c9c9e133c2462b8fb118993c267848c609f773eec62a8fb118953eee7848c5e9c6738cc6298fb1189138ce7848c5c9beb37d47d98bf09beb3be45fe4e359c6a3ecc5f74e359df22fea6f5cdeb1f662faa6f5cef917ed390e7218deb1f562c726f5cfb71655390e7da8b389c97392c7218fab1635390e7db8b289c973ed459b4e4d9c9a392c7d58b189c973edc5934e4d9f6a2cd272ace551c9a3eac58b4e4d9f6e2c9272acfb51665385670a8e551fd62b8a72acfb915e1397e72f8e551fd62b8272acfb915dd397672e8e551fd62b7a72acfb915d9396e72d8e551fd62b7272acfb915d5394e7298e551c8a27c47264e539bde28727cecf9d1ca6392c72189ee9f3b37bc50d4e399c723e746f58e351bea38cc7dd50cf8a1a20c2866c3cf107d432e3c3858b0bb6417a7accdd510760b846bd8f5904ed3cfe79f88369cd3210424b8e689e9b37440428f4ca193374c09b810301d9379e6f3881c9fbb20fc24b8fdca18f3e043d7844910793e166ea8f849e9f20cc3de85930b793d560f780f51eaa3d3a785cdd31e153d0641b80fd1e8143166e98135020a03b26f4cde910493abe6e88eaea1873f0c32d4edf90821fd43c287e29cf739ec4204dff9b6220ec6d98dff1dbd43061aa889906ad3e560528dd1010e0c640cb8f94a17f0d6443583529f2f3e5c41d50bd906215bc45f8e72a17720e478b887f046142e6419815110e6054a85bc84108ee22a423950b5908211e44468472a167376405150b188ee2102857c46f108142b623c8840a1570fbc41f50a98c1e20da853c60b106d42963068836a147182441b50a18b7e20ca84fcdd50ccd427636f883ca137379c26950998ada20c284bc56f1061425631b8838a12718cc41c50919baa09da847c08d105e15226f0cde10ef5423635c883aa1171adc41d50898dc620f2843c6e1107942166e980eca1073744037508185b220ea83fcdcf005941f60b08834a0f70b5c41d50799bba0aba83bc3f1107d41d61fc883ea0e70fdc41f50719bb60482837cde308a941b60ae8834a0d7055c419506982a220ca833cdd700c541960a68832a0c7054c419506182aa20ca82fcdd30b0541760f18836a0b7079441b505983c220da82bcddf04d141560f38836a0a70b9441e505185c220ea827c2df1075413616d883aa09716dc41950498b7a20ca823c5b910654116358883aa087379c40e50418d6a20ea81fc2ed107940f6171883ca0771f9c42050399bd2209281bc7e1108140d631c8838a0671fa442050318fca2102817c7e3108140b62388840a05708c441c5029846620e2813cdd10a71409631a8838a04718c441c50219bd213627dfc3fb0802212a6ffc8d90d69391672288311bfe26a44e989b9137a26b47df89951c1a265a6ffc9b91bfd3ca65da8f29176d407e0a78832a03b1d4c2ac8e28a0370b141658dc6a03320fc250883f02123da280bc0ab014e371a80ac835026e040c70950138e7e23643a2501184aa0114063500f9bd2130c26c500d99c6372a805c7af11b61ea27ddcfbb127d37fe6ff89c09f5f3ebc63a50099f5e31ca6f5cdeb12d53e767ce897aa00f20ec0198ce505b5401641b808b04aa3ea2801c6b31075))) (q (q (ReplayFast.packedGroup 6 0x43ba7d5ce39238a47647d54fb5a3b238e48e28fb49cb738e48ec8e5aa1ab38e48ec90d49fd7476471c91c51fd62e0a728d1d91c72394286cce3923b2436294ed1d91c72435c55b4e419c7247647204e499c7247647244e479c72476472350d19c7247648688a90a1e338ec87850e7a372439a784d1b91e1143ae8dc90ea9f7746e47dd4fb3a3723eca889cfad222544467d691109c6b48fc71a4df5a47e2f646fa529b9f5a301294ccfad180d4a5e2a885551b914a563b09042a527127c21d83b504b2130481052918aa21554707528f820e4212946cdc71c3a4a2e149834ea513407c66e9060a50f04d409c8dc6a50b20fc941c10920a94a0641c902910e23a7a93fcf1b155149f63da87b9109949ee14b883ea4f31c2c3868dc89ec710fc0828e12a14320cc85088c51ec53e2e5b38f8b16d149de3d29092a4eb2a6c1048a9ca4e70ae415f8dc6a4e321042f18809206d49be8ca84a124db178c41b5205971a3c14902526b906e12840849058a4d3382c2c881d8a4cf30cc60d8c1ea4cb193c8235263985248d46155261a3b238e451c8e40a4bf1d4c2ab8740a4bb0bcc17a884aa4b71da43a452599cc60a2c81f52578e9e1d0292ac835049a494e0848fd0a4a32d4c41e8b7516ee493e7ff8b5b16762d12926cec921d23b9491e524ba146232c7f252498d0e1a346e452478f8246fa922c405107d3ef6221844d0d2648ee3dd87b0a487191c4184e3b9c7238ec9218a37248248ec7de52439c023ef2920d1f914453eb65ff917b180138e64f48e0b13d546e641f91b9106947668ec8e39219e3eb28ecc83323b238e4418850f1f59476641d8fad006a38e28e2d1c523b220ea91fcbdd17b64854418523d991e398291dce5321dd48e621e8426a46f20fc14a843d21553da67b4883ea46b1e843cf8dcca467112c21f87aca46304ec09e87aaa45f112c21f87b0a45b0a341af90bea4571df43f552299082202481852279012128c1ac5225999600f483f5223887e109a910c83b2116423428787c9203d487e41c813b243b094476e4de78f7e379a6d7d0031b5e411290dc50f0a1641fc0978832a43320d40248835088e042409c8e12a42f0a4484852158ec60e7c41d5213806241fa908d0ab20e60a346908dcaa41f20ec73f8dcd0cde42328e9d1d32119483617e8dcaa38320e412691c09bd320146f4520b949605fc52652099536188454e520794724392745ce8b1b9148165ca920397522efa723c9a91c8d48065b891ff968a2d6a8feca4b0b8629328fdcc290f4230aa8fcca4b02e229328fbcbb506de2eda8facc0f183d47ce04580c6a3e318946e651ef8fa61eaa8f6c4a3092e40c28f5ca7114f147567e391d4a3d32a6c3128a9c9bd31f3c6f451e78f821eaa8f2c669213d478e2258834a3c30b241618dc6a3bf06840d18dc6a3bb06540cb8dc6a3b700fc83651d9960219d458151d7894a20fa8eac58520bd47368e6883ea3a722ec84551d1907619cc71e51cfa0be37228e6c2931e6d472e21c884aa393094406351c7975a2f028e2cb0105062c0a8e1c83904a2470609d8eb09b1b411c6c69048a37f3f1c3d551bd984230c28ddc3771b9546e6627844b18a146de8738fb31d9243a472b8ee51c8946d630a8dcca3670b241618fc09eaf171c8254d93907639fc6e6866f1c79467e418883b0a0e400c8cf8d93117a3d5a8d8c53b204d46be28490031b2a3d8a6d3cda71b4242a28d6c673235741146c7908ca35321040cc91a7890a40b28d2c83b0a161f1c82251a3907e468641b84a1021240128cfcd931b1e425a8cec6412337460431d51998f9a1ed43d85197a0ba21dc82d5195892e128c81b50398f9e40e28c9c7cd0f6e1ec28c8c84109363b8289bce7f0c3e44da8c7c84109363b528c6d023118e42528c5c19f033a44ea8c4c5011c09461e7ad8239212946160968dc6a307093411b51818b46167c6e4517f8a0638128becdc71eba45c28bdc78d108245e61ea883ea2ef1df47708497107d45d60799173820a42128b8c0f3024642127bbcd7b1eee1f2c419516f8f321e5c337858f1b9936c63cb8db10f2145b6335909ea2d719042d2863aa2d3126c2539036a2cf05cc0bc8e84a2cb04ec09488331bfa3caa866d0cd0792458e3fa902ea2b3117c8ac51619f86093484a515f906605b401990b8a2bb219c1a3515b906e41544368f6e9e4b20d47928e82a2b33d7c81751578b4a1ef43d95155848e095c425515384fa42428a8c2932121453e42084851daa3db42f28836a29b0f7c83e514b890a01d41a04ed59daa21028a4c1a9034e371a8a3c16902da3a128a2c3d307a2371a832d06510f6407a8a1c16902da372a8a0c0ad07620e4279bcf37107d44fe2d28fd8a27b21043f9877d205d44b633f883f087e0f34896513b859a0b3c6e351398f0a1e1c6e451379d6e186473f51358f0a44ce33e909ea2630e7c3ab883aa25f3c145e0512d907e128408390aaa257303460e4deb98062f7c6f5512997762f2a893cb91175537be5c88ba4a1a72db45c14fb59f6a2d5a86dcb4116ad3ede5a08b5c9f733ee47db4e5995422ada72acaa11579396e8688a8aa1bf29d454550e194ea2a42720ce4114cd438e5148a429ca3394451e50e5945228f286ed0dd21ca2f3286ed0dd21c62ef286ed0dd21c22e9a86ed0dd21be2e4a86ecfeb21ba2e127f5cfab1fd6) (ReplayFast.packedGroup 6 0x20d2682c5a309fe411a977c893068939ce7d08dcaa5c74b8c73990851f9a20fa739ce7325de20e4418855925be42547e18d0525c64b1441f52ef81e2372a962c835087e4b147b152f1907e10fc8554e73906a341468e92e9907e10fc8394d1d880620fa96bc839106215643ee92d725c6341496f9095106a3f0c41f843f1ec641cc7e884031a3a335c6e552d7a5c64b5c41f518d8ac2157c6e452d79f9a42128b9c13722e54b26898874f06894b6641c856125b14b4e3be84c910724b4c9644dab8bc6364640487eaa17b49ec85f52d38ab220c2964d2bf098e132422e846708d611a496492d3217a4bac6c852d3a57e132422e846708c211ac23492d31b5620e441892df1a0a4b5c3eb918d21263f0c3f987ef0fda382c3ca87c70f8616c441d92e9068a01e40e090991ce641543a68da90cae21326d5c0f310654b4e969813710694b4e969883ea5d720e441892df1ba63aa497392eb107a03cc4198dab25ce01e497883429b573acc41d82b51b5620c441c87530cda4bbc3a24dab869244c43a087451b564bbe76392eea5e314f43368dc8a5df0ef441e8eeb1f86342a975ce29203a44c41a44d91a10a3f3441f50bd826e20d2976c355112a0d4a973c2830cea20ea964c4c908ce11ac96487d71062359c6b188391c0e3cac41980f3025a421441a8105107d3e9e41c91811e554b266b38d63099220e423584672592358c95f8dd3098e132441c845d08ce118423584690bc61f7c41b8fa710623fd441d92e71062359c6b188392302191c27f92ed0ea642f43a290991b3a364407992ea9b230ef441888390c8e20f415a92d7214219c46c88dcd1bb6398c7738834a5db4ba41a4828325ad4b9e41980f325cd4b26964883323024bb484952d99ace358c96c8838a5db191c41852c9825a03cc84292c910694bae86488349dcf012c77352e9873e224c84c807906854b9e2f18837219220d27d3cd631f4e1a7c39f83bd25cb022c1aa52e3826e20d2685c8351a164b8641e88350086110c78f8ce51d9d4b7e32380f310654b76321854521314b6e91a8dd71b954b66320918121254b5e3c988c50f314b4e7e69084a597041485552bfa57e4b2a6aac4371bf54b5641a803f04963ae2968c7f50fd54afe41a843f107d3e9e71087690d3e3e9a965d2cb257e131c26484af09761174233846108d64b42966c78522d9417641b905510d24172694c83520fa21847e84d259f863e827e5c5591a271d543a04d0b80963bd28b6c68f22d94b46968813710694b469688d0b210a344c84288391f96191c4184fcb907216941af9093204a178c7e58fc31a4a37ec68c81471eea06247a74d1381e620ca944c185030e37ea685c8391a164a243208d129a17342c682883903a6074468a8d291eb63a146fd8d131066061c41890630066334c41d92c10d261d5496652899072175c6858d0506be20cc9448645212a3f0c41a914301f2418c96a8e829a27341441c85a52126178c41b90c910694b469688838a513342c682928920c2344c74252d18ab220c2965d2bf098e132441c84af09761174233846108d610342058407259620cc9688d551f964b4c8c68559106135566fd8d5520e54b566698e84a5a734948b38834a59b1f7c3a04d259f863f427e5c5d70bc620dc7e581ed1a4a07526abcd4f1aae212a961c8391f860954936918ca5a34b2c4198dd31072341496892cb106620e496192cca5a3074c0e88d151eb634a4968855910614b4696892d31bf6355c80983bd1d0a4b5401f8834a5ab3c7c714875510614b4e41d84291bf54b4641c87df1d52168c84952c38ab220c2966c8390bae4b34961918ca59f1a3c84f52cd81f220d2965d2cb085603cc6fd823f03b6349c7d052cba596421474280f910694b26082883ea0f73f0c85452bf881e4afa961c8351f8620fc7e68f631fa242ac66b8d3d1b9535ee12a8e12a57f1324233846b257e131c26488391af64b0c9218833025a41ea961c8391ba64b0c03c88311d321564285850f212620d4419812b25914afe41892bf1d093ace418850b1d654b2e0778e84a0f720cc7ad907aa59305b485c52c7a12a3f0c75c52c599ae3f4283dc0f325114b0e2f687df106215647fa4d7b8992119c2358d7b1062108420a833706721324233846b258620ec264883920f600cc66e8cd31066191c96085e31e4a20da83dc4c9107241ec6728cd9258a19349219068a58b4b042f18f25106d4b0e95f8e84a5833bac7e18e829af70cdc19c90511af6351c6e58831257f20e42ac92bf0bc620dc07890c910694afe41c92bf1066191c8498dfd106a03c407c9084a57f04b4077908501f220d295ec07706894aee0658cf3018d4ae65a8883d16e22dcc7f38b3d21b54ade1dc8f9381160d3a8aec31504fa45747c952b58d124ace3aa8742a563074468d81d4a55f20ec1409050a55b03c407d9084a5570c541499152a55335246e552a7906616443de9046a54b0cfc4508340a5470c5c2428340a54320d407f816920f937ae6ed8dcca21f1d743b0884ca36f0a0c41d52498cea492484f4e539c7228e441a8833144a47e47298a4114a946e68dc91b6a47f48fc8874fad9f5a48fc6f54e33a37238ca77cd23f1df143b671c90ec9f7347147dc4e4da38a393286bce3923b2435c55e4e4ba38a392a87dd1c521f5380671c8e00a53f38e472950ef9c72)) (q (ReplayFast.packedGroup 6 0x4fd61ac8cf7069d4fce24b84a320754fc6024921aa30708e48c14f9996c23e629f7c313063638a2746c8410e0a3a329f6c04b23914fae4208711206d4d6e3c0935aa3d72aa47f48ffb23d54fa63c0913ea7cf012c6f653e59082178c4039030a7c73d7c3fa81d0a48b34749228dcaa7c3292c2e38a4ca0932d9c3788b689b4b3c6c55252dba48a4b6a6c6cd8d1b4a41229efc48321354f7621887c910754f6e3a786890e8d4f665b38b691c06483296bd2d70bd646329ebcef521314f566ee8dcca5b7347496d53d39a2e41d29e8c7871e154f3e41f810925e14f360f981ed10954f2e41b81ef020241729e4c83d207e218c6fc53c78bb617746e44f4396ce3d0c5b453c5907a111c9e1c04b20794f062ab8e0ea77f4efc82f52578d26495a85dcfc71c0e20cc41c8835047242ea9dfcdf7106a20fc22390aa9c3f1a7470f53bd888e20f29ddc31b206d4ee621a87bd10654ede41a824d02763a4a9dac08b07620d3a9d9c8410efa4e2a9d8cac91dea2b1a877d0ef147229029d7cb7f06362df29d6d1e3107d367e2aa9188a39f44e48e74e178aa6385a6cccd991b3e37229d5cf5f08ae40ea9d4ce8506ad4e9e0c683cd251d4e961439090a747172c2eb85d9106e210424c831f098e3bca9d0c79311aa1e5a9cfc83d00960ecc81e539d82de05ac425539b8a7a409a9cccdcb1e7a01dc99d933d269642ca9cbc7b111921ea29cac4cd027608da708c3b11c214e4e51290e31066295452b91f9146e4392975ce3f25d54e467068ea90e7d460e0c591829b1320cc2828d88a1430c6c1de88a5261136266c490a0a71f143c822538d907619ac8d2535f9b3a4d7a9b0c3cb079a4d829c5c7051ed14e2641c80ad243d390e0ba817d1d09437654d8205153943ce1a3886706913c5e41c8f1710de40a27b4c7f31c9945e641f849722f23da28dfc7bd237d43de87b90f315362a745498a87111e2a1298bd3171d6138e63fa8790a0270c6c1899012a3b31d3c3828748a2271a943d54d9da12e367484c4e4d908240bc46990329aab11046aa52999bf6212c24483429beb37d494c51119bea444272ece5d1c9938067008a58a1df43bc52d5299a532444a8e2d29918293be677c8bbb17a13eb67d691c523b238e486e4e4b9c9647147218b4ea36f392c5a5529b9c962d2277ccef9253538d65ea8e34a6c302c49b04ef5848620cc3298830a423484441f52e1a5c23bd29b2ccbb26c94cc66b59330a49335b43c48f4b249246dc84f5177a2f645da961c25125854a1642085d71dbd475e404883723ae4a127b1c1371ec54e1e13e883b04fe1eec84651358e2e44d28bac12322e93f6e41f84991fb53fce7f9883aa42f0b1490b52ff87a24bfa9c2c2bb07964aaa6f5c6ef1ef21bc46f552cd8e364b328b9c3cd22e537a63b78de8a707174c2c3859f20bd4e06973882b0ced438e87690e2a497492c41b537f8d4a1a8c6e4532784a24c9a9bec7c11b5d4dee33987bb20894de63fc9030a6ef2024818537587960f346e353738bae40ba9b8c50721154dbe33987ff0e414db61e4883ea6d739c484852178796485a9b4cbd31c694d9e024907ea6cb451490b53638efa1fcc8194d918dfe36429b0c0b31b8d4d7e6d78dcca6bb20cc27f92a6a6b7162c82f4d919c1e1fe42e88d90a6b3132c984535787660e42732c7531cc94d5605280a91b8d38367068830a6a7033443080cea47f48fc8885351967a2d129a7c69310754d36066886301a14d2e6788cf503a94d265df9347a5362f3c77c53458c8e4cda8cbccc7197e20dc79e807f232d4d0e3cd8c2a9e07292c7818a4ca683292c0c08a4c9def012c77b533fa32e20da99eccfd1a06075299dccf919fe0752992d3251fed4ce62f085df1b9136966d28dcca4cf272c06b89c8a47b302c6078c232236439c764923d1dca43a49338fb29eb720e47ad9337a04a234484953358d3a4c22999cb530db62d42998cf650cda427a997c83d1fce20ea996cb67113e2da2995c2ff0602212a7becf7d060220f2894d1291f594ca641c86a30d4a4ca46e485df21254ca63518e069e631a54798532780960322992c04b106942c6420902d114e42c2991c83502764b8a990c8390caa18fc84a531f906641ac42f9060a63b20e494380af24394c6e41c9023118240d298cc57910614c5e6898830a62b173c2a391b0a627154c29d85cf26054c462c887bd0f214c3e6a38dcaa61b074467d81d6a61720dc5428ffb151e2a92932c8330a164992928cf350e853e667cc92509f473e8c41a4d138aba344a984c74711861cfa79ec1ef1e7941ce242847a9a7f42ac69f9072a60f210424c8191216d4c1638787131b914c0e3898547204d3f3e7e68fcea6032a6c54e8ff90c4e213297fc32325fb09f415892169fd32aac7f48a85151d4bee41e8df9112a3c7a97cc0a920fd495e3829256a5ef0f2c8a852f589fe3812979d20923d23732962c70525d71d4c3a0504d814a401a7f1c83b1fc6224c8264d05881a101c7415007810e420a7f8cff1200e372a683d29918254b7e14a90bea1930a241ac52e38886384a692cfe51a4a372a96bcf2f0e821a5476352bf8502372a969d2d3257e131c264845d08ce1184235846925ae4b8c3eb90c91c1603cc41987bd01e620cc41c883125be341c2ac87911a0a4baa864c46725a611ac23084c925c620e42f188372192) (ReplayFast.packedGroup 6 0x1214780551b810607aaa8cce6726ca371aa8bcb712925545612a8e24aa27383492b5511860a4f32a87d0e51e3954360ce819f1b8d542e67a8d0325d954262a992eaaa0f0bc483c5505810e0d3aa81c5e32635401e80b9006aa03074c43981d4a9ff3c7453d54fda28642e2715d27b1c5553ee7b58f3ca9f33c7486f4f7386263a147b9506985aa0b4c83454f7a0123b92a7acb6705fa2da2a79c673286153c64198239024a4c7a752c83d05120bc475254efa8b2377497954ed8ea638a47068e86a8f729eca3d54eb9bba3e6aa71cd0718ca538aa74d3b114f62aeca3dca8526162a3ca3d4f7386b20d541448f72a9cf2aec9d8508380e2420a954c35927ea4aa2a72d369222a341ca71cc2118623ecc92654e181be212aa6fc08b2021537603e9082a0a3414441d54db906605b466f90b8a9b30a3c84854d79f86461aa6ad3f51cc54f7e12093dea4034804a495051a0a2217c82750d9a1b23ee2a69c0a7010e031a8dcd1151a0e46f68de91b89fa708e40cc8fd2a43b20e4056921ca9a3141c8015419907208e4a0c54cf907e10fc41a5235985248d461554cd8efa455aa65c32f25ed53265cb8ba91e0a2efa8b8c19d22e1531e7d78514a8a7514c6e354c5810e371aa61c74f0d261d22869c6730f761ffc3c84fb59f6a3eac8698fff1675530686d90d2a6e721043fc9372a97f1a4c3d94e779cee5272a5ec08101aa0da485954bb8332424a6d1c8330a161f046d154b9907202b48e154af8bc252baa5bc8390b4a424aa5ad451034a424a7adc2391eb552ce7b58f3ea4032d4c41e883b167a3ffc90054a7a90a011441d87bb0d16529aa58c753213152be2a3939aa95b381ca5054ab882e104c2048419083620d4911883e9fa709447e951338cda44caa54cfbb2499529e909907f10765296287875f0ce64112a51d1f71b962ed41b68bb6a9431eec34587b2a93f067484254838df6520aa4ecf350e914e9e07993a6a067129c24c9032a9373bd4323947ea8b32a6ca2c8a9ca10b03cc842549986523b828d3c841063e469aa4bcdd91b99522e665948aa92b3ed4869523d8aae140484c52f9808e4be27d6c6ef1b99514e7338f84a1d343a477254379dea08e484953afa75e50dca298fac9c87390c91e5261a8a650dc93051b99c8646e2869d3af21a5435ea1b945321ad44169d791049df74ebc77d4fb5a86e514c7da4e5ba86e514c72d50d5a86e514c86a4e51a86e394286cd43728a6436294ed43728a64a72720d43728a63902724d4371c91391ea1b8e469e3b514c78e50d1a8a650dc86850f1a8a643c271dd4531c7629bc5414ec99c863b22772ce431dc9524e9d78b86a923514c536548fa8a629aaa46d3af1711520e34e9482a91700ec83f51b58c2646d2a44c7530ab21d02659c0311965521e70680ad2129521601893fea9071d4c2ac925a9fd7156431d4faba8a64ebca1b8fab21a6516c7f5524d9c8643ac92654819e362a12a3fc83301ea4c7c68f81d6a46b49146ec9234a8fb2104770819d1ccd51ee5538a7121bd51e666982eea8ef1ef42d287aaa8eb4ee4834547390821c1489e547189424f3a8f1d1e3087e1ea2a37c69d0e8551b6248849d2739395672a93b0a8d721043fa9372a8d33d2470954678f761df43d55465a06223a49dd546385260d4a6a4cd4928c3348c6e54ce18b9645aa66accd519c23c52671cd0119c64c3aa2fc77d24754de6420870526f1517624b84a124da2102a2dcb51265a2d4a721c83f18ee128c63c4fe9952a3fa2773cee71079459e8b38e431bf5516610482051b95515e2659092a8ab04ac41a545394c25144531527f906e2a1c549927ea8a3066c41c85e5032620daa27c0db019151361478dc6a89700cc17b8fe2a893341c61054478d321a7c6e451858266461272cce591f71433e8678035106551162ab87550d2a1d0aa21cdef225151061ab886d06b14136039904ca87f093441c5439907a0ee40259438a2471564891543d9b924c1484f543b89364012a1cc83d08860ad481e4f6f9e7a3dbaa15d42b286f265470689969b4b29ec5478da49dff126c77f5435a5362d7a967c70f259d50ce34886971b913b5624d8317090a3a744578ed4a8631eec3cc542f8ba617546e4542d9cc607fc92e542b9372391a845c83b0a021a543aa908aa247191c81252cb907e451414a92caa11f16ac82f4dbb9c161e42704c839047220e40cc8e089b37366c2fe8dbb211e203489188109d5f02340458eaf106d3e4e2508f92a853155c8c452b7852a128495b542786c602048604f7996ce3de45b4542581165052a11c0ad1a2550869d88aa5157537ae5b38deb16d1507e18a8dc6a83b347c6e5541b862e503aa0cc8390332132c78b5417a68e303aa0ac34f11420d42744c83904723a22a03d407206d504e0199289217150469029346a81f3a1491683550102372a72ec7531cb9503641c824f2817062c9405409868233f41a44e5d8a8a1c829d8d3b11cb93eb69d88fac9f734ec47dc4e5fa762397a87cd3b121f138569d88e149f574ec47d54fb5a7623ed27f5d3b11fd5501e4679032a80b12840418352a7731f249dc883aa8070c541429090a80320e41268eb0a7ff02ac022907ea7fb11f4240939ca7f720fc14a8fdd1a2e42aa9e0c7551e5a4f043a04cef8902426a674cce919de0d3a9fccd151b954fde6fb92f11069)))) (q (q (q (ReplayFast.packedGroup 6 0x565e5df8e34ab2b0c5c8d4540b90720934a055593a99238d2ac8d2091f35563e8db8b5eab1b04b4842558b8abe3d92ac4d01726ad3c3e4e58f0f1391561e2a1872f0e414e9e09693a69d9b121418b8eccab0b2d4c41e8b472ade2d6c59d8fff2a2d560e24d92e4ab03162c3c84e09907204c4704886f2aa953de0cc8ed2a99f533ca7b4e458b9646d42fa4e579cae3912a59c25501160ec4a59553d833208e49aa953c9da70c5c769547d892e51f4734557fa616539aa94c8310ebe140496e51a7a34e22b4a94502d915a40b2899c77f226555f672390e49c672d7ca0ccb75292155a61949568a59739d473c5529863e3b4aab4c497215d53de41f94f7106255a4a944fd3824a3f4aa7bd4f7259620f441993ad2832515434e940ca9ef20c4a94883f266a20f422388349e13304460f8c331f663c247648e6129ee38cc617912b981644aaabdcb3b2add55e618b8dfb06a955dea458dc6aa8b551485f53db8ed24f6aa9aca7114f24384a9a55758ff61ff479a5573975e2f02ab8c08b26a555be7db951729263f9c5a990daa01330b4804556d94e2435472c94812539544641b94851b8e39be0d48e6ea073202c81c5307890a4c1a9e6d3cd06165442a16d42d03fa497279fccc700fe3cfa737c83704aa39baab5c5f90be952be2a894aeaad3520c41e844710694b6e61492db18554416404922a9c97471472152cb907e111c41a4cb5997232d496555099ac6542287cd0f91c95385670a8e4aa1f743e487d4e4f9c2a43ea764cec91c9d395e7648e56a91b52348825567a91a2e6aa48d48d173138067009490a1df43bca484e5f9582397aa47ca57291d5596251883ea76b4ed441b54238d12508aa97d52f10713c067808840aac754bc41c51338dfa44ca91ed23d1061512ea25883aa8e351c441f5465a8ca210276aced510813bfe77f88409b331da441e83bd00963c7a998cd6726614d9665b9364a7174e2c42052499ad649228acd17b22b14f7e21993dea8531a54a14540384f6500a756cead107d3d8e7b188349c5f3d247175539aa7251ea6a4cd031a9136966d2947a9b07360c6cc4cb3825e32caab0c58b2ab1521615f94849e9b01d47a6555f834e06a4939555d814e420e03d9082a30704948c14fb9824e048c6e3529da53a3ee2a42c1272909539691f8bc129c9556e55894e6a0ab3ea467a9054a7632a9472a5539aa723692a88d5111e79435e86b93b0a5bb4b7441855598f7619cc3c8540b907208e4a0553999eaa12149cc55578aa6155c6e453358ed24cd2aaac8390472066481451bda22a46f2aa9cf1d21c139763ff8e5caaa3341c6078c21183e30c46168fb32011480e9018e34aa9f54cca064e539ca6523a9c9d393291d40467db9516a9272dcca4955338f7616ac2d694332a6550ee7e19034a76b125c19493b505260ec4045943b034e06a480b9011251955368a18f14aa7354e4552554b906a28e48fc8faa9d133a241ac55498f7e194494a5547851a42faaa2c28d1b95535614a94d4aa87272c06d89c8aa831a4c772c77d247540267848e331d9240247278ee51cc154fe1dc951caa1335a4a844cb3815232caa9ec251046d54ee321929728ad538606e94e0a3cb16ac703943323c954e67fd8a86aa6f41ac70587909f6b3e6c7da54a787624b92a4fcb5116b54a2e34e940ca57347146104e319e9238c27d6cb6716d241247d6550f944a20cc41a8a3923f2543a996d493265a4ae2a94c83f2a5220dc41a928b110a022ca4f528b907e20d4a9491a0a93f0954935552d96b6545aa95d17b247554a6a94883f277a54aaa98d1dd046d54d6a3d8f1b154945c6235845d03a14ef69d6877d24761a2c9de552baa5654a441f93ad22e254d4a948833275a54c4a2a952caa6b5264a9a5531908220fca94952b22e220cc9d687bb2a6254d41948835088e21e441e949f0d161ec4a06877f0b5a4a2c6e8838b22a2371ca538830aa6b1eeca9186930abe1584a99cf650f6154c6706952306520e248a8883510f2527c80b55238e9e1a4c3a05171a75a45ec3dd86930f6154ae41c952b1066049441a550587625412a95d52b22e152664208497293145c6419883904724ecc0cc8f16aa574ecc41995290d261d3c41c823909961d047068e87106954b6349940caa4b0ec4a925527957e397aa8fcc29248a30aaa94d529107e44f47b49451234220d2a94c8312a520ec4a94951f275a20cc41f9527281a16b4a2a883510f2125c41d952d1baa4cc493d951d2a565214a9291711b8d54b6a9685ab28aa21e470392971ba254aca91552f8b96190c84a552d906e06448d0552b90f20afc939952522e154a6a8f9527291220c2a93c83f106a111c34e883ca7bf12c41cc93deaa4b125c1f4951d2289548e6e884970bc24e6ca42808d228a45c494653bda77a20d2945ce071eca1eba733c4971b8e399c9454e89a7ea4c3e672930ea4bf2954a47540d8f5a239c3d4551f9066547c41c8125106953b69dc877d0f5d547e418951f106620e411c94ed275a503441c869d0ea6497c3a08e0d0aa6093c74494551eca1ea2a76d51f106e53b47b4883910664eb419484cb22ee548ca2a869d0f5153b641b8f691062547c4198839047253b441a55239072132c0cc883304723c5aa90d27322a1547e41e883f088e20d2957c2f1255d3da6420877d1ed1547619895049e03) (ReplayFast.packedGroup 6 0x590c706934d27ee41eab21c6930e8141be6819299a17e4b2475e51518eaa20c2692c1291a4a355410092d51bee429ab1cd50110724ac40f78d151a3e07f4a7e88371062178c3aa9187106a3f0c0948eb91fa2012c6aa883d1d7a42fa6a4c8af098e132422e84692c8232f465b8cbb10720d046a484c72c8211a422e834308d65404b1788af099212ec257846127b620ec41c87110fb21f7cb1c835f107a45446988e36a2a3454441f4d499f2e514c41e54fd8ab220c27cbd1311c5215644184e37882a108471b8d25906a450c1de834f011a022c6948df71a2a349271bcee910613ec66ea88390ab23e9c0949131196e32ec1d083a5074e3ec471b80b526a634ac7a290b919b63e5a9edccbd1baa32ec41c842f1ce209f497791eb21220d0469e8d4b226220c42ac93db2bbe0b4441e8e291b2e1f7c7d38835025253f29edc8390ab209f465e8cbb1ce2424469e842f1baa4f6c6cb87df1f4e20d4094915f2286372c6a481fd253210dc83753db9072156465e8cb7197638a4a29883cac83590413e96411a5a11a423093db067642fa9edc4c7107659046978d2d27b620f441f83b9278a20d2b20c4c70e0a11a426488392c7220f480e8830abfb57f44205015906a110c0259014a64b4c9484a563f9136414ab1ec83b0ce63b8e41d87bb1dc558ee4208497228a42d2a6cc27d1d2a5362b1cc3d71f0958de092883499fb33f467883549a0334046798354ac6b371c74a928726cd50b641a812528594bbe9778342a3d7340c977962ea40f43b441a8a391482481a93fca7924fe2a548f552b38d264acab19ccc5197e02047428354ac6320c42a287531cf958be6818cfb06853b2e41d92e70f763b2ab16c315052642fab15c4c9206158a6250835aac4f371c80b80472575589641e8295075e4f1404391e0ac470ebcb10c29527e9587e04090c11a020322b0ed2a91e6d54e693395431b954346a1590ed1482497c53d90d12a723c72b0dc83f05260f2ca384f9385263e4ab0ccc31249b3ecc92656179c0e4cdab0ac8410e0a40bab09c50b0f8e1702b08d3351061583e41a8fd11a7e450ab06c7bd0f55561e3af9586ac171bac9b84da59b4a397a94eca87253958266e3913b27fd581e30d9136ab5b2cecad6552b879254aaaf5c8411d5240ba905ca4b149a20d490595ea9a3302340635005906e03f48024d119a22346469456058bc640da895c04b25860ee40654e558e3a381aa40cfc70f65435e0b680431e49379e32587ef1bcd3c76a1590ed1482497c8728f1d2a6a29c486a90d7290239527ddcfbb225630bab01c497052a54fc80d5601810e406aaffd3cb1b9557f624c8e9ca8770ebc02180491c3a4aa270dc3b91c3545a67639168abab1bd4aea520d860648329edc6fb27b547268e4943aabf73c7c69d903c9e2720ec3458f12abf315648b24e03a4f61b5c81e55e19f865782a5dd4512975577e17882f72bbd408612d9020a9eb0a2c17882eea85b4e747e855dfabbe50b28d7d1af10755616a8b958529ea380ca2c8e58a02b095480a51ada35a20eaafbcd8d0f2d57d642085d71d1957ce3af850b1d9557b632395ecabe3095441b53779082178c9bb52e9907e042497455ef8276133421355eda52e424aaf5c1771b9539b612a8e6ca9cb010c78f510d8f7a1df43c84f99968a3e645b0949121fa2eb4a46910d29c94d8e9b18840a87750ec06355e9a5a6406aaf3cdcb1cc6010c17755e584aa3a4aae0c13f2b81578e68b8d211a51474e8e9883aabc337dc70955df840e080c6e555dd81fa07aaae6c83704aa5732aedc19d22e9481e903924124bd4fee41f849727f557662b0855f231a38fc9bf909eaba7574c41d55d78caa40d2aeac6f71099428e85190a711a220daae9d03d05de1a24376908ca6874d0c61455d1892a212a91bc83f092e48daae7c19109363a72ae6c837093204247d45283906e126494155cb8c8250bc84955c9885e3f22903d0e3240e523a65ac83f092e32d2ae3cd391a820bbaae2cd391a82414a9e4cd391a824f22aa8cba1299244bc9a38e352aa1570e02182f725f5570609b8dc6ab7f012c1d9939f0dda0bba979c77d1b554126321855921253696a878da4a1ff2d4441e910321fe2d9c5b4904916be1bbc94d92f326b72a9472f556b8ffe162cab5935aaa4354846e355bd8c2a3dfaaddc3bd0e8556e667190c09c674a6c71954c7a98e38c2a55d5252931533e3dd868b0f613cee38187071c0e3ceaa94c8310aaa54a2adac8352b6a111c41f55b5a75a56d4a6794ab107a56de38187071abf381c94554cfa99e21043828f69106d569e5ba948c9dcb1a2c77255b19cb23fecab655b3aada396cad955b5906a56d441a95b12b4e1bec3848705108220cc41c888d0966132c11c8d5f024a1a7441f849704a23a1c0528e0d015245146f991751d3a0ef49aa847f1cce0a4c05f808106b23c548a18367273956d641e8447107d569ead38836aaab3f9c59e55b1ab621c144208835106620e409282512aa956ce7fd8e58ab63569c41b55af8ce61aeaad6c83d16a23f9ca6055aba52e558aad4c83d16a63ffca9655a7a99e4ecaacfc7210626567aad2cf95283e503aad1d2f31bae5162ad0c0872181567e1b290c09cc3547c6184ec99d923982acec6431fd5566e19483b12b05566654289a92856439478e90df106220dc72a959121ad)) (q (ReplayFast.packedGroup 6 0x4b9c418871d099220e42ac87df0e36118423487550e860ef4b19866f0faa1f643ed90c908ba11ac25784bb2a0245c495892a30686382c6e58d4b06c24e849449069025220d2834cdcb077a132441c84c70ab23e9c3aa93c308d2118425784bb20d20e841d283a31dda3e7466984071e8a349c7d04cd3a172334c6658cdb2c860d3c7fb8da7106a579496b8e2a9b4f20dc6eb8da71b9a1894854820b1bee4b529fcd3f91a514f762038d289b7720c46dd883d098e1c443ef87d908d2118423584c9107212bc25d85591dd20ef4b19883f245a4f7441a95e9025210fc8d091431f86092c12a93211a5242546fb864b1fca42a40468dbd2af2378c79a53dd8e2258cc41c85590faa1f7c38e871b0fb61e649d093dd1c1620d49168fa7107204a48a1906129ae57a641a8129087e48b47d096169b771eec23084c708d21c441dc963325a61f543ef871d0e361f6c86493c308ba11ac26488391b7620c42ac87551f4e1d0caf488390ab21c7438d8e07286d57a60e881d72bd2407c03a842f10fa101c6e39045211a011c28786c52a6e3c7c68f920ca03f20c40e88075230a371c80f8031271d57a622e846b03a24c3403a95e8a193132441c90c90ab220c2b0bc8352286372c07f8d28a997042412a81eaa19320fc86494cb107a132441c85d708d21174230846b098e20d4094843f2342585c26488390c8620c2b0bd0951f863e8c7d09617226220c4751922d27b6372c03b8344ac2f20e4714871b0e3a585a6a4cf49213938e62c88e38a8a716ac2d68ea89d471c1480e561199f647aa864d4cb107a132441c84c72192156441850c98ed21c4434e873e99fb0d8c67e8344a997532c26488390bae11a423084c710624124864871b0e3a381aa25cf911c72162c75450c99072175c3218eeb1f8620d422181290ab243247148755107610bc14082b528961a7499a9309077a012cb199610a19320e42eb86431dd63f0c41a8129209243243aa883b056a1e9c3fa922b26120ef40258ccd2c664b82864c8390bae41242ac87a70e8158467c78dcaa997532c8989611107a11a422e88af106a110c86488310ea61d54a04883b20a24fec73150c9856a20ec3aa8830a99720d4a6584610e2211a4b08883d077258cc26481290886012c41890912286451c86454cb899220e42eb84c729961d0441887a7209158be6818dcaa997132441c85591061590e04080872c85584626384c910725844382901d1061587641f816902da450c146961cac23584441f846908c2131c91688310e224cd2b08c8350252132441c85d708d2117423084af0976584441886431dd63f0ca658045107e10fc7d292a11e2a384c7d090bf2286503c1f2962f075a3a8c9ce54cb899220c441c85d72092532c38d871d1c0d532e26384c908ba11a49e1883110721564714913128124b4c8a58dc6ac23131cb085643a5a6371a9e1d3c3107e590ca6556118e225842b21c8af098e132423084692c864f0ca2986a7057634c420a8421107635248558df720ea345c94c93cf10694a6641c8e8525321c443ec88390bae4bc41de834f011a34bc7d052f19dd220c294ccfcb106135266a48830a7b73f0c7d24d2f9f863f92a29ccbd196e32eca29883ca7871324b21846908ba118426388af278609f441d8d2f1a5a11a423084c706724f6c41e8d4910614f0e9e1827d107634b494c836304f634b49788834a78734bc6968835107a110c41e83b927854bc641f812922864bc421f80ff1b9600fc41890919072175c32192c0ac8320e431e865521294f6e41f88311a920ee49e28834ac8711a423084c72c8620c49ed8d2d1a5e09f419c883b1a9220f41dc9641009620d2b20d03d088620d29edccbd196e32ec45793db099220e42639641106215642348461115e424469e8e290e220d7c14290bea1234244149883ea123132441c84c72c8620c42ac807700f211a423088af21221a9c15d840b082a1084710883b1d663ba47e583bd0fb21f7c1a7808d011620d48a190b91a52143c6fb8e991fca3bd47e18f511ce54f6ea29883c9a931d5475e90bea6d701dc41c88310ab201e441a81292286110c02593d724864b0269eccbd197644c43aa90f3107634f49b553d7a28604a4217915f2172372c86793d71ea5590eb20846908ba118423584c91072131c25784bb115e5404b2196411a9209ec6978d2d115e131c26484bb095e11ac230845d08d254049ed883b1baa58e4964950120de1a24b1c883929fa372c71090bf25124544344883929fa388485f96391b96540471487430fb21f7c1de834f106a02340458d24a59320f49648dcb0772010481e84431069590eb2195011baa34b4697827b04fa20ec7cb88390d1238dc3ef8fcb106138dea8096391c6e1a2441c94fd1c4242fc94488311dd23f2c3448839197e53f471083bd069e022c04690bf2a021f6469288349c6f41bc6e54f97907a58e49648dcb0772010481e84431069590e1a0962f068644c4b218f97226232f46ea8cbb107210bc7389091106234f42ac8e290e3a1f7c7d388350252450c8af90b91b96433c9eb92b09f2f20ec7cb8ebd0fb21f7c1af8e3706be20e47cb871d1a9654046ad834b069a20c441a91431f6138de71b9090ac8732f465b8cbb28a620f296bc8350252110c86b52c9907a20e4a858d0319fe07c467a82090e224b2441b92d71012) (ReplayFast.packedGroup 6 0x5704b044e419c8243428d7d1af10655616ac2883cabdb57b441c55abab5620e2a3ed47d108144163889104a7af35b49eb4d9f9ac6367ab03c711063658ca6e2cdc52c0d5796af28834a1af435c41a4de78ec2379ab05d60b10753b2e13e8eca9c37386c41e55cfab9e2102824d0491071572615a95c8ab87570c41e51a7a34e2102a7bd4f710813b4e7698840aad355a44205307a60e2102a76c42f29d93bc64208ef1215d4636420903b11ca40ba834cf11107134667e18d189c070ef47015337a66e20e2aa4c7f12a9152be38094aea3ef47dc5da518fa67a3a3e03b92ee9a63330c65f920aa25b3324662920aac530a041af90f29ddb1c748d85191871a0e0c8c883851dda128441f4eed907e20d40458eed29963cf4664828d2c5146461c1838d2322537c41a519187160e147ae8d3523223d7415c883b225a20d46988d351d1e5502b14ceed01163a14b144e8fa75a20fc2508e8ea25b20d41c5838d059a0b3c896838b070a463c16782cd1eba41a2896c83923be4702776c2551c2141a683482bd10763bb43888dd3106a0b1c41e912d231a1a9c3b487490eaa20c2776c08b106a41a40818383070a0e3477684a1107d3bb612a8e1129f545a67549168a9f753ec0f5512da25a4b32834c38d227602247fe4e11811638429a7c77d28d541968328832aaf755ec41d5605ac0a2102ae5c8390b4a572aa0ecfd119b25072944d2890d4e57249a752898d3a20f26a5cef50c8e40aab13c3b32c4d52a66168c6329513b6641987c10a163b62958cf4702923f229ebc8331f8e1f049eb4f53872e0e4c9ce557999f633c482c51bb83de05a483851f7976e47dc8dd53dd8bae1fd481d506384fa0d029fcc0431d05355641a82511f41341641c8e0726363f0c7d05503aa0620e29ebc58724c939961d9804b257546262aa91890a023b6a9e4c8350252371cb04804502963c5284dc4b5213547562ca91d49b2720ec73f868b29a2364a9d2c27b2749410645c9040a57b12241bc92bcac2737dcb0981711a51367e34b8e071b3d349e12580d320ad33de6818cf703d533667e88cd71c253c4681288cd20454c3eaf08d4f90f641b299fc07706c60d12b1fc83d088e012cb1f93c49a771df4a3b536b8b221fd46d84f6f9ede20da7f1c84126ef1c449bb88e924e1504e76191a1107d58563f99614a30f0ee40644ee78b221fd43cb549b80ee54028f3c5a523cd34563899334a3d73c145e050c99ebe121481d50ab877a0ec43a1526d9f86094412a883924da4c6a9e9d3d321554b4e398873510995646ad995911cb14f0e13c93a4a1a34344a735243877a1da41aa51a380f23aca75ac7691d6936ee26488391b76178c23591a3106936ee6dd8833099220e492188310ab252da968c5d725a157760f795dc9b7736ec41d93c325a620c426384c9107215649e186a7258a36ec41d8415084a10bc864846908ba11aca8092ef23d60d7c41a8d151f424b0c8af52d380ea01dc9698e70a787132441c84c7106215646dd883b2192117423584af09764f0ca80949b0e0a3a8c3a98745107a0ef4aef8ee71069526ea4d846b08ba43249e19501230e132441c84c7106215646dd883b08d212bc25d83412262504c41c85590e361c743ef8e072125504e7148745107a0ef4aef8ee71069526e235845d21924f0ca808425099220e426388311b7620ec2178469095e12ec323949b282620e42ac883b0e0a3a8c3a98745107a0ef4aef8ee71069504e97794131d094f0e8c384c91072131c41885591b7620ec21793c308d2118423584af097601d403b92d31b8e00c47f1908122620cdc9b582f11a7620f485f87111c514dae9b58837279a4cfa8c3c425106236ec41d93c30992461c140807500ee4b4c6e3883b085e00c403b88390ab220d4022914321724b0c78a883ea30f10942648839098e20c46dd883b219211a422e846b095e12eca8091871a82577c41e8ea325de47ac6ad8d4f261e33040fe88351e223452987cd4f1ab6372c9878cd9061a212c6938f15107d461e6dd883b230e00cc235845d21925404212883108d2118426484c72792132441c8dbb107600cc235845d2192540421284c7106211a425784bb1d464bbc8f582811b9607f441a8d15086e37ea9e4c83d107215649e4844310694f2641a93c92a1647ac6cc8e64a79334549e48d431d464bba99fc837106a022c99f536b9072178c03b80790ab24dac41e8e290e361c747d393d710694f360f793cc9a2b20d46e591431a2a34a28c3cdbb107610bc7f153cd83e24f34183830d1b9545c603b91eb2a014afe8988e8525de0d2403b92be9b771a4c26384c9107236ec7e588309b771c4423484611b7648b441f4dbb88c2131c38284690e2236ec97388310eaa132441c85590e860ef4b1992d30e3a1f7c38d8fa721924f0c22e846b095e45c477a8873230e3f0c41a81292286341441a9143025208fc0dd83431aaa3e849fc4d05aa0201e403a90991b8e143c0228d0520c545c623084c708d21c444188755099220e42ac8743077a58cc38e87df0e363e9c86493c308ba11ac8b88075230a4f7423084690e2258cc96993c300ea371c8c2871d099220e42ac87df0e363e9c25784bb199600ecabc816d106955e685c842b081641fc41a8d0504960304abc53dd9b9603d40eb88351a2a347c9ee8f52a2e3131c38287111b76))) (q (q (ReplayFast.packedGroup 6 0x38bc69a55c3817e0314a0a53d19be61d4c3528e3f0e893b5e3de8ed6aa0f3a141409506a0bb1c1482e54bf8f7652fa82ec7530e89598eb31883499b751749f95073892e41ca779cef310814f8e70593e29de3210424b8ef0acc7598c66d883b015a383482e93d12cc602b466d883b20ba3834ae180ad226259d4b318cdb1076417468f8229044a57243be8f7106361cec38e871b2c5251dc70394f10f56598495f8e851b96542cab2808125d9542e86485e3203220da7b8c0ad1c1a1cfc353869d27b5570e41995c30e7e1a9c7b893daa7a31d143a1831b0e3a1a9c9e8937f1ba64d52ae1cd1f2cea08941108217041e0c6c39d8d3b08860ad4ae185e3203220daae1cf712b86542c0258f8eaa171df48989629257e3a146e58f5f10ce4324879956525ce542c934910ca7b742a441f4d1f9c1a1c143a28753106141761149595ab2a210266dc0ad1c1a4acc41853d1851e454a8d4c0fd02d247dab31c0ad2cc5456e8ad81f1106d387613e8e1cacc720f41148e0d0d3a37cc39f8743063644c4b31883b23523ccc38d883f2c523dc4419822122ea20c434e877d1c0e478c11291a126aa178c8ae83631c6d3dc6706869d0e8644c439f831b1be658a441f88310efa3ccc38d8e0723c608941108217227e191c9c28f71020a4d527b8cead28d23f4466c8d2127223b1c7b892bf27a218ec2ff90c8ac9b085c1128fa32cea3554a078e85018a58b47098fcd26a946a618d91a8acc7383441e92b5106159d64189675106e598c1148221107e593492c4e2182123d24b2e8e9328195936b3a8837106a20fc08496630452089411082171c1a02b4b268e21107620f4223804b19b612847d4905d00fe030c68f8e6320a6539414586a7056a450c69d8832a1631fb491553c5907a0a449e25665acca20d2b3ac0ad2cea20f441893350452598c3888221108220fc24b8ef0aceb59d485882210452598c9ed80ad27d620c405280a9107e089410b964d10764bfcb358dc6aceb08841149663107e1df442084971de159ce323966ea08f411c41956718e9a2132b37c5a51fd559b69898e072b3942c6b3182290442178c4208485216159ae41a96698096599e41a81052ccb111c70951979066142c82551d7906a55948eb91971f51388634e93351c421c5473c525990821264778519799ea583a965d2cb1081405680a9354a6ef05c42e18832a61b4c34a0e81d6acc720d41128221042e20c4b318841015a02a4052964d26ee1c4441d9335107e20f441b917b26ea04242238cdb094220dc084883d0096465c7a08fa91cc6030c753963f0d4e0a2ca3b91431065539641e8e63088e539492c5663814a20fc05491449c5f343c7095327a6964cec99354f19992331441980f5228653c2b26c6932c99460641987bd09fe460299ed33d00ee58448594faf9f5e38bab30d3b90f7a457ab1cc2f12c71410e3dc864b0eb21fbc821565f8fda49f2b2ecf49275a384ab2dc74311c61d02b2cc5910b81595e9829334a9af535c4205655a73a4c7a969d2d3176d594e8fc8f1c9ee70ebc7b94cd1a83a456a69acd3519a2371a7ccd1b7167a3e62b28ce8525dd3a6e3af8e9aac9f15046e652658f8e1644932544f807e513ab26c7551c1a591c4718742ac973aa47e55649a5363e62b23c6931a25413e79a874d0e85337666e904eac8b20d40b693f8a08f142c823507b8a024dea9fbc6a51c094d363e3878e9c974da49a38df51c9557e609d95f910713ec69f9940e9c6f3414b0b4f2b907216947954f9791aa400a692c69328cd454688d8f08a9fb1a9c85454c59f8620d401f8cd51ec653147fb506f9ec63e9405f80c521814b26a15950eac730a04827543189424a32af2c835027e0114af24f99971a3c147cc5245a48a50c2739c83f087a0f247ee4e09907213247044ef3892e3bca69ec1330582484a697d0a9107d57ceaf9883aa2ff358c798917e9a17342c41e51f7906a3f444328eb8a92f47f4a4b920a9baf1c6c38e8ea91f8e444aa00c5a51bfa500441a543f9bfa169441a943f1d3d3ad675a883ca87b372433e943ca9af1df4a6b4f299e52375c8fb52f1a83a03fc6e553cf906616443de8db11f8e57daa1bd43710814a6689c946a9a2f3aec6d553dbaaca2024778538f892e0c5c9165045862e40ba80fc2cf291550de89c94d78fea4632a50cf65294157be15e95ee9c731f1c71c50618ab220c26f1c3bb201d36f62178e7119a554c611c95309f93406c7e44f6f906e022c7b752d59ebe117481d50a9907a0ee414a93c4a1af51549d690d69b6316443de8db0a4b349646e554698d3e13fca348e049c574d1c7828bbea027404c8a0517f8b4645fa682cd551a093e1e420877d1f0d44ce34d9132a05b21048168f6ca5af37dc0848fe49b4f125c41f56438ab21db495a51819066460482351e79c1e479aa4cc8410792131ca4c4cdb84aa012c0b35253906a10fc9295041907641048464f45a19e20eaae8c48f2ba148969128dc6a6e7210493c937299a704a49114f9d906e331c65f818b1ee143468499095106a3f0c0258e131bfa04ac41956099e3647a441b5221a6aa41244184e019c02292c877929f144a288c4418a4caa4320fc251880c9c5b20ec8678e2ca313462441d556b8b9a55aaa59d4b3106d52aea5588409c3b3874a90553d824a54f28e9d1d3244147566b491d4ab83) (ReplayFast.packedGroup 6 0x333c18a92fd107655043aa93871f09517641a945d04520884b3a9669196e3dbc1de8225042e4f1402586a71a660b1469d961f245a5074419545dacd220c41128221041e3dbc114947b094220dc24e849128ba32dca3284972aca32f46ea8cbb052a0ef43be90432c0a336c39e871d0e721fb4a6c8e07107634943dd91a3058a48e47c287b3207e10b49c38dbf2baa377c9954cb7997a32dc42083d11cd159a61128217106a59a49aa52d3a5a62ed2677c23d096610cc677514b864a452aaedc3d32bb543f687e910128b62d7aa0dc49728354e4e4dc8e472726543ca744e7f8096110c81e50e5a856439289bc1092cc93c8e25884bd1095371637486e71b8a3c8c89b520f90761d5434492089f0720ec3098f83241d482641d920923d239faa97c5592a5d43162ac8769256939fe73f920fa9a2483a6bdc835021235ea7f9cf971fe5582eb0586eb0a0e3e5ab37c1a52129350e69c8d4306b1497e520925eaab7549c0cc8ab0a6174c2caad54e98332064455894e8ac93128441f5465aaca0c6c2319464aaa320fc6e58e85051a0d246a28f36a42333649088fd0aa0f45e43d54cc39992330ca834e35851a20fa8f5cba1171a2e545d791eb2222481471a8d07222e5542a58d4b110614df641d850b26f932d641f84471969368e41d8693106620ec3e08da2a40f1d64b2d4e8b95262aa28c0c841092e0c5c85a5607aa8653ba69acf652c19591e706964711c64aca674c83d052a125c6748d34ac77210418b963aaa5b20f45a88fe72a5951fe1108229107e51fca3d831720e54f8e75194fd258951fe3be820f04420894b3a8f6f077a20fca3d8835015251fc8d08e0d27c61fd4a3593dd19b60c6c38d871d2c0e48b4a0e88310c86178c4198591233a46042ff8e8aa7c7083c11082252cea3dbc1de883f28f620d4054947f042e4f8c90388351f463554b2452079066088441f9675106a46842f188311c1a08947b783bd28f6083c054947f240e4f8c323966f0caa1ef42d290432756368c9c29355298a4ab408290c51f9e503c6948f4f107a4eec2e487652825368e418883b0eaa142c6d191af26bd4f8e9039675107e088441a91a1041e08947b783bd28f602a4a3f85e32aca4eec41f8221106a46842f193f30fde1fb47b7926f0e7a2264418820f27c620fcb3a926f0e3a1c6c7038f6f077a509c11088352342178c9f987ef0fda1cf444c9565014a51ec4188229044a085c10791751b7a3e9471b93551076430413d8fe11be21eec046883d0f664b5c3b2876d27154f8e41994cd0c8e59bc32a91a3107650e43e68f34a34720cc74b91a327c54e2e3e686551099481eb3a883f2856481c87690ef14fe29c493f80ad044220d48d0938b041e08947b783bd28f602a4a3f8c63179238ec87b8a3918362e84605821718724eaca3b8833144a543c8fc8fa31aaa45d4a9a93552b4a397c6ea8315094249bc87c94270e3a585ca8f8e071bba26e469295991f3151fe8d085e3275a10fc9de8447107620f43be93ab1dae4a2c91788330b5a16acaf58ea91ebe1fd4937947f2cc259268ba95a4a8f759d441f89a9285643b48778e3b18363dbc1de8ba1181608848bd80ad015202945e4914526ea21046318c39106a481c8d093ab14fe4ecc2f1947721ee543c53d8fe9199e0fa41ed83e7277a478ca0a8c29167a16b42d5808b017243ecaf5947b139226e43fa8e5f2c91333e05480a526ea4514420917b2cea083c10b8221044a3dbc41a93ab28ee20cc8d085e3077a3e8c6aa8ccf063634dca35915926aa3424687930d1c260a349d44ccf9d0a503c86080bf27b533d667a8d0306a934d61e991451a6a333c81e541d9aaa585a9edc3e707d6384a9d4c83522f6570c01f80bf2aca0f9c9dd8fa32751598e1d5835d28814e4632a863aa92f4f84a4b4f67906605b40198f66a8d31a94af5506f81f23ae2b33c5450aed3bc624294f12cc24afa7b7c229044220fc7b78ef1042e0894b3a8f6f106a20fc21f88311c1a02b4b338ee910764e148378831044a085c70693551ba604142d293ab28d24e42837c8330d3a1cfc18d906f26a9599e7b7883f106a089410b883d014a42a4025966720353bc642083c91de15926b2996489edf02b47068221045220fc7b78ef1106a598c9ed871d283a36b4703831b1c1a20c4959883b20ba410c3be8835044a088410b85e327561d0c69d940d0f56478c3a688330f6a3e847d18d111b82593432a884d0fda4fca9edc73f0d4e1a749ed5663907e468441a4f6f845208847b7883f106a08848d09663107645ecb3a883f106220d4a0e927b044a088410b8e0d0bc602b482e9043014a4eac79987430e7e34ec3a68dad063620cc70391e3281a1eac7d08e2f1f461f3474287cf1a2242f432a965eacc720c470680ad2565507641f941d106a08848d0541da83a20d441f88312cc645ec1128221042e38342f180ad015202949ba91452c2a395441d904327563ccc69d87430e7e20cc3a6831b0e36381c8f187ab0f6a34147d18d112c9a195432b965facbe4fca688c74d0c7618fca098d10a7571a9c34e90a89cab1d5496686931a4a39543a44d11a1924afaa0ec22904423dbe41f8841092e3b4a94ac64b2529594e51c883510662894b294df1aaca384c66c80bf018a0d5c6f883631d0a3dbca0e8d110bc64eac0eb4e2f906a20f41dc804b207a)) (q (ReplayFast.packedGroup 6 0x599ab4bc8412a1a469a9f3c25127cd5a567af87f523015a4e41c84cb2cf15a4687294f91cb22d4441e94c11bd63eaab47c0871ff9496e3aa925aa2a347146109150a83f0c64a0f5639ac7220eab46c6a7058e1d0a997c44724d1458e8b18840a10702940cb9082a05720e474f8881205553d6223804b076653d289ac66b22694c3e0a08834a14b429498790a69ef320cc094842f22bd3eb6614879d1855401e2179006a9932e84a645621892e58827a1cf431f5a20ec7ff883ca7b34f647bc932ead1720f416390a8a4e3210438b9270a91b569ca2d948cad134e747a9968786e60d12a12c29509420ee4a125685aafa53e2a4dc1f129355a0ea0c949128b7516c5ad56819bf22274829567f96d23ffc360883ca8f337d488a4e9b90763cc474d8dc899bf337ca3c5015a02a5452b3ec70506363bca66bc8350276495466b93b6a78b4eb441a8255021200fc67d50a3a14a5784851504790661f1c8234d6b9ad235ac2f695ec997720f465e8cbb23c24f12b3dc6cf0d924232a47ce4d205e51448d0526b906e022c8d0888524d53d162878f44a85750aca478a3921c959e641c80ad04a23ac267dccfb106959de7e19282a7d70ecc41e88351cca342a788d5532842539c78dcf1b1e213ca69a38f29177d49a641a804b04a23e3aa85d2bd26553dc6a7c924121bd502e092940aab9320f480d90a8a87320f414a9438ac07580c8545547a286551c8a1836706d64e7268fc83722925732898c83522ce34a2991c83504a24c8aa9fc497052a54fa72ac841092e3c027b0c295077220f480d8f611b8d585624c819121b5597e87294f8a5e338fc80e4cf7892e20d4084808b2b0607ac7b58cf725e138be1de87692835388e0258e229e6719cc3a7908c9b83370441a564da2ce37067e88e8301fe00fc7424d118ed21c4c39f518f8aa64e6a788ca8529f1333e41d850b0eaa400a723ce47291e28e4abe50f1a1e2333a778c3171de1475e40491d6a047408c8128f1128a23bd48c754a5a42652927c1c6151f0552465bb9490aacf2ddcab3548d96ee523287ecb752acd46de8db90fca82746dc5b0529ba53643f272fcaa71cbd539e55394e69c03380453f4e3b9c0238ea877d0ef14f93f968778a7ea1c343bc71d5261a4c2438286fd26121bd438e9308a7aa85750ac87150eda85643b2723ce4721c538867108834a88351047f250c7a18e504aa98c1252a61387665d8e1cacdb172cb3652f1a5e220d282ec879107a386408291e09b7f36fc4204e799cf22102a1ed447287948a60cc9228a5c74b8c41a5237a46e20d2842c12d21093a8675088389fe73fcc41d552faa5e20e274dce9b10754f769ee8840a55f4abc41d52018ab24aca76bc77d1dad378e1298de2a2ff35948bf51d59ada4752ac2d5852401366eab28d9aa69f4d3c4204f4d814e3d32a03d40710813c86790883a9b4b0cac65c4cc5998a20d2677c39d19dd330e1448cc2a03f02ac80f4d9f9ace367a9ebcd6927ad543e95a83bd2ae1496e344925a9a13394c51c8e011a1250aca874f99947238047298a7f1f322a14b30942b1b4a43e2964ca391c02394c7cc8ab11c2a549c9648d08ac971a4cb254dad8212484298ac7192629333e87b8ccf1c294ea63e0930d8d261eaa687cf65227d342653f8a7b1fd145663be913e9a6f0f246695661906e2a147fd8e8a9f3338ec53f90f6ab333aec9385431a74e50c2ad2c4a1107d54d641f8dd3020a048c1e98f4b2346583aad8c83f107a32d4b1250d5a1aa56c2ad6d5ad10754a763aa85592cb53d361908f4ca61f20d47e18df7261d39fe73f883cab6356c494e4feda4ce550c7f68f9aaa2b012ca8a5353862658a26a7c835088e042471b82550096353a8edc83504aa476a996cba124094e462e5863d2721525e4208e0f1d1934766148c2b0f3e3474a4b883323f220d2ad4d5a9265a545a914d451031648a441b55879cd6561a680c0811a024d4a9c5c835273a04a469452d79c1a156475850db890a3db67b68dbb079211eaa49d5172926516c86d4df19cb234c49f094ee9c6f20d402584471af54d7e2238e18a8273e043d586a71c313d3e42084852c7558d66e380312c694d1641c85a5268954c612895309f9f01f41a954e986ea0dc49ce509b891609041cb909aa00f0af426384269cd30f242648e68997332ec65c9006a20320c42a08eb2a46f012c7674cc5825233246628cc1087e585a842c3d921094d1641c855926894db69b69236a5bb20c42ac92dc9f1b20ec2878f8c9cd306648394dbf90123b0481b503f814a3d326f5c9cb1392499c98c8dea9c6b3a146e58e3506b148e631081f5106d41ce18b9072a64720d40259322a3474eb421f940c99f7353c7094ecb8ad63b2a681cd0319f60d1a70cc83d075e3862a6cc839024a48729bdd37b10753a860928ea0a7134e2441c4d338efa3e029c4c4cd27114f1641e83b327893e1638e8748a70f3e546e3503d907a0a3c81e4fe586ae42fc04695651fc940f6162903c999f49fca9354b190621564a584f218f7619ac79054a5907641fca528830a6170954128930a9edb3db44578e9ca5c704a49714e79a29239e2a2ec7551e5959a6b34883ea0b70c4c747ce851d1e372a67ac837010633d482d51a9a35220d265bc63f0c962132b34c83104423dbc1149669196e51742238834a8bb517436d86cb0d8a) (ReplayFast.packedGroup 6 0x3884b3394731d1220ec2ac8e210ea6361c7e18f492156433c7b582bf05660ae4a69883d1b8e374c96e8d791b0a38c471f851b0e923f1436c8e2d0b661eb27b5d33f1c423dac41f50cf9c421d4c2ac90ab0c86361c7e18f49219e531ca2b838f1b02346471885ab23e638fc70b939b223e20dc3a48f650cda427c3b98e5d0cae1b543948db72249531e2ac87531b0e15143219141209252dca588d81298d433e710933f1ed620fab33d3ab107d36166bc85b5298d4b763a992dc9b0f361c6c296669d133a24353883b085e190c7108545219e15647e18f492d2a3a241dc869d10795a56b4a816920a23fc2b4acfc31e925a5434e883ca0a3020482880c89d133a2441f4ff781023fdc828c0d72c613a2671087530ab242ac41d842f0252190c2a290cf1f863d2478a944b198a3dac15e8ff12906587a7b5c7530ab242ac9628df30e82596c420883b1f863d2478a84972c3e512c0b491430db23dac1468d43010e3a2482896512b6d433e86794b0aca33d8c7384e219c420c5c18d934ea89720f414a963e9c433884a25839510761a4c710944b072a20ec1c0837f06fa0decb28946d28d21564b588d2ea8d320fc41d887b242a3d24a3487bb107615647e191f31a3242a441b925b1f064c4c39390a3275a553aa36ce2128960e5c1c9837b2ca251b441f544ba8961a4cb24546990823bcc44490acac93388490a9651228e15643a19649106e0ef4b2d816902da20fca34940f2aca3e1ab24c5592c924b92a25d6511c4248547a4883b28963a4c34e883d0d4e15647e1864307723a948a180812576461cb3480d71cfa4ca2749d44b0d3a20f4b28887b1f863d2441b9137107d39f629d8e7ca897388441d839d0736594490a85592cb61d0c1de946d107d4f6e1f690be9a833614a63546d82d205b4a36940ea5cb596c3a183bd25c9369e3e38cceaca33f0c7a4933f1e2a20fa856c841092e0f248564e219c4235e4b28883b1b4e21046a093db1a4935067a48e211af2594441d8da71a82512c8a3816902da3d7cb5a85591f8620fc749883727ba3f8cab295e925be503c040883d076233e2a25d6b51f863c5441f4d419b4e2104b28883b1a82451c1a492e70f764d3c3be944a9a833d247e196b51e2a20fa6d3c4850ab2594441d8da71a8205648a393ad2d6a1d547108f4519e20d141a4914325ce09ecb518443107a1a240e58075036a073484291d32b821b0c95a56a38d265a8a6d3cf491f865ad478a883e99e30d8c67883449a835ad4b2885591f863d247418d41090a369a6a0c48510761eec34991470eaa3d241a2834919e24b9c8a190412d46350469c86c725f6414c1c183bd256533e692192b49b4f3f0c7a496b51d06451c1a281b51b4e436c41f4cf19f863d246788cf9230e032441e868921555ad609596b4aca338846c28d792ca23dbc9d68ed7090a4a8c8a3816902da0d241408e8e9daf21049a78ed72a821c6c38e8e2d1abe3ebc28a4f6fa54621ec7108d791e9257847b78841269e1c6c38e8ea91c0e432a7b7c4852546451c7108d851af215647e186431e920d141a48281228633c467c8e31230e03246f68ff70a3620f41d88f6f1f8a4ad4a5b8e2caca35944420848525463334140816d02d23a3a666d2a3228e43cab28c83f1f863d24951887b0fea38846bc965127ba3334ab2914702d205b46c285591ec610fc9c28e31245a585ca1c940f0a363a3c1de83b11f8a4ad471685b321e6488419e81b729b9594695187f51e9220fc6dd887b02d205b47e18f63087e3a4c1e488371b7a44149c79617283601cc1d683bb2ca14a8e7e18f49267e3c5441f533fa8aa5ad60929048a98f531c71653db8b564f6a9eec84127ba40c438e9138a10720f414a83b92c7d388671090830c865ad441d933f0eaa3b8c97392a2a1072104388934ead2b04a476756b59c42535c7e18f492d6a20fc0958f1502da05a48a390f30502121474756b5907e41240928fc31e923dd478a90f302da05a414096b51b953b560c88ed49c433884b4a9147210643cab4ad69502563f0c7a48f15107d4cfe03c8e989c435a546c085ab1c423d2499f96949c4321049edcea9269d4cfe7e1812b2c52121499f91431e2a20fab4acfc31e92412441f8f7521e6420c7a48fc32092049441f8f151eea43cc13e828122865a548bd93db28f638847b1843f1a7a33ec6e383ed1f9d3886b5a884127ba4eac710508390761d549738ee2a8d3506c9d590aaad2b3d247e19049024a3c547ba90f30502450c13e969528d23d247e181251e2a0a048a1827d1ec64d5469e90831b8d51a6b5a88410efa4fcc9ee8e210d3a51a441e858b052a4efa710d0430efa15647e18f49281a38843d5965d106e1ed47e686551d864d5495d874d21555ad6242933ea9bb34f4a6e8dc6aca34ff4b284f75906a04948a38f14a737381c315939a9e8355947a08f749e7f20dc65f8f3e9b2720ec3aa87bb1b255ace41a868b281a04ac78a883ea26b1a1c89a56b18e22496ab57d3c5107d524638287ea9e533ca4607524fa832493ca4856ad94e23c42b55c493091a212ab54d5a92af539b67368836a5334a6442056a7877a1da40458f6aad4b5414a429144ad470a046a28d39107648ec8bd883f092e3cda7b0c83d087a3d82b50d26724155a7e2d587aaad3b5984538927ead3720f41638d0aad3359a477b56678c86))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf246de55af8f761d3cad755d9abb2530a847c58b211d35e621f83c9200d59b636886dd0f6138c617d90529aff53a46e5516f9b9a37fc8b74d819b0235fc31d4d118abe3442803c129200d57de2e58643106657dc2c895bc99c33d249d68cfaabef20cc2d287bd0b2236c4afb566facde361c2ac8ce11c62172cace8d812cda1a746bc883f092e20ccab18f492c3a53dc79284970ab20c5c34e813d08be3aa46e1921504a24e3c74c8cfd2a9958764198317092e53dc792869d027a3aa41288e991e2a587cb0e566d9b0e59bc2e585592ac620f4b3692dd1c4959b641e883f1b0e59bc2e5959d1b0259b414a8cb5092e28e42ac8ce11ca638046db9661150a558c09e8f491066111c9508ffb1c62306c18b8c0b26de3f7471d92010eaa1eec1de835920a60d3c9fa93ed228e483404694d119ba46d48464e3b879230e41e883171e0a2e3424b8ba1106620f422392a12cd22d4c51c8e3b1ca6380487b8bc910762cf47ff911f2c6a43ec8818a8f035a3bec9ad9107286a48fca0c8bad17824da468393ed077a0eac1db873f1d52319481691bd27fa45346144fdd9b0e20fcb3785cb2b3a3604b368317107a0a5465a84970ab2558c09e8f4919c220cc22392a11fba5604b3492ff2a7e58d2ac0c83b240256041de90af25520854b2251b59dde19bc8da53ed907a0a54a6a9052a6df1a4c9b7883aacdb1564ab1883d2cd2111c2e5959d027a33844198e311c8a59b4982883b0d464c241de93ed2d3233ccb1f828b283959be3218d870ab220dcb37883f093245843218d870ab220dcb37883f021238c47a4844726da20fc22386431b0e156441b966f021212647188f4904aa3ea4046956122f60f247fb85d526fe51dc67d8832aac320fc0848d871c62156432192590bae3bac3be87f50e223bb4b3987eb2ac2475c419536da6da0c5c14a91792cc636dc2eb85d51dfe4dfc240847d28ee20cc9b89136a2c320f418b91610bae453a8b0c83f106e04242ac8d870c863d2484a959d2ce6458409e883320aa597478a93b72286593c9164f25a60a4cd289bd1371e4a05bc8aa4db78ab2190c8b08ff78ab220fc6c386431e924254ace813d226d39d6a428e74a6bf4d7c41e56859066288c8fe96849b873aa43a0536f8d3a4dfc41e8dd12cd24bfcb1a52dd8d264b72a61ce3f29855606718964a99bb3d246fb907ca3371d54a2e8f2f2335362e9878129208d5346a6888d51b154dc6092812b20d1362e6c59370a9a3362ca684f7fa36a3dfab37d4512cdd33966728cdcaac3049409d883326fe51da96ed59d1b0235e62ac8e3125d538967128d7925b93896b348d870ab23d246708837049a389288fc83323f2289487294fe9c63174c2d5959c9b0f599c2e59451234220faa4bc5550aa23d92675c3b323c2029c6754e178d16519a7bfcf7f1b9933ae67580c6a1171564b584f979f2e422a9f5c83d058e4faab3ace0d2cea424a6c6c7bb1eca1eaa722c6932539417e2fc905eac9f4cd468a870f1abd46be0468d1ea20b1fd48824e7189260ed48105589872a0accac44d199a3246c2927d58f249d3f068fe8f9aa6d72d14b414d898e1e381aa49cfb729254a9e084844719f53a2693393d8a19720cc2c88e969db320f476c883ea99b3c540b6941a9db342a465a91e09a83020406b80c89af335e46a05683a8265a0a837c16920dd599eb3393ab107d599eb3388331db2210469d96670ab23b647a48fdf10661694420864326ba4d3ca668ea9275a57848654d9b9b3617d274cc3bd07624c2276cd6671066156432194b71db213244198d3b28ee45ec41f848523013b66b338ed9062e3a64b3388330b2215647ef8643296e16947e18f491d1220dc9538d891e8a4dac41f83171de64e147b181ad04423f04738907e9d3320cc8bb94769db320cc2d2864310761d5476c850b0f824df474c91af2c9d4dae41987bd0b4a190c3fa877d1dce4dac72285411b193a269db883ea08f411c4195379857a0e548a04da9a60a496a710c53b2131411e2c89046accf599c34996671c421d4c2a285591e9236a49bc831b1d120c5c3a083bd070e346470b9496a6f35ad4b338e210ea615647e186431e9242ac9bc85591c421d4c6c385452cce36a4718911f0ee642ac7e186431e92558433987bb2b02530c9b78dc31fee36dc39191250db2533cb59883f22f6125cb0e537990824de4afa91d9107e5594396917b1fee587478a55619c421d4c2ac90ab0a8a599c6d496b51f86190c7a49561224219cc3dd90412b02530c7fb86c32d3556063ff87071c7e3d94ac051219c42599c2ac87531b0e15146d48e3122421974321874325d6370c2d5956b218536a632185011d31430e8618da92c61558671087530ab242acb5a96671f863d242179561290a534c26382bd1e8e488c41f55618ab2151432195091d3235e497587ff1eca5582b33d6671c420c5ca394e8986361d22b33d6670c8638842a28fc31d1252c46bc85590ea6361c718851b1f8a38b42d98d8510764cfc3218e210a8a52c46bc85590ea6361c718851b1f8a38b42d9883b085e57bc3218e210a8a52c46bc85590ea6361c718851b1f8a38b42d993e2abdf2104afa92c5107e45ec824843f2bdd4cfe99f883f21561eac3d6944b22f6597436c81050e861d241bf94850e0a51f29f1c5590c864124264883f1fa652ec9f18ef29d13) (ReplayFast.packedGroup 6 0x3f0c78a803f2c2e5494aed8f011c3a54326b8c83323f22894b378841107e20dc2e58ffb150a20f46328c390d3a302c6b891a314723e647298d0910625ad42ac90492b3a26e47e18d552afa3e8ca7f8a8f26b638bc9008df3107626a4725530b9e661b046f94d71981620f434e8bc9150a20dc7fd8a25253e438487a883323f259bc420883f092e2d446328c39174216ac2d6812b1472394c7f296611e0a0c5c418855925d62e346b88c392cde20cc8fc812b106220f434e85ad0b5615649758841144a4a7c7298fe52cc228e46058a85106e3fec87090f518ca26a487294ff151e4d6c87c8e4a9ae320ec59d8fe7256643ec88189b9077a3bec9c7957d2c66441ca7f9143151e4d6c6b8957f27264c2c5588f15008a3c047ca9144a23700fc78a4e4b9ca620cc8fc8a2514724394a7f8a8f171a0c5c41f8497174226e49c78e4b1562094488d8a25106647e472d92672a8653c46e5511ba76246dc9268bad2c323bec8854e4b93722e342ac8f051792306c5a8883d174250848db958f2a9a3bec5d69107178248fc6b88e4b26d22cf49028d072566350c61083bd2b66446cb1995431cc1586660d8bc91e0a2e845c6924d175a2f049b48d071842156441f923f1ae22cf495983bd2c66450c78a911b007e3982926cb51107a563caa64e619cc249326b8d23f16a250d45c68c1b107a2e84aa68b45175a2d6c5e08e4b26d248146839517184232fc6b8911b246a5862976c08306c64bb2b37d66f2a92509441f566f907a4564419966f269e0c4c41f954901160ec4860914710620954084883d0bae3f5c2d585ad1d513f5e7eb96b51fa14d3eb3783132a9220fc25083b11f2620c4321808b04aa04242eb877d25a24d3c9da8605290e3844a6f914929f53f5e9d6928aacdf20c441995490116095441f84a1021220f4b3785d70d3a1564b5a8fd706361c6c38e922d1c0e4124a0685590d3a367c67c8e0f06c6478ca0e540d90761df4699940d23461f3c9e28cfb1f465074022940f1d0a456c1d683bb21564e44827874d24fa33bc6f2942c9faf20c441985d72d6a156441e869d0c86552412a883f1d323f5c3fa877d269e50348d19045296a4f1467b4fd7907e5524250808b106220f434e8e99282a0a4c7e5883b0ab23f5c41985d72d6a095408487f50efa4b449a790452b06451c78a8fd1008a111421c922f1a3e4004a4e8ddf19de37ea8efc04523bd5526aa4883f22b253f469d51e79b3e479aa66c04b088e3e8ca6655b5a28e42548498fc302563702912d1e12449575e3be88330626175cb5a883f0fea4fcc8485549aa9220fc41888330bae5ad43fa877d208a4fcc848c44700960ee4a13922d228642441dc9491a84e5072a20cdf72881411618d9044a1b337ac86c5549907a4564aa44ded807e33546f655498efa552441d8833106220fca4883130762575c09282512b69575e41e95d7106d56d6a1393bd1aaa56d2a48d66f1b3e592c2d58d24aa9320cc41f883d2a92524418983b1284e1a747e98d00a92320dc418883d2922413a680c1250bae1fd49a793f30e361c749168e0723465072827c69d0ab2410c8cc934f1f0e1c6c38e8803100e381c7c09391209e49f2aacc74d24f95246aa4947f1062524441f883d0d3a4e3c41984970ab20c5c09295590d3a4e3c24b8559062e20cc09285ab0b5a370c7548e991a025074778922eaab33e048d1941d1a023bc48555549906220f441b95d78fea175c824949d8b5a16ac2ac869d20863aa499091992456200c761874d2939524641b85d70ff252444038803107a20c441995d7107654a434591932a9220ec75187f92ab2162c7e99372aa9320f441d88372a921a2c2eb85590e0a5902aebcea32bae20cc2eb8fd31d19575e7518833290a175c41f88372bae0ec43fc95370bae4fcc3218d010102029c706928d2126374c2d695db26e5575eaeb90491d4652143fc85d7292216ac2d693732a5e16b42d592790c5a180c9cd81cb0362576c6ea8da4abaf20dc7518833290a0ec42eb883f0ff24fcca4885450c86575c41b87f92a6e175c41f93f3106616ac2d6812b1c024dcc42f803319923d446e555d7abae40d4699926d21264004ab585550aa24a5c3ad937324f254d46ea866d1b8e021cacf4da59b4a371a700c7f90bae524441986430b5616b409593731c02450c98f94751c1619b471385fb2b5554de194832d1c9951d6a3a9536ab6b175c3fa877d277a4fcc7d18e349a872d1c5ad95a8999320cc1d8883f1992350c14695b525525a9483a5495aaaa5252aebc63d2bad501618983b1281d456e8ad94050526477ab37c5d72cde1c6c38e8e071062599cace566facde20fc9d58d3aacdf20c441f88332cde175cb3386431b024c6c7a48eeb0ab24eac12882291d32031c95d8f15011a450c776938f1c1e1fd48175641ac8239daa0bd205282d59be419883f1e92175c41896670c8659bc1d8948726360c4c3fa877d28d647b46808e0122863c541288eea9c034e3c41f531b824a04ac98d566facde4d3a712ca9d24722a6a96eccc9198e4f626b8cd6f1ae23d0a6bbcd751aee3d0a65fccbf19824f62aa6d4192aaa4daa67ec8410bae535a799cf3310754f569ea920a9e4b2cecabd8fb72acd5326a6493469c8718a43a45443971a3c14a21532d98ca4cb49a391c51c85587672c95aca3734da463291b89b7b)) (q (ReplayFast.packedGroup 6 0x53da7b3d3fb04463d9c710962b10613d9e8d0883e9c434fec710883b0422356c7b38833209a022cad28229096e130c1118219107e51c4974843f0212532c1468d591a46372c67f9571075a50b2826c837209a20c4b15cd5b27f6132442087f50bae1564b158d651ad235b49ee562b9ab64fec2ac813b04521324420883f043258042c886410fea175c8bf962b250a4f94a238eed0a76366aa23d19d1b92511cb33504d9ab64fec2648837209a55947c3504d9c4220ec6ad93fb045220cc69e8223043220fc9c2883322ea413269ec0451a794136a0f8dc7209a57a2710cd5b27f613242668223107e38849359019107a20fc41893fb1ab64184266875527de490a710c8331c424682935cd5b27f61324266883724d6388642087f50bae20c475985590eaa14ec7108f2f1aca4f76786919d0bfe4f72935cd5b27f6133426488410bae20cc830883f087e1fd41148219027620c43aa926b1dd24fbc1de8ded1f461df47d8526b907e356c9fd8229043204ecb0050599aaa5012681cd0320b145fe38e944722fd3cc641e92052b91580641e90a92cd65804711500f893a403a710c6412336388479855a9906215642d28da2a2ff15642eb871d0e363aa48ce9667acce4bd62d192f4a33719042eb87552336370cb33917ea1b3545c86c95a8a40b021c71152438942022c12a81291f4a490c7748830a68f4d1c6a192049c672cec41d883d16a23f9c7194e218eaa142c710552d968a54b27d6d2e725ed4d0e9a18fad1e6940861dd9020abe357c493553fb907e4fec41895b50ab2190ca5b53fba8a2172c8d055b59ab620cc41895b50bae4fec41d8eeb20921fd42ac864319ea49dc2d695ea9dd7356c094883f087e175c3218eeb1f863e8c824842f0ab20f246dd90071ce634dc9448cf50b5a20f416082bb1d521cfca628e2eab6b21046ad95b50b963b5441b55b5906620c42ac8643212a20fc42093ab1b0e412473983171ab604a441f843f212a3f0c7d18fa1107a210424b8e2f2b6a42f43d1909ca7f74fec2eb88310c863bac7e195d71ab620cc094883f087e3e8c7d088310eaa20f4344855927de175c418855921561fd43be8fb0abaf20c49fd95d7106220cc9fd85d70c863bac7e18d5b025220fc21f8fa30eaa1564b35968cabaf1a2441985d70c863bac7e18d5b025220fc21f96451f4641243fa87550ab20ee486895d71f96517495a831b0d8a42447d8942707c644e46e58cc31afa3e5a9fdc83f27f651442e591a0a7f7210441888331ce620f434485590c8642547e18d5b106604a441f843f1f4620c43aa85591f4242aca0d4e739ab620fc1e48497025210fc739829520324fec41b952f1f860ee47d0831725515a361dc804b052a10fc85490532b925a347f78087264a0c6cadc4d5b906215646ad966f258e4f543de8841107e125c14a8447196a59a42d2864127ce012c1dc93ab2a3a0c5ca8394cd06b203fc6d18ce31d2a0bba9ead66f108220fc9638d5b10624f5441b9019021245ec3de85a50ab2444ca8386a32b954f566ad85a50b9641228fed1fd27c24f526add66f10820c5c6ad92c7256e20fa897cba1225d3ce63bf8f3899f3545ca08512fa25e516c5d6556797423c14883545ba1fa516cab34d5b9066356ca66c83f2cde21049638251024a0ee4a6650b5a3a24784adf550f939615ec4e44d5b906259bc42092c7106e172c4198643062e20fc223849725be1564ada506f824641baa99d2a12bcd4b668a38d28a58f20f4963966f10824b640d29533107e44fc8bd8e54aa674b64b378841258e069441f849b0116532c41e953309961a741138229096612fc1268831062e15646f68d5b2a1e21042ac8317044e084485a550f90764ad4a878cf9077a34ac6a891cb19ed42d6420849b034a022ca658833099642d422c96111be65a9c79e5611ac224e3c8a18dcb1a364c7a85ac1c52169356e6ad81f903f65512a99d2d92cde210496381a5093620f4a9988332cde210496c92c7034a126c18b90af28f6460aa99c841062e42bc8bd913eaafb4d0c7d6884ca58f4b6441f966f10824b1c41e8191227e45ec72a52c7a58e4b6441f8109106255f4419966f108254cc9da52c7a5b220fc08488312cde2104abe8833276a52142e5808b1082126c19483b11f264524a65959b228e0d841ae81090c861564b5a95b5258e549421c803f1cf250140fb8f22aafb2ac4512929f1372391c7f2883323f220f451c957d29fe3fa4a9392d904aa4b24605966f1082126c6328c39174220fc4188643062e156467a9489171a3c149c79539236e3bec8839619025652d499b91a0aa7326e40458841093626a45128a3904aa20cc8fc8ab127263904aee953899eb174c2d59048a9131564321869d0ea652246f990ab28a2172cb538255011633d48028dcb289e58c2b47c0a72d1d43664dc90d8a9134124a4485ad1c7d4b6696c8f992cde210441f883d227e45ec2429180a5b320dc41e8f990b961904a5b92d92b1644fa7ccd66f108220fc24b8f991ae2132ca7b4f999f3220dc4188d71106620fca99c3b12cde210424b83292c664e3c8a185cb10765ad4824952f1f863c5401f80452c2e4eb421c84452a4a54cc6e895db29563c047338dc7096206c40d780bd2c5a415c6fd4f99906620c441b85cb2cde210441f938f1ae20ec424b83292c66450ca4296b52a5e) (ReplayFast.packedGroup 6 0x48743499230a3ff2d4ca7391ff2b09377618b807706c60d0aa87d4f92a1d403632385a5266d538e5c68f0529c5391e53889b91c8e29e454789a9201a5084a738ddd28b2550c86f4f1d94e23c727fac2391d41358e3878fc69e3b554c78d500d9c8e29e44d48831151e5084a738e251f3940265d49008a297452c6e34d999b3257ec806520584a20294902550f937226a441893b12a1e3c727a1d0ef21ed548e2ac9522a63326e45388b3b168a2d6c792945b2ada3a24a8b89cb1392376c98c8f42a7831c149e052dd93724b72744cb3b168a2d6c7444d659aca358c2ab8ff4a1bb151c75c4d77a5ce01e438f8342aaf70e4c1c84e899d1255ea96ed59125b93a26a8b8e8921a94b7653889a91062530496e8d771bb643747da52dd94e2530496e8cbf27b251649338faaa75f4ebc8a8559194e226a487294f92b2220c272fc6fb26693c6e9ad8f1b1cbd543ea8796069bd72d4441e8d432a2e37ac86a51e9aa864352b48c9a921ca2a1453894f9106e2d4441896911c4a47a47a194c12b2356446b9919aac57304493055f3907619cc3e395f2ac03131c95a4d079862341aa5ed4bd109534069f790ab21814de618984cd26f13c268e393691bea37bc8948ba926923c22930cc1b2232307c61990eb1d923eee7dd90e89e13304499e8c1b2cd23c22931ca711a3a498ca7c96091cb140ae41c82390316093c9d3935520554a263888dbf1d8223a494451c5a38a4982a4acb51107a52547d55669983644626d6d20f0f8e28928fad4492b5a30c46f78d071df247d27cecf9b21bd45be38893349b433c44a108e512a865162786d1191e11466e5388e592c0e43527b3cb451742559c8978f051cd22ea491f93691ecd54c63ed93c0a20321042e892889c432e34aaa8e209dbf210438d8edea5132104388880920613d9ea24934920c152063de9480a0c330c46078c1f1a0d518e6e3941f28c538869268efb27f543867d18dcaa22f307c7648c33222d52a61288e649a0f341ca54529f82da446a82cc12504a23e8c82c511b84a2446a7fdc83d10763f9c5a88b3b106e3fec5428a25253e438472791031df6441c5e48a391ca63f94b3095271c66471c9b48df5222a439c76490e91f6630c495c934917522e54a96957f21ca53fa9fdcba11e0a4fea8efc8410efa4e0aaf0d58f1b294e0eb0685a910821fd4b0685a12bd546767e38f80a80f210440494069ee316846eb5407a80e2102b35c2512cd5501e3889406a21b4b9c2c887f522194fee88393fa9e6344249a4923f181e446460f8c331e614026a248c311f6644249a4923f181e471460f9008a7f3459c9fc8e84a4834904a1556a1a9f25a847b85351981647d2a30d17b2c193f6e41f810909323f6c69f9460a1fb43f49a8945a9b2b569ca4693519fce4d426c7cd8f1b294dfe9bf91be9e53306c41f8c31186630a461591fb183e101479453fba47e4fea81cc657207140d67e182512069497e22392a0a283156482485ad228149868739260a483490492f517f9c3a3b22798d33b1e61538e8839419247e471c88a936929c5395e2ac8da8a373441c8e3923f23713cc67988e56a19b30c47648f319f6638729fdd1c727f555565a8883d2206555494d53fba22a4da4873944924c33b2461891179f6643a277ccbbf1df147168e29116a67b47146114d079a0e445a87acbaf1785442e5d6910aa1c3438487a50f7a1c243da873cc6321cd43ae63190eaa1d3318c874533b98ca439a70ecc6521d136d639f8db50e813ae603c9026a047408c41c51f7a3ee3ae265eccbd1c394d2e9a5933b2679403e21d900ea097412c41a560bac1620eaad7c6932b5d44162e891049ce312f47384eed8aa63bb2953d2a71069448e8918838a65f4cbc41a4d6b9ad620e2a7ac2b329e94bd62aa92f499eb33d441c518f8e0e463aa05d40b1071438e8719260a13710b484d524fa49e4932871d42b21c53a769fe8e9ca097048c0828d28aa5b20ec59d952c9a9305c47414f57906614247ab4e6f906e04247374eb99a523ae49d68d489b2b36548255141a4b633d49824d5b807e3ae26f4c6571bd157de41895f71ab6450441f83cd27f60f2c9aa82511e620f2442085d70fea10fc8bd813b1d021564866871d0e3645fc8ce93830bfe578441b91df234157de6ad9141107e4fec41983cd07964d5441895f7107634f47ca9374abef356c8a0883f079221042eb95f7219a0c6c41983cd27f60f2c9aa82511e623ba471083bd284d57de1d88833107e0c4ca138e21a7f6356c8a0883f04a20f2442085d70fea45ec9f995e8a28345043fa85d7106215647108d5b27f604ec41f843f2bee20fc6ad9061228238847b393fb251244049c2842f19a60b04a3f9530a2031fd441885590b2220ec3e3850b22021d548cd919f0f0e3c346d0916eabef1df49f9916b2bee3f0c7ce8dad106d36866d093a0a2833d9caca93faa0c3356c83082bd27f63d9c1ca83132281418641d8831219620fc9fd8d5b20c210fcb3487f50bae388409d877d22d64fcc7e18fa320b159a69fd8f672b2938869fd8e2128fe356c9fd813b107e10fc7b39669106610bc21382c1057654c2b34c83b10621d546ad883f27f64184b3493ef1ab64fec7b38833107e3884944883110761d5473490612156509c9fd877d1a0159a6128813b107a59a4b004e219ece210441f93fb092e))) (q (q (ReplayFast.packedGroup 6 0x38349d6883f2156125c91694909c3320ec8c98693216e3b4c18b84851c32516c4188fbd20a620e411c84b30992049491d83b900963fd41288d5524d24c9c7068e831c6a372c959816f02d60a2436d8e312ba1414e70c883b216e464c418945b2402414c6dd88af1caa20fa829c3bd10763b4c7de86930f7651dc3d887ab0db6515441f804b062e125c14a922d284e4b7cb0b905322860d846e094db1ac2092c6ae8d56a32742dc76983171e0a2e8441d87bb1c3226a48768a711e8643bca2d8b3b1062132c2638839156230e47278e6b13720ec48c988351c32131c25884bd216e3b4ca2d88312c4a012c1d8831710761eec34594cf1f0220fc65a93ad0d92515424b829525be54fc820925f280a50548f092e727f2337ca8c80c126cd589685b945b107e0ec4aed8497052a5894a0a5193907a2d4441a8fe70d1644fca6791931f0247e4881969f147220fc60d8a251ca64eb43e79455092e48b4a1395f121ca29e493f8ff92c2e3c7478895432d5e50d4a968d95263255b454295672b5a43d45c6867320821b0435f95d89ff320ec54d8a9d1ff24824313910e9cd716b434b87aa9da745ec3be8e55107d42de41d945b106242dc41d87bb1c32132c26388391da620f43458e6b107e45ec3be8e549cd73e04b4f883b107a20e441885ad1cad42de72296471fea20d2769c4851da645ec3be90b7092e20fa769ced3107d38ae8938e2a9da720d44188e190996131c41c966d1da61a9c8544ed3a8b6576c65d901700960ecc2238ed3106e38642658839098e22a4242883b0f7620c43d5969f28aa16b492f8e6b0eaa0dfc2ac93050e920e2cafd8e0322da4ce470393031ba201e491295012c5e0d12b36c83b0f761a2cb36969f1b3e395a735c5ad28aa20ec3dd8673295e39ac82091e524f65576223804b273e497cb4091e12aba4832ab9cf052ae544267829108a37703d48dd4ed39a9e516a70cc83f1c32126441d87bb1da6516c18f91a721b64ef48f8883d106a34cc084945525b220fcb1b8ed3234e47c441e8831211620ea96cd2d92b3547c6a2d883f1a9e386641d8e19107a3f9c59d8837135243b453890ef1da620fc8d3877d2c6e47c4345913f1ca649fc7a190fb28b620d48fc8a7914722894872955321fe2d4478e94352b4e533c3e787bb1a665154b4f8c1b23264ef461c85e31062379c18f8485150a3f4c55896ad2a5a43f468b8ba1271e559c24b90731e0a0ec4b1996172286550c7d08d291f8637dc1f69415011a26e477795b31b8a56b482086730cde2e34ad190f49a2f16b42f1883b1bce1df43dd91351a2e3aec94b8e070fda4c842a3910f1e263adc42690271c7a1d9c2b28d770e62378270cd1f12c6e3b4c41f91a70efa20ec3dd88311c321a2c69994cf2d3e1b6c36490410cd64a5c70387551f09386641896371da620fc8f8945b234e20d4aed883b277a1df424287bb1fa632ec34994672d3e38642d6883b1976405c3498755009620dc8d385e30efa1eec4048d171d761fb4aea91e11ba201d47fe8e072a020234335909f214a46ac33d9238abab20dc404883b1976405c349875500960ecc2f18de70f7615649cf8ea726421d2493d876b259a575485d90412006151c75c866f0a0e429491c95009c3338646b951f1907e0f248395239a47247c283ed07d106943d65ca8ba921ea565c6fa8def1df24eba769c83b106258dc41f87bb062e125c8bb8ed31c4b125c2ac8693062e1d54797945d1c0e436c9864da1937229c44d488311b423c447129420a0f720ec3af877f0f023724a19907aa0fb05b4021907cac6f516c41c82392c6e3c5aa2dce4928b63c1c41d88311066142c41c84cb096612fc26487551f561a4c790883f19d2155c2a98f65248d33a634988310eaa20e428592b30e82596c1de831b1caa125c8bd952b28c2491c9d686c11bfa20d46e88d9719d220f47a79099052a012477a835920a63a7c1b082452655516e41f8f07090a0c5c8164f2596763c94a2d8e59241e47fa783c833107620c47838dbb1ad64ea2783ce491e0d437e5388a23150a437c41b88331be255b2783cf071072352e3be88351066094441880ad1a9620ec3e086932b5248c4b3c4f07906220cc9d4883f079241ca6b5c4cb107234ec2d28e970d221a5c6b58f06a7531df441d850b0eaa4ea43498f2128ba3f1a9d8cef50c8e3c5a73ad5db1ce9582641c9355243d3f06ab68d429aeb17b438c9036a1c726a48714ebd8eaa3af2871d0e324ce29c4511942b14f220cc7888d751f81408621f84c1093a40826bacd7523f94f869f08d752c124ec4b42ca23135220c4b428f9c9f8329c44d48a23285629e4419883121c63f0478856a1a40a20ec8f08447052a1d54adf9002a9df50945424e259c4a3942abdc3a92af5356e0b68d5aa82f505c68353e1944626a48728a71285629e454788331372543c69893e123fa53bc66396a12761543e8728a71285629e4547950ea847508c7fa4e259c4a53aaa0bd417183d466e97390409ae7576ca9f8dc6ac0f32ec8ee8ff49bf320f414882b11bf145467dc92249f5720ec34987c1199d3fd67fa88389c3320f4223804905923862a8dc4a10316093408481f12a35580eb01883c9c9320c441986472b51438e5388a23285629e441990e31c92508493a8a711e225084b0491fc9f6b545ca0b4f718f823dc49d455859072) (ReplayFast.packedGroup 6 0x3d0c727929b291a559c5d095531792519ca2a87bb2a8230e441c883f18360ee46a78ff52be24a7c9978a851c1a544c68994a329f24acc18d8f250db6509c8e391ff280d50de41e952d2c1644bc41f8c1b26d257c494f8df5276648d4a0891c4a80f547c9b49411280d4f1e41d945b10821a4c41a946728aa20e411c82512501466e1ae82ff233643caa03cdf5238b4ae48e24e0f9082383ca0351e9937234c48f45015a02a20d2880c6890dda333a913c77d244d4be641d8755200641047a2850125ce3aa490b8dd31b8e406c97c52d784a24b5a6e6c8311076516c6e69101107a210489a871124b6155c2a993c7286d4406a2d8dcd106220ec41c8841106a47043fa9101106e38dc41f4dcd907e20c441d88390eaa516c6e691ad107a434c2508839106a09348e094f324a6451cb16902aa9e71a244208835107247043aa9541275a49548a3808b1a0238347fa50d39066193c2858ebf208d46b641a8831238238da913c8411d02411491355a1863256826e6d45b108220dc2e88831107620e441a91c10eaa1fd460586930f761df4726922f27e6411438e8e392cc233146aa940f215638347fa5661906a47e47828ba115662cec8768a3924823f9487b8e4f2cc2549c94d883727662e3477d910710821fd42e88c1b0efa41149f9883b0d2620c43aa883918724e0c51290e529fe55fc9b591c722223734b4088389b9b20f4a96960b172a480ca24966921ce3b248748fb318624a7c91a51c1827a0494932536190724d848e0519f907e0a5422390769b3b36bc6ce919f1b9938e64198e390cd63c829bdc83b0f761ffc41d875f0ce64dec8d690d329e641042808db32b0d516ea2d883b106252e441e8f012ad21d543448eab2a6257dc41a5531907e55a4a5c883d10763c0441895311c1255a4a5c883d10761a2478088310eaa3aac24b8839106a4a7c1288125062e517c6ed940f1fea3834855545f90761a24a2f8d93275a4e3c6ec90e0aa6320cca9888351b761a2424b883904a204ec98b831b090a3db2a98c83b0d1254c47d593971ee21b04984556990623c04a5c883d2ad220eca2d8835211657daae6d5f70bae154438c931523620234ae64e9b906a422cafb4d91906254a4a578d90a0132e54ab9936917423c14804556990763c0441a88390f7652e441e868b0efa48c4b494f01907652e441e945b10623c04ab490c52bee20d2ab4d56909963a6c780883b297220f4a2d8831106a3bcc8d3ccf51cad3bce32185550b5a367c6c39024ad3f1e04b4f5569863e55a4779883eaad320c478094b9107a20ec3458e9b0f7620fcab4917b1cd65a7c72b4e9b9e02516cafb8834a47b20c4419864f1076142c3aa8ebf0a8a48f474d4f01a8b620ec41887551e0220cc327850b1d7e411a94fc125253d3c0641a8839107e125c78095db1fea0f449aa520397423c1490155878ce61ffc2c5858f2b0e3732a8ace0d2a293a6e41d883327ae142c3e08e9a9b4720cc7e38da2a97352e4a2d88311076469c3aa869328ba411c9538e7b1c1152e673d92a710721324a5c8839083e5652a5cc83110761d54a2d94b9254e39ec41c84c9106a04ec90291c304a23c5c05492b1246d52e641990470c9e142c75f4e7ba8b620c48d3883b106a3914afb51a7a34e4a9c263945b106220d473d94b90ab2175c7ef8e37107d39ee95391a7063e131c73d883ea34f4a9ca2d883b234e20dc2e884c7106220d4a5c85592bee45949c695f70c86571499b538d906a1c44056825124b64faa790c8331f8e49928d3d2a7098e469c41f52a7907620c495388330a16516c32787551d7e411e41d88330a16193c8238f211f8d3afe418853b1d7d54c63499530a54f20fc9538839271a0c5c24b9681906a012c1288f7525bd4e3641a92a71072516c418883b271a49940929680a4cb4994419538d906a20ec418938d26fe4a9c41c813d2d254dfeb239514a6934da46fa9348a4b3451492c538da54e20e409e945b107620c441b96930eaa1a4c989965b0aae3d94b40883327ae4e349bf5681a54e20c4b49883b2c8e3fd2953d45b254e57dc41a52a7a54e20ec692945b254e57162d288330b5a16ac75d877d0fea36ac41b8d4f107d59b641d8e45088e39c402583b328aa0c7c8689095020a3f0cb368f152c8a32ec80b8e650196031cb0b828b2bf65714b4091e11aa6351c67393fd06854a9e41d945b254e3f4c41a52a7a19620c27e9cfd300960954953883e9fa7516c41b85cb106220ec7228fd3107e469cb36877f0f0254ec94b85ad1b513f4e418945b1076432c7228837106a1eec7e985cb063e4124b5a8693262616b47038f650cd64b3c41f904124f6576caae5349a6924ae488c933b1d9238747d98c0b1e514bc6345950924024bc436085ab294141ee1d7883b0ebe41ec41f8dd1092e0a541a788352b6232d422390b4a19b4cec60594492199516e41d945b106242dc18b8ed30eaa1a4c41a923b107e20c48c9883b24020ef42ac8693216e20d470c883d13722d4459d89a921da29c47a190ef1472490493f90fb1fce440c53c945b23f22f2476983171e0a2e843dd8497245e389491694272be2395486d9143241e54ac6058c3928ee1eac9858a2528aa306c5c690e52c2e50746948efb2aa63c7466095432d5e2ac41ef91071b4238cc7448a852a9630a48f5523b907238247fa81252476)) (q (ReplayFast.packedGroup 6 0x169479c4e2baae64da460d91271c564ae47828c0b1e613ce679c95eca523516ca2888390332062c420883710121c449484fbb90823eec81b529190821df481b53f1a7e2477294ec6931082422c94e883d107e4a446a78836a52320d442085d70c860ecc0259291108220d479388090bae190c8c68d7524e2381c81a96752392402c04693ad19f637dc0ee90a7249617cc6c38d9f0bee417cacc5291a5221e2c3c493151b92381c6cf8d870c753c9e2eb864310664f5c2d287c11e4e59d494b91e722d61c6468c51e78bae20cc9eb916b2866361c8f3545ba8b6210468993b1107620c494a877d0f7639ac3aa85592a821a4c7248835275a5a7c6e18ea90e924a6476388311076516c68993b110821df43dd8e6b1c921a4cb4f92990ab21d5475487491b863494a2a9541275a20d436d831300965a3c8c89605107e559492f905d20fa50128c8c04b275a1df441b90d7232252cc70192cd22d13b1e41e91990eca1b4c41f92cd234249bc7638f9f1d86416499052999082422c7f1883d106e353c41f5441a6d237d4605933ca18f20d4092825100960ebc14a90c72cca3dd431794409d2f20cc2c48e969acb21043fa85d70eaa1c446b292991da240c43958eeca38b2e5c5d0936b238e4712a18c83504aa1284af451c5ab2637bc8938df523894ec641a8d13276257dca2d8831108220ec845883d107e175cafc8e371fc620da9d8c835107e10fc4188d130ab2516c420883b0eaa4ec42f18fe32bf250c471e883d0d1232dc41d8e3d107a3f9c5a88b3b21da20d451c92411fca43dc538927f21f6440ca1893b1272a2ac4a9394352b4e344ca2d8fe3107e40841d891f9174220c442085e32bf229e421f8c1b1e0a0c4c84d93a7284e441c7bd8a85151e302c689945b1fc63c14558883b107a1a245d088310ab21d543dd93b3201a48245c68a25284238cca9689b9238e2e54ac891111752480c8fa4cb79e5e590c7748e291e5a0c6c6628f35877a509c3b285e3252a1df4a568e071a0a1f3471a93f30fda3cd465b86551fd5386e5588e469c7b20ec418875528b6210468985591c7a3cbc41a883f2762178cafc943100960ee47f18e1b107620c43aa945b1082344c2ac8e3d1e5e1a247748f2d0db652b270dce1b0d4e3cb46628835087e3414211841f08223a148ba95a11f91369e6d3883aa95b1df4a564e3d907e20c441a8d1328b64ec4a18804b07723f8c1638f192d1e5a2e84d883b106a5a2c344843f052a0b1cadf831320421d543dd93b31c7a400c6a692e71e8a44c475581052b8150c67248d12a76320d48d0883ea5273be499e5395815a094411c9394a74f5a3c84d83b10626509c25093a701164a4c7c993b1286248b4a539017230a522c6e58f3d020203d40f582491bf6060c1fe90709ef730a47bd951f1f4205b41258d291bf60f941f190bea5b74b6c6b79262a26320d40948295087a44c49c58491217d4a563f787c525294cf6607933d2cd2439c60d9116a37703f48dd54cb81161284a6553b1a74e3d3489d53e194e226e451c93e11069344ea2d8841107620c468988330eaa3e249d88daf28b64ec4b588dcd1a262acc41c84cd096e130c4408bc9220226e4a154dafaa824ea469286930efa3eac41a838b107e16847b895570e921b04854542b906220cc41e95f31e0a2e848768a7121de288ca15927f2a4e2e3471991c716762d44a1a8f431c9e4a6c41d8fe72b4e441c9b48df51f2a1d5428587c70d1236bc41a8f8914724394871952d282220fcaf89685011610fc25092552bca459c6808d4b28c55a169078a852d0a3964ad68def2252304499e92609a97374caab510190724ec44188d13106620fc902c83500960ee4221888110761f1c14a966b240a406cae4910105dd4ec668988331072516c42088312762352c9d44ccf90761a2466786c525694ec64188d1310663e2441c945b108220d49c4813b25ae4ec46d151c59df247126d1c83b10621a4ca2e8da2ad6320c468988331f1220ec3aa87c71072516c42087112d6220f47328d132d62516c4208711106220cc7c4883b107236b42668d65251220dc41e88350886012c1dc903d20293996aa093a90d261df49d688352462491c9348251009659e42a980ad07660e2c3a48e651b3244aa6d6c839106220ec41a938902764b5c349883110761d54b2d4f8990761f1c3358f889f7723a48184eab863a485ab58c8311076516c4208d1310665ac4755938910695ac689a86890efa5ac42a992469d5720ec344945b108220c43aa8eaaa1d744646088c1f186643ac7dd8ec89c8f20ec4188a8f1c8e36b4a104d139062344c41e883b278e5234a2d8841106a3af441c94230eaa1a247fa8e0d047204c478b90ab0152029418d883f087e509c9ba917526aa04c421194032839344e41a93c7291a20e40988831107608e4a2d88410d261eec1dc8f171fea012c21180a51a2620fc97cc31b10764be470d86ed1e3135366a6919aa91b20e49e381310472133478b5061a572302c83053c7906220ec3aa8ab3167643b46e68a711e86393c877883928b6210461c8693106a28e48fc924124fe29e4a93929b278e2f249d48a2521ca5ab45a29413291a559cb238ff4aacf2e84ab394371b9a2acc41d945b10821a4c41a91f914e243b451c924114f220c49e393a9144a4394b5690ef24fe549c59d8b452826) (ReplayFast.packedGroup 6 0x44f294ac83b252a15643aa94512be24c843f987051076474477e922aa08320e40cc818b276620da723c83b242e20f4344883510621d54948945b28a2391c2ac92952082550470b87bb0efa392473593ad0f9a1f3c41f85ab2c963aa43a48e8b2be21d94990884d1d8642c2745d45103324164ab28fbaa08320fc4189217107a391c41d87bb2082516c94888351c923a2c90791f90d1215643aa90ab1e0a2e845c68fe716a22cec8768a711e8643bc51c924124fe43ec8818efb220e29e4a2895f927de10fc662942728622a14547935b1c66471c70d86890ab21d5485593ef284e331421f8e8b0efa5144afc8221032a088c0cb8215201e5074af4926f09221c6c38e94ad0f9e3cd4774909b2276404cabd8f53285a3c541f58045274a477270dcab11c364034a968a25172a43949018ba929f237d472c95ad1bde3be4b2186890ab21d5485593ef284e331421f877d2bf2426c8108f7b2042509c662843f1ba21c748ca95e9280a551c430901f20964b046e3928d22764bdc7658eae9ef73dec682941b18364182b21cf2d2c863cd477450418ab220ec34487550e364b3433590410e913a2eaf8883e9c8f4a447828b8d1076485c41e868910621d54b058fe7106a2d445d090ed14e23d0c877945b167620e455981990316393c41b8a8522063bec8838e4718721eec51c883f1836483c9208e8b14f2549c54794212a5a3dc44198a2523f24a7c872923529f258748e24f718efa20ecaa086890eaa3e248df8f711f56154c3608748a0831af48204e47907e485c41a843f25222e849c48bc928b620e40c58a8514e243b451c924114f220dc559883d107620c4723952d171a2e5478290ef24fe549c71991c71fce2d447a18b3b1c9e440c77d910726d237d44dc943502761a243aa960b0efa3cb49be8d55246a302c60d8f66a6fb20ec3dd945b1072062c41b883d0d1220c43aa94511066142c7c4948126fa3f1c76d94292be637248ea8f9aa42f20c441d875528b6514441a92170e0a19ccb3d8835242e20c4a2d90c71d2e1564382883b0eaa3fbc221804b077219cca2887bb24ae58f4a3995d31e8a06740cf828f2b81431e90b8831218e20cab3dd5410f7651ccb3d8199033e20e476c95229d2f20e4704818b276620da863c83b0eaa142cb1e5217906220ec3aa929128b6514490b8559218e3a5c94892171062516c84b88331e323cba74bd5411d2e34943dd86930efa39ac9d685ab28aa3aa4b2587490db620fc189883500960ee414a92a1232a5414a07905d20f93cbe41d87550ab23cbc41a94512bf2110c02583b90d261df49008f2d1c0e52fc93686db1d9e4b8c81e91471a1a20fcad08f609e33425c418945b252220cc41a94512bf220fc41d86930f76426c1638313106a110c02583b90eaa514414a9021198a3c64adf95d31a9a400c973866b22623d147558d0d2b823744ad08d051d09425e4189217106a516ca2895f90886431c2ac804b077220ec3aa850b0c8e3e249618fa7212e43446e8871d1a1a406c6a08d0b0d12369c3628748a18f485c948945b28a220ec41890c728b6485c0cb821d032a20ec418901b0f764be4a2d8197032a406c7419291031620dc0cc968b10614be641a804b077220ec3498fcb25f220fa863cd250f761df47248e6b0b56592c18990c7107d5a2e41f883500960ee4b458f189d07392490bc83500964a441dc8f05171a2cec8768a711e8643bc51c924124fe43ec53c8ba128b620ec4188839156606640c58195032e0944a938837150a4a6c5478efb220e485c61c95410f761a4c3be93ad24623a0c934935f106628948fc8d5502d6451c87296ad29f22d149b591c72b0a3b149d6883b0eaa0c4c8f0837f0972131487992e72b8e59ec8208dcb2a164bea762cbc91d8a20ec3dd87551676483c72c956f1872210441d8ee528821b248e894109d8b47fca089440ab0b4a447828ba121da29c487788351472490493f8ab32a4e2cec5c68a791062516c41c8195032e485c9af8a2521ca20cc8fc96ad26d6062c54294f904a21df441d86930f7648c4aa08c391e8643ec94d8efb220e2a3c41b87551dba56147068bc91d8a1b6c99991ff172a4b74784535f9076550402593a91f564784364935f107d485e41a945b107209440cb819500960ee4418813b20363b3c90b88351072516c0ca883b10621f1c6679205107d333e9c4844300960ee490f96091c1a333c81e52179066485c10f92e1043e065c0ca901b088620ec3aa86892576450c14495c705de1bb410f8197032a406c41d87bb083a400c7f093f0a5c34aec97052178886012c1dc883b0eaa58243dd8315051e574c9739217107d45fe99d8fb322fd4d469a88c32acbf47e4b2f54439742510aaf9cc1b28b620e40c5819915664a445d089a9106220cc86f95f32b5a2e34a088f051bde4ae489490eaa52320fc9488e4910761a4c4188e450f7620d43aa945b1e7222240ce819f197620c441d92910ab2496c3878713231220c4948883b1c8a422ca4c4cbb907a47842238cbb0766012ca8690171f724894afd8ea720fe5294b0b8f451fe6589c7718f7d04964b9c6c6831706fe50226c6c83b1c8a067465d9017107a111c738819f23c2222418f957b26ae0e5c03b884b06f20d0a8c4ce0710761a4c3dd87551abe46246c64f3990823f8c84588371a9e20f274bc8331d2e)))) (q (q (q (ReplayFast.packedGroup 6 0x20daa6bc83929ae062ca2d54d7906e4ecca2d88390316535c7b894d72cc13dc64198d91107a20c47b88840a9af364441d883d252220e4a6b84cd108220c434487551e5a411c41f92911072535c418945b0436084c7d288410fea20fc41a8839036e06d441d8755043e5144211877d27e64114b16834323ba4b9c022921b1dc5535ea6b9291247a20d441c812510764a44418945b28a2535c90e93c0a9af364441e88411062535c8b794d71b2220c47198b8d10724a44a2d818b106a20ec420883d0d12517461c8f051742306c41f8755156620e49d4960b208e4a7c8fc92351ff538ce41f884110724a44a2d883504a204ec719945b1072364441e8841107620c4b0d91031bb64a4441b8613106a20fc21f813b04a21a243aa94510c9e16343fa85f5036e0654b0487c7234a0c546bb8fa51d0a37040bf91969c6720cc7d2883928a21fd43be93f3032a58b4b04561b906a20fc0d081a32bca586c6e351039e0a2e845c6883b1b2220f47f38b5115662cec4d490ed106a28e49208fe521ee393c8818efb220e306c41f883129ae26e45e48837150a5a74a938e33238e4da46fa95b3106220ec3aa850b2522193c6c88835107a1a243e08d9d1c1a487aad9c833144a33148fc8fed2b663904ad6952d2992510c95c962a9c1f210438893131c1e155c92d54d7906a4a4441888391076470490e4d919b22535c91e92909b233644a2d8d65106220ec8d98e492522535ca9494af1eca1a4c9bd4d65832220da6c8d4d71c922104948883b2366364441b8d4f107d392694891b32bee20d29e0d3c1108146ce8d98d4f107d4f067468693278146ce41b883929ae516c0cc93b2a9af4a4441d883129ae432c8d98d4f107d46cea6b91b3106d535ea2d88390316535ca2d8839111a2104948883b106239243aa86931e5a411c6b294d728b620e444696609c9320d402594d728b620e410d821f042620ec41883b31c9220cc28587c1107e4cbc223966b29523bdc6758cd51b9657ec34596a09c93535c6b2945b10722234b3054d7906a20c4a6b929128b6514472496b5236620dc71b883ea36720c46b29291106a46cca2d94511c924124afb93130ab220ec2d68643253a3d94b36883ea36720c441d8d65252220d4afb8e451c924a74a2d94512d6a088410a81a5236620dc41a95f7262620ec3498e450f765a7caa793ad2c8a52a402583b324d2372cafd8e571ace4622a6bd45b107206644208d65252220ec41894d7106649949d488351bfa4872a6bc84125221fd46b2877d10761eec41c945b28a220c43aa869329ae55049868e81106a5154ab290452cc2435c44592ed2352545471a8f732b755986a2d94512522535c6059661107d359641892911aca391ca2d883b1eae20e432194511c8a156484a82c7063e0ecc7e19049261e16b48d388351cfe342c9f5844319da0e048688d0d2c4e34b424294089eaf20e4afb88349d0f38342ac8e869acb516c0cc8e47907e20d4418883b2522391c6b28839238221043fa945b28a238dc1288837246e3d5c41d88351aca20e48e08251246e38dca28883710821fd41dc8295228e489a7abc8330a161f1c2c8864f232e3d5c9bb8f7f0cde37fc9a651c797423c148e34d659aca57da723d2911c8e33f494895f71069391e41f88391c8e20c4948945b10761d5442087f528a21df4817871d208e4fcc21e90591069391e948945b28a2535a948d45b28a220ec41892910eaa391c4208191033206740cf883710721564afc86731f22526441f4f918f761a4c724969f1f223ccc9908e3f29864bac1de907b107a1ba4360883f2aea553c8c7853d011a567a83dc83910761a4c33987bb1f221564b4f92eb062e41ec41c883b0d2619cc3dd8f910ab25a7c97591e129863ccc36288350eaa58f47a287ab1f7a51549cf93ff2899526641a94991c8e2104a2d819d2522580aa4cce47108220c4a2d819910725264afc883b0ce61d543dd91d11f224bc2a4cce47293220faafcd0ed14e23d0c59d945b1c8e21040cc8ab11c9e20c441c855903222a1441b9291174243bc5c68f052bf230e4724900d106a28e47298a25272647e453c927f2ab64394a7c8a8f25364dac77d910b238e483c8ff8b95240637d499692911e0a2e84a2d8e47108220c40cc88390ab257e40c88837201a4e4c59d8b8d21da29c48778e5324fe556c9b591c71e862ac4727929b1df6442c51c8a2521ca2a14724883523f253e4907819f033a20fc41e91e121514cb65e4932ca41f2cec4208199107215640c88837201a4e4c5a2883b0f7630e47828b8d15622e849078c1b1cb255bc5ca9203175237d49a894111df22f246f795ad108220ec41f8497106a1a4c3dd8317033e06744448755052a111c1d791e12c46400c232838f06fe4f4c83a95512876574c973936522a1400e420883b107e125c41a87bb22ee3b843d587b1228a515436490031e8a4ffa9a8d2b922324d448bf55f9906a20fcafc945b1c8e21040cf819d2b9157e641f883128b65144afc8e471082066441d868925220c5c41c8559111210fc8569499092e580425784bb1f960ef49c794271d6620ccaa38833033e067441d87bb0846103cb0b90b919963e347d68dc69d6720c4a2d8e471082066441c855928a220ec7598f891b2e3e9a723ce4728b6410441f945b242e20d47238705106220f494a94510332) (ReplayFast.packedGroup 6 0x4eac917923104a220c46c89083270a582420e8d31150a3e5479b8df718364e245e48ab3135243b441a8a3924823f947468a7124fe549c420883f2c3e2e3492691c726d2512451189b91e0a2e8487895551df6441c91f8b51107236446ec926724ea546c6a19411181e58ac60f8d07288537de5e48ab321da28e49208fe514e249fca93961f171a49348e39369098612dcb2689b91e0a2e8487895551df6441c91f8b511bee3efc01f8f629bef4e245e48ab321da20d451c92411fca3a34538927f2a4e210441f961f171a49348e393691b2220e47ca93851062420c9d587bd0efa48c49179609083a3cdc1288d31098612dcb2689b91e0a2e8487895551df6441c91f8b512be24d546e38ded1b9e01147098df71f7e4aec74c871b0e3a3aa47608fc71e154e5e61c8f81272e46642d087cf1bae523c98487ed0fde1d943698f031e1e39447888cf9167a517496692469d5b20d441f80ff2bc63ab2683cd071a3a52527dfcc1b28923a345598a39106a2e846c889a91b96547c1408d071f7e307c86f9347181d3cde69e958d820a0654ac64d3da6aa34f46e34fbf907e0a344e589c901ba037c7df8f3720f2124418394e0ac1320e47ca883504a220fcb04921f263a0f34082819522e63d8c05d8ead255a336481480bf1d0a06e40e381c9216634046e592151a8a4a92b0fc8391f2a20d41288d91052a111c1dc804b0efa1ef49d59231265e59ac74a82ef1cc64aecb0f831526a94e2641a883f2be23644841884127121df43de8f811bfa16842d4927910723a3441a8251015a3b7426284b91b2221049c4877d18720ec441f9083156626a48768a3924823f94538927f2a4e43c453c8ba1171a3c149ab839506263e54a13869d16a255549a9922f1df65074905964d220e288c860915d21ca022c7888a85249a53e48e391112aee00fc05e94591372272472c94951a862e5cac98def224e4a4aabbc8351c263e3c0828dcb24e655da93cd2791ed1546e5118a71147220d486a90df2a3647f2af0c83d16a257829aec5a926b93a3674694511082174441f91a1106934c641a883f09420424a8d9210a9ff53fc5258a4d1a6244b49a0920b1d1e01dc0bd848909160714a5e56819e7a532a746c8410efa3a34b40549fa93e37aab40c8412d0250148b193d710821df441a9163106620e441f8cc5087e4a7c4208d910fea4fcc8228de3245a503c1d69654a7af1df461c90ed106a28e49208fe521ee2acc9eb8b3d1c9e20cc8fc8a2521ca53fc7f49527107e20e494f8bc91b22420c42087f527e641149168edf181633e281dd4f11d1d3b7e55988392afe53c4a8d8dca99f33c145d08b8d25363bec8838b51183620fc5a2936b1c422d6c8e38c29185647eca2084051f1633e2b2ac833024a08e474784890916073cb2a5163a7ae458c41c51df820a4d546f651639082364488688310c9e20d441f93ab21061fd43be916323be1ef42c88edf207636c4988871d1dce4e04a408db90cf21f3c88e95212b7a36449c2883502761fd482293f31062094494f8fa5198a4f04a07921521563834aab8d3d1ba64e1aa02c835107220fc6c88841280a20d441f8d9110724de4841869d23bd5016419929f0fea1df49f994f128095a0641c883f1062509441b88410fea1df48b18edf27e6411438e96811066193c2c895bdab7a4f3a9abc3b9106a012c41f8447052a09441ca8313015a0acca7a9357284e0bbc25c84c52bce03fc8368d2102e6467c248925cac9b593441a54d5a9aa0bba9e0c7f5208a43ca9ebc835107e21049eb94510ba246826f6cded10693afe418864f0a161d5475f53d790821df48b1831b107e1fd49f987bb106a4f5c41e868b245e20c441c91c1156626a48768a3924823f9487b8d91278221043be93d7107a1a2ca19938327ae20f441a883f107221043fa877d27e61eec345922f20b14e0e9c18832a7832f249e0945d0eaa3b7c4dc8f2104a23e84916961723f23e8ca07926701020d8c1de90ab1ca20d4c85e94452aae53fc2c58fe92a4e3854720858b0efa20d432785a12c263a42720ca251c8221043be87bb107a1a2c60d883f18161e443549089210e33846fb83e5239e30a43d18c391c4150ce41c93791b214f5e41c8835107e21046c88831052a111c9eb9451119e176c2ee85d1286620dc2508109049a406482a8fa920ee48648bd91c119a2022471c907d08064dd492293a128ce1aac356866b0bde17c46c19098a7af20e4420877d22c60c6c41f87f527e620c49eb9681107d4f5e41993d724ca16a4af550398ede40e26c8c83b1b2220f4a2d90cb2116069470794d7252251448a08830a11720c4a6b883b1082383c6c8908b1079432ea6b90cb1b2220f47b8945b252220dc4188e0f262646246b3883b0332469a865d4d7106220ec6c8883d1c1e3dc486584c72189432e41d92911062535c865883129ae156441f8f7110624a44a6b945b1b22383c74d8199106a20f441d86431b161a2c18b883728a23914ab1927726f63f0c41a843f1f4239c41e481b7036206bc0da819d033e462c770909b19a6123421593c9274a585cb448d272d560e4cb434e9b906220ec6c8883d29ae3a6c9484f719062383ca6b8d91107a20ec84588409c1f535c94895f71069535e41c945b0332535ab2fc8351472597aa6bc83928b6062ca6b9291106220ec6c8883d1c1e)) (q (ReplayFast.packedGroup 6 0x1df49b19133106e40cca0588330f7a555c41c883f0fe61bfc914843f19ad555e7c085a12aad53966c882b31d4221043f98e8d0dfe20e441f8f690efa48a441b903307664f2c1278f3f29ca4c8c41c54e5906a353c71b94e5106604f47ec4cd79072133441b883f106a335c12681091e824d8469f55578ea61da434e95570e914d76419864f26b94c8e41a810926453a8641f8d91106a420c4188ea1108245bc746511b906a05fc88d4ea19d42487441f88390316468441a521d907202b4750818b106a48749bc88330f7a093c420877d1d1a20fc6c88fbb107a3e046fe85a90b4250fca008ebb047613147268dbf1ebe19f434d9249245e3f5290ecea1281620d2750c8371d424de441987bd1d1a21043be8839107e364441a82511f7620f47c08dfd0b52168490e8ebb097213147268dbf1ebe19f434d9249245e3f56b268fd49f7720e441a884110121df43888e4d1f763d7c2f4908305661c4441a94f5009609443de877d072a3e048ce8dfd226a19f49978f152492339482d4ea19d1a21044049379107e364441c823910821df40568395106a4a7c0928ea1290a5364a2891dd2c0e12e42628fbb27764b546ea827d0e320d241a0940903664674a788d7f263d46763de919ca6f336449bc88389d1b3a3441a883f276657c2746c8311d1a4d4c2ac8bc91b2221044dc8f05171a20d4afb883f2be2178c84189a921da28e49208fe514e249fc53c90f717421df49d59043258620cc51291f921ca3c7487c93851872370c8cc8b3d25363bec8838f111062210474688352bee4d4c2ac8d91270a370c59e8c39135243b451c92411fca29c493f90f714f24b0c51290e5106647e478e90f9179226e441f908328fe094460593fb24ce0204b298e2319f14fee6c8883f106a4b0c74695f7181620cc94f94f1171a43b451c92411fca29c493f90f714f2289487291f91e3a43e4418884126a615649c28dc3167a4a6c77d8c39179257c460d951f27b24feca0c936b286a543ca778b509e232ac49908f111b6a2d149b59629238e5104a088cbf28b23edc5429425293d3ede4dc8a711b2226a4ac88fb721b132fe65f91e920214e164d490ed106a28e49208fe51d1a57dc538927f21ee29e49618a2521ca20cc8fc8f1d21f24d4c41f93ab106215645e48d9113723c145c690831742306c9c28f79198a3a14ac68ab11e2246dc77d910722ca331c9339275010255b46808b470eaa5a0c59e91c71f6e4da4b548df528224ae4b1594432a962a14af28f5ca2cb3c145d08b8d21da20d451c92411fca3a34afb8a7124fe29e49618a2521ca20cc8fc8f1d21ee43e46c8883f2b1a2ac478891b71df6441c42088312be2178c9a9855926423de48b2843f27562f244dc90831836547cb0b8c0b051a48fc916831b28ca42847e59415167a022c5a2936b150a471cac893691f6e5124b549416a45b20c4821877d2c5248b43da87cd24de514c3d94f5d9eba5a02ac6d3851f2a5632961c83110824d4c41a8e8d208620fc9d5877d0ab23644af885e321064d148ac92c32ce6455ca3f8f9522ca19543e68ded1f1e3a146da96291b963a3c04090c91a021d347614db590820c6c9dd8db51d8558a641885591b2248b4b148cdb242a1fb49284f8f906a20fc21f8ead1f1e01149ba558dab1a34f29a9cc0b21da20d451c92411fca3a34afb8a7124fe3644420883f06260ec4a13839526a64e245589527171a29e490588312be2528c51290e51e22178c419906d249a471c5a89609228644546c888411d1a20c441a95f7107e57c42f185592642410c9d58f0517422e344d490ed147249047f28a7124fe2ac4a9390f1236e3bec883911118721df48418c1b197e00fc8f48d43172a2ea4901933d28923be488c8def21ce53047648b3d21d234943dd8755277a39ac7d9812b0b5630c49608ea92686390a88acf0517422e348768835147249047f28e8d2bee29c493f8d91108220fc18983b1284e0e549a993891562549c8788a79241620c4af894a3144a439478891b71df6441c2f1883320da49348e3911116a2582461c94851372306ca8f8dcb222a439c76490e91f6630c4a249203172a350cac88a85094209540458f931eba5772836c83522860ec46c88831052a111c02582b32bce03fc92f906d26373f0c98d5609906620d46628f791b95528e2ac900ca71320d4841937922b220cca78929f1b95370e3be8d250f761a4c3aa8e6b0b56370aac6c3cd2b193a36605883f1d1a20d49d995f09d1b2acc8768835147249047f28e8d14e249fca9390f114f24e2441991f9144a439478891b71b2220e4a78883f253e528c09282511742306c5c68f951d0a3bec883960918724a045e489b91c42012cb358cb32c6a5994a0f92fd07d658b2710cb8d174236444d4883116a2493471091c723f651047f68fc1282158d641a81252cd64d54b1a5281907208e40928251290a4a041ca915d23b958266c8883f106a20e47ca8125210620c421f93852756582420e8f36a71320d441f95f1276626e4420883f1d1a4e24b0f8bc91b2220d48418ab3135243b451c92411fca29c493f952721e229e4418877d0f7a4eac9cb8e8d0f7a20fc420877d106a4eac917883924623e54af882511b22420c8768a39248229c453c8831270a582420e8d31150a2a3c79b8ead27c220e474687bd107e21043be88352712) (ReplayFast.packedGroup 6 0x20fc6c888351b923e04841883329ca20fc41883171a2a4cd434e870f1f8e585441b88331062539468a93350e1e3f1c34e87bd268a22342648ed30f55585624281912bfa5854a304f819b9220cc41a94e5107e364441884c7096212f426588390b4a191c7c0883d088e012c1d982b30ab23c7c80694bb204a577cb3b4f81907216943de8f81292e45ec98388369b9320d441f8d912106372441a963b29ca121460d883f1b2220c418b8e5f1a2a4cd434e870f1af655342238d4f150a58d441c9345207239142ac8e071ef20ad425d84af081e1094b2d9215255e585c03b9023257a4bbc7e18373273a48da81ccc3914e220d44d490ed1472490453c8a8f10624cd43878e5f171a1a7468a8bc923f243bc93f883915624d1472285592072381c6af90f12a4e368451289b9167a596c90393370f9a4a6c9b59591168a1d3431f856926023bec884949325a6272c5ca954b2ae55536b1d8dc929ca20c472f869d062e20d4242883f1b225534264840f084a3824662934522be156495f965aaa9b2d44b1d8dc929ca20c499a870f1cbe2e3434e8d15179220d48fc90ed14e243bc51c924124fe29e47a18c1b1b2230e4aa6945103220664aad8a8510722ac49a290f92aaa2a3c72285592072357c6d08a2513723bec59e920726421f34926969125a644248498b972ae55536b1d8dc929ca20c499a870f0d3a345472f8317106a47e4242883f1b22553425984bf04a208e494f812526963a1cb2d92152afa1ef47e392331a6a507427f82811c0a43cc7a494e91e2935ee41a95db090a20dc73781912bfa58541e891451f7201146bd93ad1abe5822b1ac8350096111c97f8485111a12cc25f825104720494b1a934b283a3c5403a828129d20d0aab9d573224e4d22abec8351b2253c495f554d98722d4441893350e1e397c5c6869d1a2a2f244d490ed14e243bc41a8a39248249fc53c8c1b1b2220e455893451c8a156481c8e0721e2549c51289b9167a596c90393372aaa4394a1a874d0ad218fc77d96ad2a9a55f44e5910921aa350c5ca957326d251e48664dc9906a20fc6c8967d29c9525e41c900d292e44fa6e8c5ad0b56364441885591ba23d946e4943d1baa4b9c8a54dd19ba2151c38985e11b8e3ae4831563ba9ca0c5c41f8497090a364441888352be2420cb1d883529ca0c5c41f938f1b22576c72a92ff2a7e0ee414a9621088e012c74a8fb92a65395672a883f1b2220d484194e52cfa1a748fc88310ea6504c4578465228e40742ac8f3b2a121b6ca37550996a2539441f883523f2504c6058c3922f620c43a98d9121061a744dc9509179243b453890ef1472490493f8a792be23c1418b849717423d0c60d8703237e28948e690e50ab23cec7038f1d28de42acb3f8f5b0f5643e4aaa96332a1e12847aa96af281d543e3dd8a85167a543ca1a8b452bc22d6c8839517247e44bc9b493512892532488c9691219a2ac494f951ea28f20fc6c8908327ee473272acd91107e539441a967d1792576c72a88af08ca0f44b0494e5107e302c61c917b171a20d48fc90ed14e243bc51c924124fe29e46c890831e0a0c5c24b938f17423d0c242913f144a439478e90f92aaa3bec883923f228e40ec558514796a22e3441a91f91742306c41f96ad249a471c9b493512892504488c8d43219a30a461583dd07b60f7c20290bf1d1e451c1b191db150a4b6a72acb51171a20fc6c88835179247e48768a7121de28e4920927f2be23c14a728317271e2e847a18485183620c472a91812b9e556c5589345150a43e4aaa8a2527263bec9269107238e4da46fa909328224d4461c8cc51ef23a3ab1dc8330f7a1a749a29181096612fc1288f9522f60f44b1d9287245e0114b2693db1c25582641c93551fe940ee94f903aa12736446a189b92b21504e4188753107e364441a90830d3a26e4a848bc9135243b453890ef1472490493f95f11e0a539418b8497271e2e847a18485183639548c095cf28a2556c41c8ab1268a2a1487c901d0ab228949c99591236e1c0ca3790ab168e381c3b2876d2c66504c84996091b2a192c61c928b220e1f3499986db0d824c046a1912f26d237d49a894c9292a5a444e58b3d0ace56bab3ed48522ee1194b479144a2ef3954b49ccbd2a194fdea72883f106220e4984869d0ea61ef40cc93f710720664194969322ee48c29fbd50927ee1d4c41c813b2cfa59e29fbd3f71f8e37f43819678a6131a743de84cb099254249fb8fc70e061dfc98493310da61ec29fbc69d2a1234d427f869d2a121ef43d68f811a6a1e042ab93f70db24f428e6c8310ea620d46c894e510721a744198239033220fc24b88311fea576ca788e87015202949aa90ab062e45148e68293253e4aa2714c7050efa1fcc6d552d7907257dc41a5679907259e496b8e289ceb132c72f53df83e620fc0848833290a4f7caed8e75228a371c93993c31e7a450c019803f2d5e4b2c25e93cd20ce0364791843923b54b2e41995db03221264965847b038606f4832906b025653b2a72c835107e57c4a728fe31d19356e6ad8834a9cb3a34420883129ca3a848b7883c9d43364474688311d42539442086ff107220fc8b787f31ed21df491488372066093c9e58f3f1cc620dc12788351c6e4864223804b021204d46fc8e6d1b8d5396a728835107a3a8442087f31d1a1bfc41f88311ed2))) (q (q (ReplayFast.packedGroup 6 0x490441c91cd2075582679594e51b761a7441b877d106a119c41f8d91106258243de94972c1a48bc91882510b521684754935925563ab466c8e2eac133caca728dbb0d3a20dc3be883508d2117441f8d91106220ccaed960922de1da438883950996521441c85591c5237a42f18dab1ba21d2499091ef0fda5562b04c83f106a539441995db1e5611ac2338d9125565a3c920960899b3477c66c52419e0a20fca72938f174243b453890ef106a28e4920927f1e8628948728a8514f22a3c41991f91e3643e4aaa965f1e5636ec34e8c3908d2117460d8d91106215649628dc3171a2cf477d9107207650d65a890e521da29c48778835248249fc5428a79151e3c6ca1a8bc9174220dc6c88ab129ce424c5a2912f28224da495c8df51e1a510c4dc9690ad1f5214b478dc69e57539479591a3107e125ca7b4f2b907e3644795908310693cae41a8f2b205a20e48d194e5107e20c499a94e5062e40b49ae92591062514441a8831107e364481691a3290a4c4c7955451a68a20ca92cc83f106a20dc084825529ca12647378d91072a3cac8168839234620c46bc948524b251448a4955f04fa4124a4191411a9e01fc6815335a66a362467a930528a2172c6e788371cde49629aec839107e20c4419935d0b4a41242ea93a31a1d4c4e41c85cb20924c4c7038dd52d2d3cae81688392bee20d2816d4e5062e20fc6c888352106364441f94e523461214816819d033e20e44188559106a514479588330d3a42b4a41969d25fe3a54223804b2a1a3ee49098dcf290a00c495096472cae3444b2d8d6d242a3414b1c8e8ead3b20e441f8d91234653944188559090a40b441a94511e5620cc8fc819121da29c48778e532d3a29e45128a3921ca3c749c98ab121e246dc8569483171a3bec0ce819f1b7a30e4542883716a249348628831107220fc6c891a30ab25394242902d28a23cac4198835033e52148a29176a18b2f248629093167a2e5471589b92d2142b64188839107e36448d1855929ca121481694511e5620cc41a819f033a125c8568ee1181630e41e891451f725214022923f1d2a111c1dc829524be535291fcbc91e0a20fca72938f1742468c41c88310ab220d4a288f2b106647e40c889a921da29c48778e532d3a29e45128a3921ca3c749c98ab121e246dc542883718362d44af0958f2126441c87e923f238e46e49b48c29185647ec9a8879f080a3fb4a6495a3137252528d1cd91234620fc8418834a347468ca728fdb09961324b1d88310d3a3d3c9ae93091a2a4cd46b18d34a61353947ed91a314723d3c51190e5106a43b4920869d10624c2418b84bf09662234b1d883f1b224e3cafb94ff15663f1c5a88fe52afe532cb0a95fd037e02a4a1f4fe59fb620fc60594e509962f245d08f051062468c9848b8d21da132441a8a3924823f946c884bf1e9e288c872963b062e4e3ca7f8fe92bee2acca9390f721f246dc77d9107247e1a742c887bd0c9e30e460d958f249e2cf47f391c10eaa3afc28591971e42538c88d866b246a363c35d4fc7892e20d412892ff088e54fc96f92872c993d3e7ed94e50996468c264883504a21a7441887bd2c76193c446883f024a3d3c68a93350e1e3f1c9198d350aae13fc70296591e9235227a7c83f106a57dc7fa80a91e9d493e5d08b8d183620fc9278b45238e2d6c9b4944922324cec7648e1d1f6630c46198c29185647ec60f84051f163ed28d1cd91234620f441f8fdb106632cc7a7cf951e9d468e419883523463f6ca72888d253e38347fa529f906620d441894e51fb64a7c73a84cb0ed24cd409282510d3a0c5c41f8fa32cb621e495f81690e4a47da94fc833106a468c7ed812504a220fc94f94e509961a7418b84bf111a506c41a94f11b21506ea0d8fa31c1a3fd2a0dc83510f2125c717941b1d0a0eb485f90bd07d23a748fb4fa3906620d441f929f29ca09440928fa31c5e1d0c6f992bf906620fc41a929f29ca364424292bea3473644b1d88352bee53947ed82511066049441f84cb0d3a20c468a93350e1e381c8d18fa30ab2596c70f929f062e121495f4fdb907e364441a908310723f6c2d2963b106a57dc4188d87106a53944188fdb27d258ea6c3c69d19ea595c6c39122a7d3131c41c85a527d244fc3bf953b252e1754a1790691e96361e6c392f49fb720d441f8d91210658ec41c88352bee20c47ed85ab0b5a595c4198fdb2cfa58ec41a8d91290a0e54a7284c7107216b441f88370212095424c8831062e57dc1c59483234e353c82a957908b6418c8a44d4f907216b42d588352bee4c1441885590d3a1da441f94e51cde3644a429145072a515441b8d4f0212095424c86432c1e4eb47b290951b0e3ad484e8e0724f646c48a991ae9ecb1a7441a95f70ed239bca429145106e353c084825528a21754a178f651baa19f475a87b12a2247dc7a493b9251e41bc0a28ff09fb720fc41a967d106e042412a94e5093239bc419963b107257dc4188fdb106a20ccb3e94e52c7620fc73788311072190c6c884c7290a45149454fdba66a362434e8cf5260a51448d18dcf2506415467d9145007e3f6a945c83f106e042412a84990d3a156494591a3296a5abc94190551fb559f641a963b106220e4afb85cb2cfa362641c8d15266a3624824567d906a20cca72883f2cfa3642afec4852bfa40fc8a2563bac76) (ReplayFast.packedGroup 5 0x20d47348f2b0efa20d441e869d29ca20fc6c8883110724d142ac90430bc620cc99090e522de1c447e38de90ed235e43a491992ce143967958831268a28944d48a3921ca43b453890ef1ca649fc53c8835106647e4aa98f1b156243c4b5691b72bc22d44ac788390bc61564a728485107a0c5cb048c1b107e36445d08f05220e52145e48ea3171a3b341e4846d181630e46e19171167a2d145ad91431982547c87e89b91bd5450e41f94e5271e450c1e48c3918162e346c88f2b2c1220c418b94851792121460d93d91d1e545c01f90fd18520f6c1ef8d29263633ea766c831107220f47958d91107e5394b048317106a521475184972bb647e451c8559090a29c460d847b1d9a067c5428dbd2cbe30e46e18b3d286939a612881991cd23e5483983d107a64a1ca9e9355106645647585485abb65214b4983d108da5a3ab49c497090a5a4c23d4fc78fda20043f55609907e58246c8908310695826b048f2b29ca11a441f8d9110623f1c41a8d912c1220c479594e51b7620e48ac883325be45bc41f92ff08d611a4a4295db1b8e01d465c4fc7899612cc25f916f1f8d4b7e41f94e51b224bfc795846108d24e3ca9f92df07720a541b188350096111c7dc8d7324be0adcaf35609906a20c4a729609107e3cac23595f722de132c41c95cd2012042412a8d9108c24fa473787f50efa132c41c85d725e61c5c70395032a7618048474e6f9cde415494181ed27bd57deafb9608a0135824a7288311e5640248b784cb106a20dc41c883f08d657346c888090ba2119c3be935d25a21c5c703953b1ba632f2804d5f72c1143f687e9008abef3caca72877d1b2220d4afb88390d3a094425f84b3107e4e3c235846108ce11a422e8ff5106644343de93f71bba48bc9188ead2c9a4844747962d23bd3fd641a883904a2576c7fa9355052658b4ae18f74ac1320d4b04883f0212095479594e51b7611ac230846708d211746c88831299645bc1ca84cb1e9a20e48ac88332936576ca42927322fa375413e93a522a634cc2d585ad28aa381c94b8ebb1ab638a4aff4d3388d2119c9d2845d08d636ec8ac8833293634cc70b93b91eee42047ac93992376050c1f095e2a9973caca728dbb08d6119c41f8831271e532c79e883f2be2042412a877d0d3a5abc41987bd292e48bc9188d309c5311a422e85e31c52437483156af8d3a5abc6ad94550f5132f6a428cbd2d1d582641b8f2b29ca36ec3be883508c2119c234845d107e3644418869d2c120e2c8b7938f248234ec3de949727ee48bc91884b3097e0944756964d1d1e58b466c5241907e53944188f2b2c120e2c8b7938f106a11a422e8d911066)) (q (ReplayFast.packedGroup 2 0x57c441a4f2b9e563644a729609208620fc41a8e692105410ea7283171e5620c441a883f20864d1441994e51b22576c9c792ff2c1256248b79082a71f20d4223804b25fe4e3ca9f831707720a5474a8fb9284e54ca821d0431e5644148218f2b107e5394b0492d7107a39a441a5043907a3cacb0494e5107e) (ReplayFast.packedGroup 0 0xf2b107e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008600800000000004000400000000000001000a000000020000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008600800000000004000400000000000001000a000000020000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008600800000000004000400000000000001000a000000020000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 85, 87, 100, 158, 174, 219, 229, 230, 235, 250] 0x40008600800000000004000400000000000001000a000000020000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)

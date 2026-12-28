import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467891)) (.fork (leaf 0xf61cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b23544a855)) (.fork (leaf 0x101177) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10e1f5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d452835) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x10716f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12223c46889) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722d44a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xda19422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69853)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a3144684d)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a228448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb355f2bc)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x1622b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2e45a835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3b47586b)) (.fork (leaf 0x11419b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43b859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x104147) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b434865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644b889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc4b837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da394628a5)) (.fork (leaf 0x14224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb155b2b4)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4568a9) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d639c71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1151df)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043c871) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xf61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c71867)) (.fork (leaf 0x16625449883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10c177) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1de1bc35867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1181f5)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec578ab)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469893)) (.fork (leaf 0xf21d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32849) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x104a07) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10a16f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239452865)) (.fork (leaf 0x16224447889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc758e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a23346588d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1bc33827) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x102139) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1722d41c835)) (.fork (leaf 0x1762dc598a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc31853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x110a1f)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb4561234)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be3746d85b)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14227c4d88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2344580d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea39452865)) (.fork (leaf 0x1a224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb255d2b8)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x118a2f)) (.fork (leaf 0x1ca1b432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x6a054)) (.fork (leaf 0x1622bc5382f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2f45a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61cc3585b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6788f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023846f8d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de39c578a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1e62dc59893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6565234)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0xe618c29833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x20238460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b43582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2cc52835) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc56891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec568ab)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc2a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232462889)) (.fork (leaf 0xf21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de39c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5702e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1be35c678c7)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b432845) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11a804)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x87)) (.fork (leaf 0x1da2c45682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16629c51883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d452895) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4d897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631c61883)) (.fork (leaf 0xd219422825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xea1942a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1171a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0xe21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39462865)) (.fork (leaf 0x16224446889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb1d5c2b6)) (leaf 0x1f62f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6704e)) (.fork (leaf 0x1622bc5388f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x114a27)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2d44a835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3a4728e3)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1da3ac668cb)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1b43584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043c841) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda19426845)) (.fork (leaf 0x1762dc59833) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13625c49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa25449815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844f821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10f19b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1a432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1131a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc59837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021f43685d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10c16f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10915f) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219431825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1dc37867) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1322240c809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1141df)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043f871) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59893) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x13625449883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63746d85b)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d452835) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1be2844f89b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e434839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44888d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x720dc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c436851) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x79072)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x16a2944a835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c6784f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3a472865)) (.fork (leaf 0x11318f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462895)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde19c27847)) (.fork (leaf 0x16a2cc52895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45288d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb6d66234)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc163de8b1486070ffc28342d385a63e62180c2d31f2d0bf65178a2d16550b8e1fd82e285f3143c5b8850485ef19c45d3867285df2c4438880fb0e1d0ba63b7868c85c72c7c29c82b285a32b4c16842d98e821d1459542d79e9611a47a642d59f0614b47c242d39f26059c7ca42d18d7e1eca167cbcd0ff103c60788148859b1ae409c42cb81da03f40a442c78e622f0439941c390ae070a077c0ef02910b0e588870f17821c32159cb1f03d60aca12dcda504b6369a08ac11516390ace28f850c85572c6c1508b7f067d0a861a18b1a853f2c442d787430e2d043e4af810f12c90a7635e813885372c4c35d8730852f056c34a86e50d190a56429895e8527259c5eb8964852314e4282428f8a762b6458a427d92de09f2145c3c307560a261bf838102690a1e563884d1476288208ac115129209f64b9814884f32c4c524873484eb2c4c39d8bbd0e6909ce5ba87a284e32af4557850c84c324744908138822b2c744a281151291093e1bb8373026909361be837b026908f61a4834f028508e67d88fc0834b06947044237834a381a119c1a51c0908c60d28e02845f069470040ad815a346a116c0ad1a3108ae0568d16844f02b468a4223815a344a0b6c16d1a19087e0b68d0a843b05b4684421b82da341a105c16d1a0905be0b78cee841305bc676420782de33aa0fec16f19d107e60b78ce683e306c464641e38362322a0f0c1b11911074e0d88c86839f062463541a18342316a0e6c1a118b1068e0d18c4c836f068c6254173987a06dc0b98c2e839706dc61541c9961617520e2cb070b65070e58482c683830eec1d541bf961a010407141bd8d6a1ce20ddc73f0d361c520dcc67f0d022caa02bc05700aa19ac40d8b12836b386c42b8e1c834b37f40008dfe833f1f043e187c50f8e05240cac911122a2caa0c3c98f07920eba0b8c1c5162505be671815b19c905b66808d0302bb1b04589815d0d862c520b5ccf116be33ca056cd0f02c23442005c00b199232da005c1b9015a06c464781af1902069463881a118c205bc0b68171030e06540b5800b1f7e3ef45f8400b80162ffa0b5c16b181906560ca8c16830f061c612417182e230d20b6c16d188905be0cf8c52815b06c40d781890342068c6518ca51926323463e8c7f18ea31b462d8c4d036a05cc0b78c2d185e30a460e80ad183506d661e8c39036906e66538cb4836f06dc60c814d183506de0b78c1c836b196458741b19906057c64241af831206946374189835e06c40c4817302de30fc6208c39185a30bc6148c1d0156306a0d8c1a3189d06be0d08c5c834b06940d1819f18a106960d08c5e8347311c0018c48834331540a88c56833f05b40c48c4282db05c40b68c3282e3061c0b88c22830f06540c38c14832b06540cf8fbd1f762fba0cfc00b17f906560b58c0a831305b40b98c3082db05c40b68c2082e3061c0b88c12830f061c0c48fbb1f722fb20c4c00b17f5061e0b58c0882e705b40b78c1e82db05c40b68c1082e305c40b98fb91f6e2faa0b9c00b17f105c60b58c0682df05b4607816f02e23ed47d98be682e3002c5fa416f82d6300a0b6c16d02de3edc7da8be882df002c5fb416d980a05ae5848c0080172c145f9400980122e8c005416980122e84005416780122e7c005416580122e74005416380122e4c005400780122de40054005800a2cec0034161800a2ce4003415f800a2cdc0034003800a2cd4003400180022ccc001415b80022cc4001415180022cbc001414d80022cb4001414996162c1c593414396122c145924139960e2c2c5914135960a2c24590413380162c0c004413180162c04004412f80162bfc004412d80162bf4004412395f6002a08fcadf0015047654f800a823726fc005411990d6001a08bc867000d0456431800682272184003411190be001a087c85d000d04364158002821720a40014109904a002a083c82300150416410800a82071b5c00341018daa001a07fc6d3000d03f6367800681f71b3400340f98d96001a07bc6c9000d03d6363800681e71a2400140f18c6e001a077c635000d03b6319800681bf18bc00340dd8c52001a06dc627000d03662f9800681af17c400340cd8bde001a064c5ed000d031e2f58006817f17a400340bd8bce001a05dc5e5000d02e62f18006816b178400340b38b46000a058c5a1000502be2ce8002815b166c00140ab8b32000a054c0070b2e0012053c0070b2a0012052c0070b260012051c0070b220012050c0070b1e001204fc0070b1a001204ec0030b16000204dc0030b12000204cc0030b0e000204bc0030b0a000204ac0030b060002048c0030b020002047c2d90009021e16a800481030b4c002407b85a2001203bc2cf000901d6166800480e70a84000407185360002037c173000901b60b8800480d705ac002406982d20012033c16500090196098800080c704bc0004061825a000202ec0b50009016e059800480b302c40024053815e0012028c0ad0009013e054800480970294002404980f60002021c077000900ae0398004805301bc002402780d60012012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc2c7884231846208cc0da8e26846710e471a42318856390a115c22b046206d47124231887238ca115c42b1c81089e113822b036a388a115c4391c61089e2158e3e843b087411381b51c41089e21c8e2e843b10ac71e41a5834a08741ed8dec843b111c6fd421b846e086c1ed8dea8437111c6fc41fd846607f41ed8de883fb111c6fb41d38462074c1ed8de683a7111c6fa41cd839a08ac0d18cf90439073620a8d248397072c113821b03fa33da0e5c4151a4506de0e98411082e07340db81cb089113e601f8b0c89ef3bbc1e28eec89eb26cc587413782b606040aa813689e70544301860089e30544303860087f32c4c39f83f880fb0544041807c87fb056c1fe813d026d0cb658f851d06590cce0ad833289df29ac53f8a64837706ec58844638e9a077c6678ccd0cfa118c0908b0c89db2c7c2868b910a110b3e1678b16816f057c05b44eb8e6a2c4a274c73b1625139e2868b1e89cb141458f44e38a1e2c7a270c7bb1629137e3db8b1489bb1ee458a44db8f6a2c52003c007104d135e39c8b1289ab1c5c5884385870a2c72000c001106505960b28aa282cf059c57044d3800a21b20b4c1690ad113460af8638899f252c58e44cd928e2c72151c001054513264a48b1c82c7058c4e044c791822c62262c8bf1631130e0ad8136870f0e1c58e438b87162c721fbc16307ed12fe0b086d8897b054403e40e181c22c32071c0e3161903960728b0c81d303a4586431186222c62016c14d00590c3e1878b1885b7001416d417582c205d225dc16509e1071e0e38b1283330664588419383262c4203cc00300f1063e0c78b10832f065c58844b782b61a32123c247162909261248b14848b091458a4299800e0a62125c24b16290cf619e8b1a86330c6458c4317862e2c62189c313163112d63898b1089671c5458844a5916e2c62251c70f1621126e45c8b18893322f458c4345868a2c6a19dc33b1635124e5548b1e8923141c58f448f8ce22c3a245c1510c01122633a8b0e890f19ac58742078cda2c3a0f0c7f9162d01063378b0e801300242ba403f808200fc58c85b11621068e10381e119b2329c5868cb7197a32ac0d18c91018a324a0f0c1e1196d0dee761837b1d8906460c88b10890b0f244cc83ac8903354c3a38d548807100c09a41bd96261cfc0de447f962609d407a8743029111262248c3a83c3078466042d585aa3e2223ec2d51f0d105e20b8c668823104463b447b963200ec021831288eb22ec58c447384262d8410b44719eda2a3c7b7446f9ce20d44739446d9b4a1f246d3446b9d8625d4762446996320c4403d831288cb2c4c40985bd0e75118e3aa81e5029200140a143db9bc60f6c6f0445f9b6636d46d28da71b322ddc6c8445d8f662c5222dc3a916a60eca18acb1906322cfc18a445592e225b45954291923e248c075c291163d039e58680eb167e039a229cb1504a2092a228c4cb02f61252226c87d0b5622e2225c6e50dd604e21edcb1710322c3a1c9c3db161e0d0630f866a85f30be458f41e396261afc1c741cf96262a3414d41b182960e5a0d7c39312ea2c720c4c5cd02df0d0458d416d8df21bec09c416b829a1692065c6f70dde04e2056ce7106c239ca005c16b089602b40b681a119fe05bc0f181cf001606240d781b119be3384653844d1922333463180cb161911366358c7f089a324c6678c750c962c3a226cc8d18f6322c6508cb1196e33120e7c1cf1936329c65741e3994e078c6588cc700163382225c4151a5105ae69e8d3b089634ac0b58d2c8897068467d821f045a082620a8d268343082422581e1198e06840f18cb2889733740f08cc1196d07860d08ca7195d068e0b98c96834305cc0e78c9c82e70784225844d0342068c2248172889b105c634444b882231e2224cb1b08922c3c61c85cd186d11265898c3900be30da223cdef000e37c221cce29000a38aa215cb1b1c6e0bd471c4427961e3bf44d98efe884b3d941c88f6685ab0b547c285211f050b5616a8b1e88473e840b48fa283e33ea40048faa83c7073c65081f1082206bc63e41cf83c6108c20b81ce8847104463d441798c62c340468c64882b347458b86fd1a3d090e1218b14882331cc18e8c748817057c0a143f98d6a1cda1fac99d13362caa1f9c521154a143a1f8c00105c20ab415143ef94e229921f6ca6f14c90fae14d813887d3250c58e40f596260e3c07a873487cf142c58f43e5961e19041f1c8130cd50f864e689cf02710f7e3888b1083d3079c0f4813487bb1194233814287b3104c208813487ab2c6c1a289b3161d0f36487891902910ef658e894917a2252a06dcb0f0cde036c33543b584aa050a1cecf4b146a3d321cdc989131605221cbc211169208521c8c4b314ee2c621c7c73116250e363b1875f1655019e033814285ab3e0c7c282d515622c721c4c7d10f962caa1bec739174e1cda1bdc98512fe05221bbca3714762caa017c02f16190dce4eb89d502710cfe19f8b1a86e335646b7436f9b4a09646d3436b90a60d9e4b48baf12c50d1e58b86dd0ff10d0e4a68b1c86730ffc159433792d22ec44b343338d2e1a32198c6bb143d0cbe7ba81651eed0cb61ff850e86573d2c7a68a4114860522194c149107a2532193c3ad171a0ea2192c6e114c90c763108b0e861b3a54755430b9e16058c78643019f1e0c02184cb8f0a19)) (q (ReplayFast.packedGroup 6 0x199e09c83730d7a0a5a332cacf15b2138a225cb110272112c34a85da8cc300c4016465f92320aaa103c0bb019a081a32ec6950945195e24780b9090d193e58c890d14d2131a022c02f008a00b2301ca6f0c050b0e5888a7d0d420b0a325c4750226126a01ac03500590b1e1638b128c93044450f46478cf619e459544e996261cfc35984e880db01b40a14493938a124a322c61f0f7d0d5e1ab814283772c4439f869b03762e9426a407f812601fa321c497165118e639f81488c6f3d142a985d11ea63d5416b8f3b1e7d18d604585fa83b7354c0ed8d548c6736943e98da6847312046a0821c82e7329c0b941b7847200fc0db46319cf618be7278e648c5b354c3ae8d548c57354c0ea8d548c4f09f41b38293109a189a314c27d06cd189e30a81488c4b33cc0a58cf08c472c4c35a8a270202135a2d9c5af0b661712310c9730c2a2592306cf2f1e7d182e3eb81488c0f21340a442bb963a0adc58282ba8c0729d41c885f516211806044826508e517962f28b128bff175c25a45e19626078c35f85e08bfb35ec6c145fb828e083a2fcc51f0a2117de6d287d71b4d0e6e761839b1d8917d60a3844481ef137407b845c8be70bcc17681348be3354c3a68d548bdf382c15c8e0c8bdb0abc09a45eb9dda0f3c77745e99c160adc70645e7908627ba2f2c6bf151a078c2f0c0bb09ad165e3e085e0824f2c543e185968243333c6668121024e050a2f1c4b7027117863e38b2a897b3aec768407f80fe12f22bec0550af90b1616282a2817f02fc05a82068bbf09f44b245dd877e0eaa2edc4a3018e12ca2ecc15d08b9175e5db83de8bab2a340f145d39e863d4a0d7c1af02851746285842705a611f4104830103e1035e05e80d7040d173e3e281488b970ebc5c283aa8b93360c6cc45c5963216bc53a85c188ea2f3c24c40ef961e187c4b2810f01de123a2dfc609129d16ee2d581388b6703641ef45b18b5205aa07cc10301f213822d6c489175e0102064cb1914de210c24d80c9098d0ca658e811504fa182419445a58a4612422d1c4a108a112e625c84948b4316f427580cd0081167e58a86bf0c3e2b4c22e45838b062c522cec7ff068d166e06080c3026903a602d805301d1092658c84a7007a0c42123c24716c609222ccc1390b2a05aa2cbc6b709c104ae588819316ba0662094c12b02522ca22cac6f10dda04e22c9c17d0269164637386e30271163e2d5816a8b1b04ec0ab84c28aeb2c3406085748b1704ec0bb84c28b130c4c5bd83168b0f0374076848e86671b8c1994585938e272409c45838c261f14182c305177e13722c0c13503d204da2bfca31146605222b4c60d09e5100e17280c30ad110062008402851b0a141468b288afb00c40618179005915ee58f852303e60f9a2bcc1f703ea04d22bbcb1f0a3e07bc2484575961a09ec04180e28ae70554261440d881e103409a4571962212c40a3818f16ce06422b7c08b070915b658c82b509620c422b5c51d0a2115a601981830059159e31d848a879f0f3c4cf8b1c856f0adc4228b188acb3cac7a045639e563cf2119cf1f1de608ca2accec91db9142674f8eb28a0f39dc74641b5836a3982282ce4b1cc110ae7258e6687b70f6c21545019b56370227ecdab1b8d11261978d94888f35fc6ca44399afe366a111c2231add07e60fc8d4a884b34c46a5422f83f2351210ecd311a89074e0e984471cf1074e0da84391cc506d60da81d3043a08bc70941b5836a39320e9c42503a614246ec44258846141c6e14423882a14146d64415865e14046cb432f865e13f46c0432f844611246b84223841610546ad420b83f2088c6a341f9841607e469942e98dda27240ad86bb0d320ba2164caf50bb9072e2b282c882e705cc65e81cb084a3352105c1730416108c65f42d5865e0b52285c50b05a9154e7a48f588aa33d1c7ac454f9e923d5a2a6cf471ead152e7938f388a933c9c79b45479dd210422a2cec11dad150e75f8ed68a833b0476a453f9d7e3b5229ece951d5914ee7368e828a5b39bc74245298462395a0d2cdcd034914966e781a48a43368c6db45199b4236da287cda31b7108b66bb8d8a8017002c6b3421f801635920b9c21f02e6326210fcc95195907c67cd81f084133e6c7cf41a18342353a0e6c1a11a99002e0d0800b1aa1068e0e68d348343143c104822d043e068c0d08cfc8a1f073469c450d839a34da0f8cf9d03e10b4e7c882d285ab3e0416a447d9efe11f2197cf63065d142e7b0832e882f3d7c20b44279eba105a208cefb082108de77c823686173bdc18584271e090c2e1858f12888f397c21cc1b51c9108c670c82308457385c11542279c2a089a215ce11043906d6117842b0872383c0da8e1e887310e4716442b885638ea0d2cddf0349086e6ee821a83fb376c0fe43db9bae074a117c509045e111c6ea83db1bc9111e2238df28a1336fc283cda90a0b364c280cd7d09fb35b4224cd57082b350c111c1f91a5d082e66981ca83f3109420a8223041633d466881f8882b105469044259976108e64a8ca8836f30a40db4239984e06da0f8c23903e2108c7d341f183e23eba11cc239084a108c7d2442583e23eb2197c32f1ee610947b5432f865e3dea20bc4171ee210947b44417865e3de2208c411084e3c22208c30b1e2d08de11b84271e0d08de1858f14846708cc2138f028467) (q (ReplayFast.packedGroup 6 0x1e6640d86bf0f7d1a0e7a58f4d14861a0a056ce711ce602b41ab479389aa1e465d284b28f071ff44018b2a8efb00140a440e780a2039a32ec27d0cba185c14947798c36121a2f4c5c30bd11d9e12b82511651184630884f28ec339c41e68e728ebb203458b475b8d7a12da068c0d1019e0c5a2a5cdd3050237420d0c54b03421b246a441a183423582364cd531aaa35045b68d3e8d073d2c3648f4c89b3136458d45dd86ea177233ec67d0d0605223abcb11007e066613d81988ea3187c36c473b8c3e195a312cb110ffe189219cc339163d1ce631d863f02711cde4af8bdf12c102de4ca82f50755012e0288059009602da39acea71ea63aec7a18ed10e1e1b42399cd2d084a2c446ae8d5f0c5634fc10e44c989921a6c1e2c3c516310eee16e83ba8e632c4c065838e8e572a3431c86e10e790b1e5898a8d058d1c9e4d3872589ea0eb202fc05f161d1c8635f8a8d143d197613e8149109a25a22e3c5c706750f061e08b2887770eec1d945e99626206c0f145219b4a09ac6d3450f8a42143c6d28da71b3a36445bb8d8e859f0b3c2af8b1e8a9339c4739846f122e2c6227bc661162205340168139007e197215cc4f70571104620882b8844f10442a441fd83fa089a0e6c1cd1ac1152e0d08d6285730ae42a5423185723cd2115c22b0bd208c472c471f84563952381c22b1ca508de773823689b32a3426c8b1285030a045864001813600022b7c09b0e0514ae58e852b0add19fe13d867e8b3b167458b45678ee218142b3458d82ee1632333c09d0ccd1b2623c86c88d371a6c58e45c18b822c62371c76f0d2a1b8c25b45898b122c6233ac6751aa9109621184248ce319c458a471b9116222409c4717908629bc24d4715895a12a45944713963e0f64248471190862c62249cb1f123e2b2c249470f9dca08da386cb13151a03d2385c05500591c2648f8b1e8e0f1a6425b47058c920522381c097123a214c000470186960c6237fc405080e04d2333c099012a1dac33340c5818a2c32354c4f70a911736105822306e218ac69f4395872a11ac58e405f80be1734589404b8096013c10940e7961a0224073430b9d9a091e3548ee10615016e1238b1480b3016402e821280a3014402d82128c731d0c31c429983b20a6237ec7770eea04e237bc10102910e5676183951d891bae010801f02422c322acc0510dd50f864078b0e86bf39c42ac8e7280030f8441d800086b70d6c1af8b288ab30d7c58d42338ab208ca377ce7308de225458c46eb80b6084217ac2f51635014e107805304291b9e58a8d8f08da1b966cc8dae876b094c1da46df961a00f413d80e08a230dd429185108d672c4c39f86b309ad1b6e58f853903d613b236ccb150cae03dc07742d185a22c5236bc0330621190e24e864288bf36d422f8d8f1b310bde17b8b0e8c6718cc2fb8148833704ec0cd46a59b4a1a946d346d581ee137407889628d9311dc0a18a410d9111ee234847b02851b4e7688f531dca3d0c11b86d185723cca366cb1102fa1b32367c80f08b902360468b0c8d9b2c44253803d03211b2e09f820e8d93000c0a446c790a60002362c13b0d8709ec10746c18502083a357c84d12c518de36e84b289730efc1bc85ca822f2c644218a6f098e032408b814883cb038c02880e483bf125c25c41939aa635540ef81e5028501a60c88069032501ae107806b0425189658886a114e2128a181cb1f0a3a0c0a02fc05f163515ee02d80510419093658f824d082615ec1ec424d963e148c27384e303de09322bdc24d0af517ae0b98cb68ba3093c2ee45478a460e12238c4710c6d068e3128d4116262c44696862b034635246ae450d88e2174227bc4f70a8d08ce2f584f704650c2e27b830a8847189428643db8bd20f6a113c5e9044d06de31281b70846371a115c5e9045514a62f48528839b18940e646ad8c4a068a0fcc1b70c4a07e20d0c625034106d60db86250bd206d2224c625036e112220ac625036e10520e9c1b70c4a17a40e98e8c845f06dc312822e8d5706dc31284231b81088e31281b70445082e31281b7041505ce31281b702e50cbe31281b7065e366a116c00b0459142e238850a85ab11c416a441788e2105a213c471084d152e2f5854a8a9317ac2a4423789ee08da208c4f71dd61042354c5eb1e450ae62f58f24856f0adc15c8b1c82b305642614029832200a40cb46a786de36ca352c7e50fc20522351c34b07ee2ca234dc4cd179e1322249caab092515c6588803d04f615c234bcb0d078600cc0714693963200cc2c4468f9b4a09bc6d3468d96320d3c01c83168d170b8417381348d13185c4b14681836e18941058371044612046a0434b86960d34594416b8b6e169c0b542178112095410b467f828e19fa31ac52b0c6919fe01e84b1033519de2378e651c8a393a33acd530c561d8458846739cf639f42378e450a0919c626d8bc908b918f63ba8b1688eb0ecc2e582ed0b35087e2af8b1f15d62c5a02bc0570059002e312821f0c7a34fc2f78475001518f60e6800a8bdf18ac69545eb9e32276478d41b7836e2c322f4c5e90bde2c7227bcb0d09ee17ac58c447583460682226c63d0c32122a089cb190b56113408984748cdf130424a466d8b86163a335c3cd055519a62408d2c80632c4401884a1008f051c0c8402f808e00bc01646498c92289a2eac5d51625) (ReplayFast.packedGroup 6 0x1fe439a41c186ea07020dbc1b703f9081675d8204898b13145ed84a482072c5456986b70f66040c26f48bd8a3e1bfc24846af95a6173c13e86ae8bf7147c2fd45d38a9a174a45dc2c50e6d22e63de8833027122de37f84e291670dc421c45459d6e3b442a2450188920dbc28043bb86ea0eea457c5c3071d1c86569885313aa1c82420c84d1082134a455cb1515a6187c40d86bf0ce1068e0d187fa8e671ccc3fd48059cfa20123b5c76b1b5d145e1e1831a895f10142cd4283895e145c1e3828302d1229e01e84b107861a2c18d45678c32159a452cbc703c1228e2c18127029122865578b1e913f0584056476b88da364223cc76b07b5102e7a58f4d065611e423b840a902f001433e47dd8fba134212ecda51b4e097440b457382ee15ca3cec79d1629097e6d28da704be097411e489d84623d0a41cc6ff0ef51dae437850088871dac41c443d88862e5421e48998dfe0fc244ace4716322c6c72e846f1069224e16e8b1a912334b45888b131a8218ac43b488b8dce0dbc6d748899c8a00f41e1857488a72c541428452910f372410d48859e9628d47a64215828e0852441cb19007a20b2440cd5d0ff5056609d8158889b1814226487f9cf62012307c60f09e521ee0dc857e90eb36bc43a436386c61d9a43bc21d06e11db60f781f3026911363b6844c85b70d2416d48759cca37140fe8e4e90e32f1c532485d94de270c5e38a64848b2dbc122485b90b63d322a2c70f1d9a21c21f3c545040b3b44354870f10b907ee0fd820507cd1f9673f853f0ff21aa4753854d1d761f92108c21116b6084a439c3711b0921c6123847090df0dc4223486d9ca239921f5cb1301960faa435ceb710d339ec4028ea28ce719cc402486790220014319474d9aa635540c9815f0e991b9e6c286e68fcb1b4c28346e79b1e1b9c6cc87e490cb3adc18548639b8a07f2430c3711b0a36621e0c3b504310c6618c8b18862f2c6416e83c106960c5a380cb1905ba1c0242fc40b0afd18c6318880486330c645a083168e0b188c382485d8a9a1b442e9c5d30a0d216e23b8479028520e635e87068d63210c53788388d231a4435884b68ae707d42b94299853212d242cc6150525215655c8ab516550ea614483a890a304e4411c61b0acd0de632c865b1045074e3138621014611fa0dac1b503a60de4427c46f1c89212e1e3816890930f1c59448478a66211628a84e690731a7c4f748358a0a0de2419c8370d8d20c63b5876d027120be4b9869a905b2c641e18310905721044f74327875a0c9c26447cb963e0dd43e5426f9b4a09bc6d342978d760a5a414caeb162d209e09f84c2904b13d44d3845a88ff06f458981490b7a11fa411c27d052520864268366903f210c1f4468992e61a2240ecac716551b5e1e186d6903314fc35447559a7e1d5458946319cba2c6c58c8e4708de18c23aac22f0ea9205e1378142902b2bac58b475586e219a42e646739cba2c6c7288e650ce51d363a68755029120466d2826b1b4d202e09d84c28fc302e406684ea8b4b2c7c1ba85a48faf057c0a447c9947228fc595447d8c3e2b4c39b430188fa0c02289cb1f0a2614cc27346818a5e2aec21f44718f9211c22e6c7e10fae1732286c7e10fae1a02283c7c90a190de61bc8506836f1f5c3f081b68a7b0de429e430d86f20c320fcc7d703f106d63eb87e1036911263eb87e1089110563eb87e1082908be3eb822e8d571f5c3f086aa84471f5c3f0822284171f5c10541738fae05ca1b8c7e106e10cbe3f087d7065d08b63f0822c80171f840058d771b190b4e3e482d286031f24180480586f23a42401c7e11ae91fee3f08d728ff30de474944e3963e138c5b984908e63170c39847f78d6a040c3d947f18d6a28cc3d9470187821c022e7c7c30b9d04f609e84c284932c641e1824883a71f841bc87d71cba074a3f7c36f1b1d1fa63dc859c8fcb36c46bd844689fb16dc2d8419189fa07f2047cb11007a2c4409e84b1032101be047806f02851f8e11e8588861f2c64258830e8f933e2c56a8f8c86f33a1c1bc8e8712463a221bccb1d06f23a2222fcd9f08bd09be3e4825f162909ae137826b028515ce09e85728fc335a40f68d6a8d4f2c546c88d9d0d4d1dee58f851d06ea12420f6cb170ef607b458a4303963e15741ba83028f772c7c3dd84e4805700ac0a147df8da23d0a192ca750649164e0bf85928fb714041ed46879b4a09746d342158a3e085210bc14704f6085a342cccf199a1a1c3428b2a826f04fc09b47d99636132c178833a8bd717ac3ebcc91018a324a3e8cd851b321e723e7c7031cd11f2e28e83ff06062dcc27145f5894217d23dec87910fa04e23ddcb9507cd1ee63b7877102711ede11e826506951ed654689c314c912de37c84b68f6728945eb8a26839f2c3c58985bd039e09d409c861b040d0ef606f83bc8f6306040c182888f5f0f4c1dc83ac8f5b05fc0be82888b3f2c5440d859e8f572c7c20486da87830edc1e0454b83fa36bc6e241fd8a9607f21edc54b07b5086e2a5821a8a4b152c29241a58a9606920dac54b0369074e2a581d28f4b0d4418947a18de6204c27545538802127c24a44719e7608c47a184710aa63cbc2868f29073a3d4a3cfc14508ce11122fecdb308be11b42fe47659aa61d946aa479d86de36ba37bc5db0dee12ca28dc51b02d11e6e50f8be11441)))) (q (q (ReplayFast.packedGroup 6 0x2974571851f0b462c6453a86e9162a203c30f816f163218ec31f87f50b7223420b7c16f09da0a3c4b2897103860bbc07b85ab0eea1ddc45c45818fea16e439c44f7904e04d222ccb19029a015401688d1067e13e42b488f085331db4413428d8daa2b243c140d589960bc43d88495093a077c1bf851f0b4604dc0f582b30ed614dc144859b00aa00b43d784f90ece0a3432184590362035414c44a5962a187c58c810315a60a4c3138455122a1712079cb1905e2239c22d82f909c6124427a828f162a07b4367880f0c3e03dc1b484a512ca18ec31f87ed106e09f409c80f30bb5137e1c182f111ce01d42bb851f161a138c248845b162a07b40f984f50cca187c39b82c5026a05342dc826081b7116c14584f51176166a020c04101b621ea025c3b50096050a09bc1e7026d04961da81250ecd08d611a8229072d125e0eb8142838725b413e85af0385091e123886b1d991166594876704ee084a03ac07515d62c7a218c8570c510e3613e85c710ae0d9a1b4c4f50db10af6194827d0d210aee1c1882304da056c144859b00aa13da136c26110a109ae3ff86c084d309b4134814280eb01d4587426783de1632106c239039717bc44041c3871a0f7a0c1c4db09be2f2c58a407d83e601f203ac075161905be0f681e080eb2bac2658af105e215741ff851f0306168c58c816f07020dfc1c187b1092a29d43748431092e132c1ff8af10aba0bc40b787b1092a10c41c0837f0706060c58c8aeb00ea1604476814d0ace199c468407589962bc4178855d0a3e060c58c816f0f620ffc1bf849508622bac40781c315a6187c407838306fe07b40f781eb09ba16e4144859b029a015401788d100ea18ec2b384f104d61404140820c83872b4c30f8a7507060dd40e183ff0a3e13b4265855d05e21ec424a849d03be0dfc0c0845906d214d4144859b00aa1ebc3ec8b2909ea099c50e895e838723cc27a88eb05760af40e581c30fb2013402a8289104e057426d867111e9125e58a81eb026e0ce42c085370b36053402a802d0f5e13e424b87ff1046128c34a88d091eb09ac1cb48f395a6187c407895f11ea1dd43b488f3072e189c35b87d309b523d630f8ad312be203c07b85b911e61972133c4db0ce2099c1cb416f8a3e0ffc57882f10aba2bac17c845b09c6124414784f5162a07b4407861f01ee137439b85b9109a214c0b748f3963216bc06b86570b82043439c44a592ca2c6436c80f7018a09f42e585af01ae0f2425248f1879a17020b7c7390cae01ee2c3814880eb01d403d816e80970224025487b945a28bc43d448780be121a071c28101c523b60f58339045223b2477c85702dd23b628f8431072d23ae03a807b07a91b966c186e510c5114625384508473109444082390ff50d064078340830306040f78157104d23a613b82188ec7094c3b148c191823d2a3b1c145072d100e02a8402830715741ff8b7b092a060c0c082ad11d103663b1838d019a03640b1c45502c523a62cd828a892f127424b84310ece0e5a473c55f15d62c7a10dcdaf043523962808789060916e658a8ad30b71238e27a87368bd317ac2f44305860a2c5202cc0590285238673f853c91bf1f6c23687b68e231edc224846d0fb517a6212888089c317a4589449b8e22126a07cc45d09c2037407c48dd815a057c3b048db8c3e25921f6c7bd07d9212e13e875308a9011e13d804681f3289c32480f90291149e293884a840b14fc102451183d61442376cabb105d145e25385168b2b204c37685950e721de228bc03d0a2d20be304882e846f3b3411b48af9626204c45748d98e3e39a244fc89f0ec116fe4b985be8237046c24341e39626203437885c303c5178e2ca85e291af05f440548d58afe161451348d390761b1a124cb1905ca0922104c7690b9e1e8a0f8c20903e11d2e58b8769101a078233ecccf0cfa33323a4c7490e962caa452c1730439223673f880281d70a240754845807a0f0c0714129999e04a466645318a622112445c2370821211e6bd8d830872222a3fccebd1da1058e1fa81628db70fec28f86da8f6f35ec20a87db0fde1aaa348cbad099d14564b9896686d314c428a84ec86c71d9c1b4836284c71edc131834a89d716f4275452593ae1dbc348422b8a4a08aa0d2c1a5045514a6292852885a70694294420985a6082229ec7f90a7920e63fc8ea890071fe475341cd839a200a0d0c1a11005086e6e5821a8ff7357c3fd47a190722c7a0acc1e702b11dae4238b1e8dcf1e845894001812e000235ec2f511191136492844c8ae7101c2b942838aaa0a0a221c9c9088514064528b1686671dd44e486bd0665072602f81c880df1dac373405d80ba01ba1edc50107b523461b988b8919f20342ea4817962a1ddc30e880d05a116e635e86ce8b6316e42d84225844a0862090cccf199a205c09048cd86ea0efc2e543e187c222923e4c7c91e991b3e58a861f0d9d232e56986bd0c89232658f81eb117e22f2463c51f092123167688eaf1d750afe751847085470afc15148c3901e195a238cf7d08e105e60bc817702691aae35583da90b7216c7a548c194723d3245fc381117d013e121804f049522fe14486ff0ae51f466d781908ed71dac3e844719d7a11c21b1c363076911c6768870f082211c4420c2471d9a1cd67578eb68a0f09f42bf8841029107f62a68e7f0a0e) (q (ReplayFast.packedGroup 6 0x1a1e17886868ebf1d943af4371843a0dc2226c44d08861c6a020c041161d20be13e88590291209e5758b1e88072c3c407861f0805208e0a485cf0c2e1efa07bcb15101e187c07b464596261ad44574309901e1912153cb1f0a720c22075c0eb163d0a8e15382a28fe31fc4589468785ea0b743434821859207223f7cb1b1cba02b429d46f98d421c620c8c44906de0642221c6f9088516b62d68b0e891f25644aa848e8fb32a343f842a196360b7415047d796320f2c01e856c85530aa415147d5814e028c0548ad300ad1f2648f89230d610a5e3b789d7052d1b2e28f86ca8d0f217458c44098de62c4c22886e916210b7e20482de85872c443ff82c281f703ec07f87a285d71a842c8426f84de1a1a029c13f002e1db428f8052806b05fc17580348f632b5456587ba8ad70dd42b5449b8b56126a343c46d0d4a2c54001868702851e7e58985bd0e8609d2272c9d509c91e460f5839686cb187c56983648ebf18b43eb81928eab2bc458b46f5875a1bb627a847c8db72aec3e38987148a059a2ffcb110dc218e42ff466f86f6000c0d742df894e0b7c33746d985ca137a36ac4130511100609a840102791b0e5898a8d0379091601684511621090e12282428b232c442c884a28d832b545698339162918d60168b108b9b09ec31a4045808a04d225ac5eb0969143628685cd1621119e3cf8b7b08cd1ac64638b1e8993132415b83108d57029c052867d161d17de1b785f71629177e09c85c30b3107360e68d5303421ab46968d2b16d635520e2cb0d007e071206dc0db162103663af80d880b7005402d41a9812a06a215ec2bd1639088e2ef8b0c80df088c037436d84460db206ac0d5163d1a4645e8b1e8b2b165458743e1818a0f82344cabb0d610c961ff89d9151a0c921a0c341161d114616f84508a2f0b9428b45318a622c7a338c82f163919ae3768b1c8cbf2bc458b44e5923a20ca184cb1f0612139222cc4f508b115f6179857c8a5f1b6c58f43459242208a0d7c1af1d8508e611c87328677007400c8192832f008c00f8192805311140148196804f0d14013833a80772c6401d865e87e707b42978aa709210a3e14783f28cbf0d3c2c4416182c20dea25ac75509690a8611e8b1b05422d1c1a24657963e1db42d2464b87fe168a1f1c16d02721ef439c858e835f3b141ca81ae86e3329c5868cb7161e0dc42868d531aaa18b41d7812082f72c3c2e1863f07c501b60bd8b10805300a40364385963a0ad42954085963a0efc04283848c872c742918375070918a6588827b028e011c5b3818e8bfb2d9c0e345e394e229bc588803d1631177e2cd86970269083610687328b8b239c58b4597962a165c3b483048b1b1bd458b44b59a7e2c4c5888d2b090221da198c9d7151a0cc20b7c96502de258a1b6c06f10c50d964d3829480cf00e41da40438086019a1b1c25304aa0d8c1b2836d02850d4e1a9876683531aec2f1414184f60ed40258141072d069e0d481a70675067e25a890b033d08362118b131a82352410643c59b061a9c6cf85fc875f1d1c0eb8b12865f13d44d383ae836f267c1e2406f8bd6108c6a488811b0a0cbc03781b68977109c25d41bb96221b740dd4581963e147c1fd84908ad3280c79d45578ad2052202dcb1503d20ed402d45539b221aaa293c7c91e951486041848689770b5418088e703e103ce58882d90dba03cc3c1879081e72c4436e82d901e5125e1ae84ba87930f2458641db934e236a0c9cd531aaa064c58884811626076c24b406982260522015c12b00d200aa023c047162100c6588827b006106de2f584231a92220410e8371108e35ec20a81b70fde0642000c7bd000204e227bc5210241137e2c984a70929135607b85de896b165c486819e89372c6453e849a88cf05142338440894b1d8c025449d893a155c13f8526890f051c3614361827e0e5a1abc36106ad0cfe13088d080ef0cfc03b833a88b3215c19d4403934e024a1c6cb0d04f621121acc30d0a7d0d361a6831485771f540a442ab950a1e0a0e1c349069e070a049c65701dd016e049805a85330ed41ac8766851b166c1d542638c5a1d940a442098ffe1a8425941c384d2098a0c0c609041105be42b83d4826f271c46941038e8612d2016c02d15d62c7a079c78309a900b6578802c81b725c40e140d58eda231a03acad30d1100b65878aeb07fe00b202bc27d10420522016c02d1619015658a86fd0d9d00b6016840305e2239c26580550f620e042a94055805a100c17888e700ea0be4147851f0aee138c06d861f162900b658682f111ce168c2658b1914ea137c374851f01e6298452e81370996239c17886e909be2c6453a85a30a3e03cc1c0837f15ce295c52e8ae314c21ec414087ff0ffa1fb43f387eb01aa2c5402b861f09ea268c0818b150f620dfc26582f1163229d40c082890b360154016848505560cec27c88570b82192c32f89170519040e0818ad30b721b3c0ae816f01860a642cd416f88b21db427b405785e21ec41bf8a5714ba298458c8a75162a187c24384a503020a242cd805709f217045698b150c3e18841b480f70cd504de0b784cb05e21ec424a837f14ea1ba409b81eb05661dac29b82890b3620cc0a687af0576190c13b80d482df2c540b784f515a620cc2c0858d0dfa16ac2c7816b05de0e322c6cb1507c105be17888e715ce) (ReplayFast.packedGroup 6 0x14ae1df852a8de322042f78172888f21bc2f784468c9b27ec50084d68a2b185428a45e794fa179a2bacb1d1576133224dc49b163113a64b8874910950d7658986f1115d0bae5888a7d05d508261048b1085330a641ae83b486a7221c46d429986a60a6225fc8ed0d4d059e0b3898112fa0522175c5ab05d511b63e984be88c7363c437444592da11541c48759097d0b6e15882da888311145bd8440841b2c546c8836f1b32086a0e0caf1038105ce0b988810ff61b2445241c19b762c3c65b8385041a350469f81c108c608343648cb709d2231c58f8b1b041a350469f85751b7632dc1c2850d0a1e0694443846d11ce0f0c6958d2d0ffe1b74326857d018a22fc2e5464d8e9636441b7883289d305cc44044638ece13a43b4878911fd070610686c91a8215d46dd88c7163e2c6c65b83850a1a143c0d2888708be239c58783c30266391c5888d2b0ffe1b740b981bb11021d9c3a580c50382329c2e583830bd61f5433e420d996e0e146a48463041a22043fd862b0e81083623185751b7632dc1c2850d0a1e0694443845f0c9a36ec65b838508c615d4286850f034a221c22f87ff09d234ac452887309020832326cb111a5a19323a0cd2b1149193631588a510e513a66dd88c7163e2c6c5878cb7070a1d9c407876911ce0b740998e470afa14041f0863f0c760704145815b067d118e2ba8dbb118e2c7c58d8cb7070a143428781a5110e117c4738b0f078604cc7238b1310261ccc3b3876908c61ffc24086dd10a221cc0628ca70b9607041178383199e193427487d50cf9118e5888d2d114a21cc6a98d5508c6329c2f54733870a35243fd88d11a5a22922baccb7070a23b43998d41161e22ac4638b1b196e0e144768d410bd20f0c01e85751a7e15f447388c88e67352444087fb114a34ac696862b11a117a65888d2b090217a2321c5eb10e634b424087411a550bfe116873283830f0c58e808b03820bfc32147678a1a23b428786a70ecd0e361c68b1283f30e140fc48039d02200a38fce81107114f6740853c8a5b1c7c29649038e3e39aa381c7030a5923ee3818e6a90c736c443141cd839a361a47cc1cd1b11002e0e6800a834306846c348ed83423622286c1a1001510e62868438888f143422345eb8a1a3612212c5eb0849108e2f5842282e705cc21248b59626025404e8099151a0faa1b8ca7d06e106464768b0e80df01bc0c846af8f861aba3f4c7e9162d177e39c85de80b7006402d41a9813a06a240fc81f1639202e0be880a8d731ae458f478395d62c7a38ccaeb163d055e0bb81568c23248430846178c2e1e0a029c00f00a5139643c84e4826f247409b40d981b21c62458c5af116a22c415e43718d4215fc4218abb13dd08e61388328841b35040e68cb702e60dc4106823885d72c443ff82ea86e317ac1b848c795d62c5a399c50f0e6508e611c88f90ecf221c0d24733918e06921f7cb151b220dbc28c438582e6108a127cb1d049e0e1211ccd891b0a117a099cb1b07de2c5c6dd82d31206002c47c876711f6143c6c38d7b15d62c3c58b880f163e1da42f5842304721ccc1068d2b11a216742af80c502662322481c1a10bd6108a480cb151b220dbc419446d962a363c236883291ff187c569879891fb0ac418a48fb9b222c54005836f0a3123e60058d890a1d1cae2de872a87df0fbc6dd82d28aa70e4c1d643ef8aa623e41f7800b0a1e36242be88d10bd61cca2a9c5eb0aa523e62f5842287df06840e686ad07de34fa46fc1cd1af6002c6c3850e8ecf363c58a800b0a32143c2368d7b1b0d154e21181a1001634ac11c8d890a1e36ec16943fd8a6e1d9a036c02d00d9055e0ab83fc882b10542a947938f262c42382cb1305361aec26b80bb0e091256250859309291d8e0f58762900f27ac4334007900e001a31ac4f513260f0c17283ac8b47168c31a46c58116148c0f786c48aa7237c2a948f796262a3414d48f5814a027c32e48c3802a00343b68520833f2a240cf44c5898a2c6221fc9ff09a500a604380288803164c2004087810e10fa2fcc1eb0bf1224658787391185068e6a081cd0016068c6c4850f16262c342f588911b0a117c443822b0a7614f473f8e690e0615c4722481f9576207a479c26106cd0dae48e836a90cf00fc01e84a2900b2c3c2e188130b591e0e30487c512e613422c1cb150ed2203c2c147418c562c4a311c931163d14164028e5d0a09168619d876510cd0e1658e83cb07090fbe2be8d2a871b2c3c31185a1029104ce5868083071904be4e183ee800f04cc098812f025a1d043c1800691e328b40b2480b8826202a476c2070b7a1cf2475cb11012e024453e85ab0b211f4e3e98259162917f61c1891f092105c62fe817091b7397458d852d0a76213c381435586aa0d4a38bc7171631234e58c803d094e0f0c172846891a32c4c69f848110b1231e1e28886917b10bc21b882c91770f242e544b5896a111a0b0c161035d103e25886e91621099e207826691730efc14646b98a3e0fec273452d8a5a397473446818d72015210ec5eb0439133e26782b70d010ea62f9857d07511f96381853b1cd20c343f2487795a6208a435c1eb16291e763ce886290b3352444041e58d16061e1e1828c81cb239c0c3402b81ca07940154851962e204c1a3484795d62c7a422ca2317c6288241bcb17101e1402419cd9d1b65))) (q (ReplayFast.packedGroup 6 0xc5a2e8ce9b1119173e43f871e8b1f166c466458d963e147445b456f829a09b4587454791b210a20c7ce4f031d15166cc826f9e763a647948eaf0f9e223475d8ed108661c3c43f86d11cca174c7278f4b1e9a152c23b8a4104dd14ae31884328a43031c1454513817602d41ef433190e60cc227cc873116513c61a2833e89272bac58f418f9206063a247c79b1e510dde35487cf0a9a22341bb447f904216d21c5cb1d056a14741c5447b93921c1a23cc695035100c658881350b2600c2232ceaf08d63adc7688ecd111510de589874308c910ce58e8e9908d63a8c2a2442f962a36441b78478885b15743e5442b8a3e1292214c88d0cee200a212c36f0dc90e9e0b38b2a86ef3aec36984ba8663366418bc36f0a9508466bd874082571e7c02b41198116151a083c021003e006414087ff00962c3207cc3a71db1037e72788fa819b20345758b1f0de61c8454686bf15a61094083812b019a037c2128107019a239c575812b161e0dcc40b861d13ae276456986bf0e422c6458f86f30e7203e458f884d108a04641b38211066223ca108c383023e2c7207cc2590b9e07ac2d2851f163a1f24307805709e203fc07e847304220c5a06fca1f01f219243fb87a904b2173c0a480df01da07ac5878b0d0a3e06c43ad840f0e72122c247411f8a3a138a066cae7084a041c0958ae30d7e2a3440686f3161e187c2de81910e7a268c08280cd0ea61224595863b023e0dcc3d9412b91fe2c3a083c425151a2c645758b1f0de621f4083838306ea2c7456986bf101a2c3c47f863f09fa170c2d6873d01da03fc02b4107961a2c6443e8091012a109456986bf151a1c844068aeb163e2bc45718ae70de6239c587861f11fe18fc27e85c302f616b409589a3020e173c4268377108910963908aeb11ce07b43b487770eea1bf421287210dfa05343bb8b190eea1ef43fa86bf151a20345758b1f0de60e041bf828908521c8437e85c3161d10a639e838f0b1e16645868b11007e07540cc4425961a053458c87bd163e147c2488691064a1484588412b8d7e20341c9858f08b62c44176851f118604aa0ccc17902760662095c73d071e163c2cc8b0d162200fc13d81d502f204aa1a3c0c5068d103e09c816d0eb50ebe5758b1686c714ac58e41bb96221ffc0dd432787920eb218cce5108550c5e140879284e7203c39d4185830a1634589425b8ec22c642378b1a815b02b458d417582ea14f2129c0c10ba1094658c8143047a00e2127c14511a234b201cc3c30071086624081e9914a21ba0eecd3f0e6507663af886e831f200c0bace5d1cc905c658c834911f905a658988130dba11fa0a7c2b10631051621288810ff61b2410e40dd82e22c4a068c86f0fa1031e16e8b1a80cf2c640a78b190786031c16e80dd06220ad458e806703da07ac2494067828a030c58c83c3018e0b7406e8311056a2c74210843b056e22f403380d113860e5c55d81d915d613b456a818f14e21a844f78a3102d2157c2fe416982d22c4c10f8af1151a0eb458784f5102605d20c7cb1907860b740338b1104f60a0c10c818f01f602240ee847a83b32bac58f414f8de61ba40a741758c4211fa0b4cb1d1576270c314857d14e21a843ff89ef0bb60586519857f02ab09f43048574829f15c4589414596320f0c06382dd01ba0c4415a8b1d055a108421d842d056e22f403380d103d20e5c55d81450106086413f827715d62c7c07d84ec828b04d40a782810ffe0864588818f011211ec0ee8144829f0e5c1a783490786055413d8219011208f40a7817503ba05120aac9c3162229c435082090bb627bc1d7885e81f714cc07d4145843e2bac2898169163e13b407dc5370695037606e851f15d62c7a06ecb1909f200f458886e90c4a178c1e180c705ba019c0688033069e0d2406e814b028a04fc251824f0502012c0f681eb0925037658c84f9007a2c4437486250786031c16e80670f222bac58f40d196320c541898693086e10ec156803d09f207a458883970dd21892033cb1904a6095411e831506260ac403340c7963210742178435086612b425480c701ba0e5c12b825101f62bac276853707fa2c6c16e831701a2083c069815481a32c64256836305ba03440aac55f15e21eba07dcaeb163d03760f58aeb163d031e3c180c7105207ac58f40c7883a03743b980c715762c74473877a818f239c06e8b19093e103c2588b1114e22c6c1e186a10ffe219c16e85891cba391c099846f0a7612b4254841d085e1dcc2768537086614cc18b825b0c4a0824063868d02c204a4757853915aa1da46c88d2b0d5a3d6c3bd84e3163a3a64186853f01f60e9c76c8dbb196e05cc25f88870f9e22342388ea30c62152c6cc8ca70bd503ee1c189c314e22c6c16e80c70d420f0c07d87710ede270c057871b0f720eb441d8b0f09ea27bc519862681f729942b78af10f6a13643dc83ad16260534191828503b20a240aa81c681bb2c6420784b10c4a2c445388209018e1ffc4e184a9095a10cc21a8429085e10744738aeb16322c443508867078613b43bd84e30a2614dc58e837f07062aec06e80fb011a2c6c18b825111d1037613e864d02be182413987a3022a037414984f5131a2c6c16e8589064e08f42cd83af875e053c0ba464d829215fc4154039807216220b2cb130e8a19340b247419166152c431836f08c5) (q (ReplayFast.packedGroup 6 0x179c3dc89730c12047451787a3020a0fd42df881f097208fe061823e83032aec35087ff162a1da456981810c9a03dc587430f817a157c05e8b1d06ea0efc58d8b110ffe172c06080c3022220a42c68b1486070f241e1849a81bb03742ae80bc8593219c18840dd81ba0ffc05e40dd81ba0b2458d40dd962203740168b1a81bb2c7406e83af023d0b9e4b986090cd6207c49188ba81bb0b9c58a8b0f15e2158406e8b1a85cf2c7458d802d05922c4206ec0bd077e203c17883750bba0ecc06280dd07250606053818085c32c3c3208340859317f405e42bf9ce61bbc4548870823f2c7c1ba811e856b1ab428685190a52051446e81210a7617ac1868d990a7e086c1bb41298d5a143428c8529028a397458d821d10e6366410d88db0f9e0c3429f86a90a9a12ec7a98f430da21c3c7688ebb111a10a41af87d102521122139c5a90bbd08ee00583ee83b307643ed40bb8846352405d822f069e178a034cb1914ea05ac03440ab8c5a1d94055420386961622042c9c3024e021412d42018e7220da015cb0d162200f41e184b1038a11a40bc802a83970b840e2c03d09620ab441640458be6011208dc597023612220dfcd990bd602e4439408f8a3e119a015cb11161a0f0c01e84b1011e166c01541a39b4e1f4c6d24157804600840564127813e028412d4101814e02a412d401b8032006c05640dd800202f65758b1e8177072c0a240ab8efa064a000c00103d62c3c58d8b0d01562c443748a710ffe1a842ed8001162a2bc408888cd163a02f45868b110ffe0444374862516320f0c05d40bd9386160c1b840bb840608040df40ab800207ac05540b19d46119421940ab95e22c54587880f163600040f68b0d01562c7446680c50c3e2392055cb15161e203c2c180b11632110c00081ed15ce0cdc1a28ad30c3e13c409385070f7a228c36d8305015624343e0871681632c341e18b1b162a2c3c407800103da02c458e837515e223341dd80c509ea2b4c30f80b5114621344b0897f071502c658a880f0b06110c4e181ed15762bc405d83370c3e049c53784e5060a193439c8785106d02162bf8688800300040588085162a15cc05e8b0d15e22c6c0008b190afa101407540b196221ffc3508a710dd2176c05840bd810a2c5458d800115d615cc5868b1905ba15f401e8289117a1242042cb0d15e200040428b0f16362c6405d857d017a15cc20280ea817b2c34000808515e22c3c58d80bb0ae62c6c0008b19161a0b74575857d007a0a2445e849081772b4c30f880f08861da45738b1905ba00f41e18583060a1f0408080bd017616dc06e826d10a60dac37a845510020442080c1271632141c25887a481d70f0c144871e81bb29fc53388f081632c443ff86a114e21ba431880b10c4902d61398b0e810b021400080b5017603745868b11163601bc58e40dd94e203aa042c001010a2c443ff86a114e21ba43188625015607142da82c9039102e60cb8120816302ac23f81c4810b2bac0008b1901622c3458e837505ce0212058cb0d16322c741e5803d0ad901be58c803d07960ad43eb8b81061d00065788ed902ae00040808e5d163629bc7ad8ca7161a11ac57584e50162028404f80b9017602d412d8ccf1aaa03ac5888d2d0afa05145878cb70b6e16f419b820b0f7235042dc8443047e36443258e991d5e36ec03781a307b6236429f867308520afa058cb0f161a00040808b1b15e2055c575823b029a08fc05889c315c6025404883ed14fe2a2426c84e505d618ac3728d411eb6017c2108573117e1ec43dd8dbb01ba32dc74c8ca7084635244408767097e221c46d830d1b222a242358ed91576397458d89c3161a3abc29f83031386333c35586550ca221ec39b86890c0d0c0e117833111b210a42388ea30ce60f6c69686a106e2179c30489730c2a27f440f8961079e0c0a210cb150b061da4569880f0c3e03dc45185971216141a19bc5b709e10c0e27a8474847f1e8406088cc84772c3c27287b910862aec4e18a6f09e21a6425b852513de27fc5008a0504fa19341b386870c2a248c3944157963a2c6c5868af1119a0dd40618829010904463b483e0810b2c743bd851d0f421084042410182022c6c01685fd1621037611d823f01b9040658e8aeb060503ae3ff86e90df100065868a6f00022c5429c81011576210c08883fb052215ac0ab8b1501d62c6a0abcb110ffe1ba435085e70a260582075c15707f615f457580ea8223000458a853913b2272c159410180022c5429c8b1d07f615aa000ca6f161a1da41fd87231576210c575877b0b020e041c1866b138600040ab82890afa2c6a000cb110ffe1ba435085e70a260f8425988eb0dee04044b78111057a181419b800109ea056c24285f31635160657585808e53238c22d472387f62c74575877a8e2f0fd438b46058c0a248434d471f818e0a320f4cb111a5618b40f4419f90e2067c263471b907e27ba383c33b10b507f618688191e76096c34181fc8a0b141475146f19a921bc2093cb1515a6049a372c7290e5e0ba41f646d39b761922198cd9106622c52364c6b70f7d1af6164888f0d790d3e2f585ef10e500e658c82dd069e00e2346c57d117d192e1c284bf0c1e18ac69585eb0419192625f8767110e1f9231bc1ed0a0118c658887230c6d183e439820c8bfb0bc42ae864a8247048c40e45e39b32) (ReplayFast.packedGroup 6 0x139458d802d1eb61ba43ff8eaf017a3cec5758f7d161e2b9c037834508d63b640008f29196e05cc0348d2b0d5a143458d808308b632dc0b988ed0a1e13d453a8041005a3d6c37487ff1d5e02f479d8aeb1efa01bc587846b1db2000479486ab0c2a329c2f5845f0192056c34a89d70cce1b8c251820d0456036c0c3801101b9036e722870301b610142c78e5d1d321f3c18680e51eb6284c50282bf0209039639b8a0114223d3415f86d281b7147c27140c99636020c22d8041161e18544b9815f07ae13d453a84e5005a1ba43ff8aeb00de0d1427883e30f7a05342d5817b00be0f7c06e85c101b62764203840514ca15e414684d90f761ec41e3853312c2032447740db8a3e138a034c069012a056c34a89d70a4a199c371844b0946036c12d81490656213441e80e5113622b421f8a6481cb391472e80e5080a163c74c8dbb0c91039628f84e280d30d143de80e5080e10140c3828d079201a2072caeb0a3e138a06ecaeb00de0f0c2e580c10dfe147c271408396362bac03782ed05e615e40918407172a1bfc2cd82890f76037413d81470105037658d8b8505e6000409184070512010401682f505da166c072806f0af21bfc03f86e91cba0c946a08aeb023a3a6416e8e451eb61ffc75780bd1efa2c3c2358ed91e5234ac08b815300821ffc37482f516360b7408b8d2b00de000417682f30af22bac091840705121eec29b8533170a11d41e38a751cba0c946a0802d13b2299408e8e991c8a3d6c75780bd1e763df4587846b1db23ca405280a70d4a329c0a288f901ba199c3718d910d4e27fc7a68cb70252065c15a415380d214943338149047600140a2821d032623e4353860f0a521c0c3e781fc810701f4041822480d329d427286e90ffe13c439c85ab05de01a206ecb0f0c2a0104304897300de2c6c17682f30af22bac091840705121eec29b8533170a11d41e387b1005a0bd42cd8a750dd2276453284d90dfe01fc19282dd09ca1ffc1a284f107c616ac02f859107be170406e885712c219543c784d082472c6c575806f05da0bcc2bc8123117e1ac2091cb1b00020104575806f05da0bcc2bc811d1d320b7472282f515c629d4272802d1eb61ba43ff8eaf017a3cec7be8b0f15ce0d142358ed91e5234ac35681170246248c144815b09e20f8c39c85ab1cba164417780db028a36ec05881530c2a19c414987810cc607820a9c25b06561922091cb1b15d601bc17682f30af21ac208bca750b6504164468f4d0409037619e80c986ae0d6c0a981d7050a071a05ecaeb0a5e01ba05bca1b143a0d9a058c7ff0ed2199c100406f962a1da4587861f101e010403780c511c901be2af8b1516361da430f880f060a2b4c2dc8ae7068a01bc58a8ad30b72187c40783c305ba172c37a83ad1246214c39c836880df2c6427284f10f7a05b439c84fd11461abc426883d124611f445d89a30c9e2b8c2cb406783d6147c1e0404196360104575821f163a0dd42be811d119a07b406080c500562c3c2c687e7162a187c4724041843e2c741ba8b110ffe00ac4668b1a80572bac10f80c1018604442c68b148003037405b8067163615f403782f5017a00ac6dd8ca70c56087c5e38ae315ce2bc452780010082041405b821f1636037457880670c56329c01580bd1b7601bc2be8bc715c62b9c527800100822c642b98520810b07e4440404185ea02f45758f7d1576270c7ad84e5108621f472e87b90192056c17486990a4a110c23d82891a8227bc5008a0508b628c45168a2f140e13d439b8085018a2c3c02086151012194c32682fd032a058a042c4231a92220447686a7110e08ec7578ed908d6233474c82e7010a14847228b0f196e0b4c33e853b045e0c34198853f1c9e063c7328ebb10fe02c2064c26d161d02de05e8b1d06ea0efc0338b1b0afa01bc015821f15d602dc060858c80df2bc40338b1b017a00ac0378b1905ba0324082cb190ae607142cd40c9843e02f458d806f1632019c2be802b0ae61482037c105043e019c58d857d00de2bac01580c901822322064c0dd15ce2b8c5e3821f023602f403382e7161e032405e8067043e15f42b985208193032434688ba8193210c53781371576270c06484c70afe1a244f78149022e1a6448583e90e721dfc3ca878b03c2202409183a6820b02f410f8067163615f4575802b06ea2334060858c80df2bc458d80bd00ce00ac58e857d06ea087c57588cd01821632015cb15088601bc5878345020a0bd422687bd16322c6c0cf80c102220a043ff802a820b2c543b4861f101e0c1406e8ae7088602f409b811b16361ce42af8001020a0e4c0c083c305ba2bc41d641818236270c58c8a6f10862b8c0c0419f8786110c05e855f101e000437a855310a61ce20c0cb190f8e1f041fa819e80df2bc40338b1d161e060458d806f162a1da430f880f060a02f458e837505ea2b4c07b8583041213d42af845a8413110c3b489c314de21e410088910f0e1e142bf871b029106065878b1d017a157c06e811b162a187c4078ae7017a000408280bd00022c5458d8375077e233419782e08237270c5338a7f10e1041658a80c50222200408d406795e202f42af830f16362b9c0828b1114e21ffc35086e90bb6270c0338180823b08fc466410593862c4453880bd0dd21ffc35085db030207ac5758abb04121394475884306e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc40b041d78846093a0e3c8f90d4d05d67ad8174838b1a84538864c837306e40a44181830205120d4cf5b084d067e1e185ca832f249c1b2400195e200020c0c5ef10b102160b985ef010905d608c8f5303e2109c088416b8aa2054c16b8f3a82633cbc09841678ac63d420b1c2310a9d05861188f4482a71b442a741318da23d12096cebd1da504a675d8542824708b428c411d8a1a143a005c00b0a1d04667be850a822f3df416a41119efa0c02082c08d091503ae1b9840e81cb058458e40dd92da13a206dc01304a5036608c8b1c8193024417540bd86aa0a6205dc131025a244c3e683890799016e006805a816302640d440a3885a2c7a050c2431629020e033843880df07bc40540698a8e2c6a033c1450bd500060008aeb163d00062af80008083064c198402b8112019a000c06f00562c4458d806916320004037802b16222c6c0348e450bfa3d6c346857d1a5a1ab46dd85731d5e02f479d804115d63df42358ed91e52020c05180b11d3232dc0b980bb00de2bac0158b1116361a3406480c103ee02843dd40c980562c440378b1b15d615f446440bb817603040fb807f0d06227c3248e5c817715f446440a381060004037802b16222c6c0348e450bfa3d6c346857d1b7634b435685731d5e02f479d804115d63df42358ed91e520bb42f9858f0b3615e403f8e990f761a0c44f80a11cba051432440a1848201f2041c00100de00ac5888b1b00d239142fe8f5b0d1a15f469686ad0a1a36ec2b980bd00822bac7be8b0f08d63b64052809f014e1a940508b0f008201bc0158b11163601a472285fd1eb61a342be85731a5a02f45758ed905da17cc2c7859b0af21eec72e8e99014e027c35286ad0a1a36ec5758f7d08d600040a288ed0a1e0b4c041824100f9020e6c880828143116c27a8cb701b605cc476850f08be0b4c44387030176029c04f80a5068a13940b68ae70ed2203c56986170f8a208c050847d0cf219ec3de8a13140a28345718a6514d2028c32340bb9b2236642a58e4f120605d405880c91cb902c6129858c814721540b340a18ede203c3e288ca810712fc4438703061a020c05380a501b5020e6cc854b019101a6346857d0ae60f0c29080eb08ea030420283f1063e15cc06388a7055a061a015ceaf017a3cec0208aeb1efa01bc587834508d63b640008f290ffe2c6c0168f5b00562c6472380390786070416e846f196e0e14034837512461a3474c8d2b02e6020c050876f13ae199c23c84bf1a8236ec45288871cba1c0c3e780bb061a22343b2853f1d760cc4354852a814300047948041161e02f479d87ff163600b47ad802b1c8e00e458c83c305ba11bc65b838500d2248c1ba8e9900de1a346958173010607047578aeb1efa11ac76c8e5d0a760c3429f86a90162214c05d80a1014603643b483e10de903666c884bf01b636646dd888704dd02c60008f291db23abc020846b00d20dd474c8b1b00562c6423781c11cba14ec186853f0d522c3c05e8f3b0ffe00b47ad8e4700720f0c16e8cb7070a248c037868d1a5605cc04186e915d63df4136873901b2169c0b58a4f0eca028c1c28d2b02e623b42ff8d41114a21cc6dd80b108be3644106854481b719f465b8173194e17aa05dc0011e523abc235846f065602ec6dd864881b33abc2358f29065602ec6dd864881771da4407861f15a61abc364805681073abc5758f7d08d63b6404f89730c2a102c14984f5075a39746dd81110c9101a658d802b16320f0c575806f0b96030406186ff0a3e138a015c041163600b47ad86e90ffe3abc05e8f3b15d63df45878ae700de0d142358ed900023ca42728a7515c6020c034862b0ae615f445f8dbb0162116c27a8cb7070a00ac74c80bb00021ffc58d806f00d215f445f8b0f008200b40158e99196e0e1427280b11b2236ec3158f5b017a2bac7be834508d63b6404f86ab194e07e444084bf0ece221c06c806f00d236ec58d80830afa000445f845b196e0e14587804109ca02c431586ab194e07e444084bf110e1d9c04f86150ffe00b40158e9909ea36447ad80bd15d63df42358ed902f6036a06cc37309e21ee423c80da817702ec3b7869513ae149423c825b1a8239746a4888101b2116c1e18867030e12c420282ad07e20c7c18d40d99c8a19247a58f4d065628fc2d780d8817700043ff806f0afa22fc5878041005a00ac74c838509ca02c46c88dbb0c563d6c05e8f3b15d63df41a2846b1db23ca427883e3066e170c72e8ca7065635046a48881097e1d9c44388db061a14fc35485d30da21c3c7688ebb0a8e02ec43586eb113e1924444869081b7397446d8d41061a08bc05d80dd10e639146cc80c8805700ac46640c99e523abc29f86a91e763a64137854700363aec20583e680d3020c53a804109ca2c6c0168f5b0dd21ffc75780bd1e762bac7be806f161e0d142358ed900023ca469586ad00d20dd4491838106fe3a640648ae314ea1ba43ff8ae7014a027c4b986090c2a19c41498ab509ea268c06d815b0d2a275c2cd84a3090a0af444b84ef0c8e1f7459540db8c2a18244b98a7509ca1ffc1a284f107c616ac32a85910f1a1342064c0c9012a1a5429286670896128c12d832b116239740a28e450da5032653a84e50dd21ffc575834509e20f8c0a685ab066e1bfc177805715aa0aca034cd2b0d5a020c0208ae314ea) (ReplayFast.packedGroup 6 0xde2020c131081601043b789d70a4a02c4280827d0f2e1e5426640419e5211ac58b8aeb1a7e0ddc0ee8eaf162636ec0208f2908d62c5c5758eaf16261bcc69f8dbb0ffe1d2c0e388870e060d643548e5d0f9e223425e870f02a604640f88111061a0d5c3ef40419a5a229472e853b06b21aa402081550be20a1419882e10c5e221c434818f03d209720aac8531e5211ac757827d031a0dac0e388870f9e223425e870f029e054c18581191d6e07c443481110c5e0c3419887df0e9a15a4269404188d62bac58988131d5e2a343798d3f04da0d341e58645038e09f444380b70f9e3cec197816b02be0102098cb0f162616f43f085ac825f0554283403585ba0eb41918321006a0f6436c40af962e000469f8d2b0d5a2c4c588848110b223e414b8a8d16361bcc0e58b190382391c6dd8af115d63b641c18375161e32dc7578b1d1d32204c0de834506be2294235827d05c2221c3818359031a0c5c0c784bd0e1e10440578b1700022c4c5878b1d16222a3437981bd10260d7c0c6827d1d3232dc58c8b1b15e20b7476c8aeb0b8a297424f8039025e2c7458b87ff00022c4c3798b190d422aec0e2860904dd04be2058f2908d63abc7238b17163207046dd80011a7e34ac3568b131622120442c88f9114a0b84443870306b21aa454686f3037a364418b818f097a1c3c0a98131057a04ac3558ca707b502be01c840b03262c745888625138604bc55d81c5015e182415a813883273ca40a9811903e2044418687df0a5e3cea0c6c8130ed21afc3ea887682633abc72383190a0a3adc1858131061e07c40888337060208cc2848894805734b4015418b861e011e19b83ce8057011c58b80011a7e36ec1ed8d530676064c0c6818b005508de11b8eaf1d6d072e58b8b19079a0f0c58d85c515d6172c58f80c10186072c58b8b1916360f341e185c50b96031406180c115d600045898b0f10261ffc31b869083972c440e586ff01a90f4e5788b16879f04440f8c5c503e106fe58b80011a7e34b465b88a503ba2c4c6dd81be879b2bc458b41bf9b2206fa1e5cb1301221cc216bc86d05ae213c43443c9837213421e0c4f5161e187c44843bb96320f0c01e82dd0fc50ede0ae82e2869b2b4c58984e10c3e20c413086af0f3105ae794852d06b205aa146cb1909520d32095cb130dba204c095426f899a201c146412d897a09bc09641b98c8e06e210ccb111a5608621afcb130e8613aa18bcd91162a0d7c18b43af9a560e2a0b5c6a91e5201a40b543a78e8e135a081cb110b5e1d0c2eb8102871722941b240298942051c01485f48207040c588406783ae34fc589822f00cd06fe0df879c80cf019c3348860837f06fc2f88860849f270c12741038b5e040a1c4cb130dc22a340de432f9e52096c195832e86bf077469f8b13162234ac24088a510c107a623587f8817308bc05c41d9996e34ac45281e9017106fe65b8173037e2c3a05cccb7161e21bc05c82ba8203055c080835f03b10df62a585a106c90dee1ce8f28801723e40054377863623e21b2c4f9062e118c431435f82ae006c40841f996262a340fc41758e1e22740ba433d867610ba096c4bd025a11ac19e435b9db21c3c2088163023207c4088830d113a14bc79d4137826e09b215ac2b516390d5e2978f3a86ab01d40a442a787f60a9a171c37d16250b5e18c850484bf11ac1714115963a045413e84ce82d718bc25e870f029e1f7c185816b1d6e046443481f100360444205830c84bb3adc387830b029f3ca40d4403b8076097c0a7825c835304c40b5811903e2044418681a905ae3cec306434f8cb60d3a0dec3f9174e06f21a7c659052509c61fd827081bb09f43a780dc82eb10440ba434b9db2210444e433d9d3621a219bcf4f0621089e3e7888d097a089c2a6811903e2044418687df0e1e08dc76c8eb715e221a46de8874865f223419741758aa205d217ec2fd111a12f4387841110da21a475b830b113a154408c81f102220e74186432f8a9a12f408c870f03e21f7c18681108177049c08080ba863f004400a889881b7003406d4181884606040eb431b83ba0e1437841179eaa045a0d4cf5503510c467aa8416861f3d4c08b430d9ea606a2184cf311e7d0c06797856485fb394448141199eb60462094c8e102510bae470853e85cf14f429f42e38a7a1502170c87308bd0b5643f8ea4836b06d458d421187861c7a042c08504210a3634d828c81d71bf4075428595a60a12116c22d163d0afe4068b16847f130411f42bd95961b0215dc4470969072e0e58b188193025c064405b8042016a042c0850c85020e0428d41045e190c58988b30bde020a15ac83b0ae9082616e83b704110a6612c87be851b13242664085810a075a10fcaeb163d0846108862b043d02ee7388e730a9202ec1c482bb1655019e0338d98850b1da43e186b7061108e658e83fb0a720a4411c426f824e0dea129c44f0c05093e5198688825b1cd409642438fa6182a11fc4d909961fc2110c221098508c61588477087908b62ae83ff09c5087e6bd8d2b028a360c58880830416087a112c6bf10361caa10fc54b0d1e35ec3a0854b0bee02aa106c05f00ed034603480d1111908261e983ac840b07b40f586ce84030b8c58f41fd911a10a40ab801b1022152a0fcc0cb09c103466bd815700360404408874d01a107de03a857e82c3)) (q (ReplayFast.packedGroup 6 0xcd419f87bd02da13f437f813f0a3e0e5c1a8821f04520c121aac6b714260d5219ac2810c3e0414365430d901e2c4c47f86bf151a1bcc0f184d70bca04e407f855684cb2c3c07880010ace13940fc833e841f12b413f851a840700d409f851f07d20e5c29a81f1041e033c2c481c3095a146a0f8c0d304ee09fc101405d806a0f4c586813f0a3e0fa401c8441072e14d41ee805d08c2014c2ac826504fe1a8a08cc54d02320c34088c11103e10b96172837f161a07bc2cd42e58e322c5a154c827162d043e0f7828881e30e0c31140ef8a3e0e5a037cad3052900b6077882705ca29443f683c3161e187c062863507060044588806f005a2c4c36e880d057e2b4c0ed8621021e09f431c80bf07bd03be037882707060dfc0088b11005a2c4c36e880d01de166c0ad82bf01e103be1e182e500e6209c1c18011162201bc0168b130dba20345698a570d6604c407740f1961e187c58986dd101a2b4c3ea88ff025603c427980ed06d60aa215fca570d6501ce27a8991075901be58e8375108e2c5a008cb1700de004403982e50786197c587880f108e104c36a859b02fe15f437a826f00be2c4c42985950ba901be58e8375108d0046006845116260afc01e84a705ca09ec0a383a7162e0dfc14483810f5a1bcc26f86cd09b201ba006c65f07860b94006801102fe030c26f833507590fbe6a08b130002237a0e6cd41162600046bd81cc806b00d4586411186760442097c33b163e157409743ed867604ba1f5caeb163d00ee19d803a83970cec0e540e5867603920c5c33b031505ae19d816a82eb0cec0ba432f86760cba08bc33b022d0bf619d82fc82330cec08c435b86760d6a0a7c33b029d089e19d8226845b0cec11642018676080208fc33b023d028e19d80a287d30cec35c43e78676195a1f0c33b0d61035619d80d487af0cec34843d3867614c21e7c33b0f410f3619d88c887970cec29741fb867607ea1d3c815163d0e2e19d85a4870f0cec3dd437986761dea1b9c33b0f550d8e19d84e286730cec19c436186761c4a126c33b04990be619d82f8865b0cec1964357867613b2159c33b05650d4619d84e6869b0cec248412f825e2c7a0ebc423097e24040eb81a1000235ea19dcaeb162d0cde58a880f0c32137206cc57d04f607ac28f84a5026e15cc45f86ff01b10cc6144807f02690c8e2aa851a82df18544b9816e80d73abc235886480b301ac02c4321962200dc3144319894a363a18bcb0f0ea22c52185cb0f162a184c2c384dc810302041c3417d961e190418540298a3e0ffc0298b1102fa00a2007c00f00220bec45c4029961a2c4413d802886271ce43bc8138861f0414239406f962601bc0cd815d074d0c2e58a8b0f01ee100a0f3c1e706c10aae28f8ad50bf20aaa180c52306ea2b5428882ab8cca2c52154c805027105fe0bf80c30cc1012e58982ab02d1007e00c801f0042012a043c4a1028e021c2fa40d9826a17cc1544081810203620aac0011af632dc18d85c902aa218c31581d8820335ec08041c5838a2c4a05cccb701710b9e587861f11221bf426a42cd90fa19b215ac7bd05690ade1c1891b0b95027658a809d0d010ad62dd85de855f2c3c30f865d052a224214ec96d13460a4a137c3c304bb224c39341db8c3e076c3928964820321a408082d684932c3c58a861f045e05ec1664055962a2b4c14e8054845f2c3c58a861f02f60152112c3ff05e2168c58b40f5951a03d210fc25904862c5210cc57f0c72052435a846c839f266445d41cb82d63cec22b86b8838b1d742ea41c1813e08920d1cb0f10361afc0c8865c81e32c4c3cf80f111fd00060008b0c81270ecc27a809283272c64723846f026614ea0c7c173162634fc240838a831b2c74157836282cb025c1e54155996e2c3c6bd83650a9608bc0d184f6826f147c461400180022c5a097c3ff0d61039628f822c80771f7c01d40af95e22c5a033c0691cb9011e175867705cd010669f8219162500ee187860d008d00d658b821f162e0004589803511562c3a01acb19015e00f458b800116262a3458d846f0de6072c0e08e4707a63b641e182dd17220e0c1ba8b0f196e2c7474c881300762c5c0e583d306ea2c7458c8b1b161e0004589881306fe0e041c18b9105ba0f0c057803d151a129c1248313056e00d4061859b0af2056c52e8a610d8e09b41e5815d080100ee25880390b1200ec0b8888306a20adc0208b1916360b742588883056e0f0c01e858906a22c5c0008b13161e204c74c8b1d151a1bcc17489c31576019c1ce8b1700022c4c174846b15d632dc0ee8b0f10263abc58c8b1b05ba0f0c76c846f0de607047238d3f1b76031439c83ad194e214c27a8e5d0dea145429d81c706b2221c3e7888d097a039455d89c316262a340de835f038903960df862f10d23adc185835a80cf019c5898b0f10262c7440286450fc204ba033c137149e04c407289ef0d3e04ba020c04116362c641a88b17161e0d140008b1310260b741e18a8d0de6031431f83ad194e0dcc27a8e5d02aa3b64794846b1d5e2c5c58c81c1163611bc29d83590d520b741e183ad09ea2b8c5758001196e07745878ae71626204c54686f31c8e34fc6dd88530d8e1bd428a8a4f1b22071c44387cf111a12f4387814f06163adc434862f037e152c0de812b00ce2b1c0b2868482ab1ce41f581cf0a4a) (q (ReplayFast.packedGroup 6 0x16c37f841f0dad00de10a80d9017a2c4400e804d0642074401b84ab024a01e207ec1710072062a066c827162d026e04d8493162d032e2cf8b0e81371afc04d81ed162e07ac56986cf161d026e58b80cb162203f458c820f09ca2b4c04d8b1b0b8a2c3c15a809d04020332065c0fd1632083c2728b1b019621f406686fd0b8a08042cf8b0e8197051c586880d013603f458c820f09ca032c35f8a8d0b8a04e428f80fd16322c6c54689d7019a21c41f483fb04a504e619f814d027204dc1eb828903220594586817703aa2c3c2ef82b50ead05960b28b0e8323203439e85c3161d04e64068001013603f458c820f0d7e2a3419f8165161d03f658b8af1162e2034379809b16361afc546820f161a0f0c16e8b0f0b8a187c1388191161e187c5698b0d078620343798a8d041e00fc01486f504ba214c0d1813901d61bf407e88ca83230ecc41283ab04ce214c426813901d61bf44658191018a0b2c17b42a98726154c141c02908b509c6587861f101a18fc2e1817b0aa600a4412426789ea11f20b3c2dd0dea2e4437683b081372c3c0b3820f1242026c04c8b170eee18ec3ea830c82cf000428f861d041e248456986bf161a2c5c4068777102e1efc0f582590f22051c5888b0f0c76059c187426582ae006c0a0424f8fb60172123cb0d04f6083c2358eaf0a3e35ec2e68e9906b21aa408c87df0e1e12f40fe888d0b92055c00d8318846f083c2358eaf03fa040425e806b046e045a122c00116222c3458b820f048a147c1fd8267026e0f2c58a85c515e22c6c2be85f30512116c587834d055613d430f8205143a1cda122c827162d089e1898b0e82530bac094846b0ba1089638883db1629088658a8d910849083e5868b1d0b8a083c58d822115e22c5a110c8cd06ea030406186ff031a0352107c827162d080e46e866f048d022e36281370bd9020658e808b0a460dd41df808083f32c4c37988ce83ef36ec2a541e3827e08840f3418b83d610aa09dcb1104f604ec36640658b1e01941c5416785022142088c309031604441bd81670621072e2ae8b0d01b6072a03ec07d1619072e2ae8b0d06ea148c007836080fb030403e40d9961a000406c41a98aba089208bc33b0351025e04b809103f1044608b81108383266419341bf8b8a089a0dec2e7162903d607a8b12817302e458641bb856e1c220d3c37100690666458803483270ca401a4015802600541c0821082ff0f44107409d812a0272023c047163505e613888a082b306f4589412b85f605fa08ec1bf1619040e081803481ff093c01a40f986fe0c7a077c2c3006903b63388034819319ac01a409f83d60cec3b54085880e0cec2bb405d85ae2c6a029c1bb00690126064803480870a0c586403f8706188a016c3c505fe0d4a014c02906fe0aa2014c02906ea1c6458b40298552004658e82e5074a031407c8399074601241cf80f1162e2c34061859b161e056c3ea8b1b002203c41d28b0d161e187c58e87d515a62c5c2cd815b196e030c6dd82e5018a03e41d18049073e00b4722803f01e22c34587861f163a166c0ad80c3162e0b94062804907b200a402483a5161a030c1ec8b0f16362c7458b83a30086168c58b404396262a340f1402981de00a403a88530dfa03fa014cb0f0faa2c5c58980430b262a34379802880872c3c5698b1716220e24095403f89ca056400080ef074e21f437d8043163a056c3ea84e502b239742358eaf0d5601d442b80530df621f4048815b034e0b342e18599162200fc0cc40539a82014c02e815d080e162a02ec09f15a6187c13d826480a700046bd838503420c6c1e28887013e0474169887d01223a645888d2b07c6229465385c7010a136442e81ca808713f40a4804302921adc13d826480872c442d58a750fd60bba008cb1900860f640088245162203b40ac404396322c345878b1b163a1f545698b17101e166c0ad80c31b76031402e8b1b032605e401a827b163200f437f84b1027a19fc2c4805302e2010a0c9ccb7070a00d46bd81a11d5e3a6458e846b161e397458d819306b22c642378e470faa2c446958173078a221c3e7888d097a080c03588690c5e1bfc09f851f072e0d441148d8f0b92152c1be8633114a07046a0405d9626056435f86f3151a1c844ea88531456179420681f700b9080e38782b91632053c1ce81751e7610341e98202850b052435b86ff027e147c1cb8351043e08a426d4265800215cc10a8243843e060a0accb13061a1afc546835d0df903fe279813881df056c58b800109ca0cfc37e8335106d00a60b48b130d7e2b4c30f880f09ae17840a4828501fe1e6426d827b0eee056446a8028805b0e945868b0f16362c7458b80c3009203bc1ec8011005a0914588877701da07e437e40ef962e0e94586815b01e22c3c13287d501860b94062804909ca0e9c3bb86fd0f7a05b427e82bf048604fc07742bf874a2c3458784e5162e03c402480c505ca030c0ad8265074e1ddc0b686fd0f7a13f40fc87d50c3e2b4c37f813f0a3e15c41cb835114ea08a40c186b706aa05245328a0d00e903b658b880f16360914204879f15a60dac15f827c80972c3c4078b110f3e2c4c3bb861f053a1f5456987a701da0154429806f06d601d44d8897104fa18e402580fd0f2503b65898b0f0b86201413a80ed0c710e9e2728b170c3e1f54407815b106e) (ReplayFast.packedGroup 6 0x9b440285c30dce042437986450b622b9c5718b1511b201a425e870f07963cec19787df0cf6149c08c4045852e0ad2015cb11161e006c58b8ae7041e11ac75780071a7e026c65b81dd038e36ec44383850ece2b8c40986f3019a02bc76c8b1b162a2a34586815b13ae1aec17485250ede0a6c17180b11cba16f406e8ca7023a0234022805b00563cec74c84b1014100ae00d8b1705d23ca406680af1db23abc58780071cba32dc1c2809b03ba36ec3b38d3f038e221c46d86f30ede329c08e88d9041e11ac02386a913ae02c40a5852515c62b9c54686bb05c60374409829b0b7a056c5888b1b1b222c5458680451e761ecc02d8e9900ce05ac19784bd1c8a1aac387803d0462053c0158064814339140b5408d83d62c52032c05d00d5016e1bc84050b1d011601a83fb0a72011419d82a6808b05e4148869b069e1e540f0401b819a026c58a8b0d03d6147c3b1805b00362c4410b83bb1635006e0038b0f151a03340228b170de60564107881306be0e6c6bd8cb703ba026c6dd8221162a0dbc69f81c71b22172410d805b1c8e037c58c823b045614b41e58f3b1db207ac5868b1b1cba00e4237862f0816173c12f801b03d21c3c208834b0231016e0038d3f013632dc0ee81c704762c541b78d911af6172410d822b019a01146dd82210a5a2c3c58b86f307963cec76c8b0d0a3e1d8c0f58a8d041e3abc02d846b1636056409088dd0b8a036474c83591cba236403284bd0e1e104404682fd0fb6329c25a408d841e11ac7578dbb1db20dbc58688d900ca12f43878ca7029e02e4127806a80b7001c65b809b1a7e34b44528b11162a03340228dbb1cba2c6c1e58ed9161e016c0ee8d911af6172458a836f1a7e071c10d822111b22c340f585cd1d320344107846b1d5e12f411d822b0a5a147c13281290e1e104479d87630b8a296c04687d905fa04843ed8ca7096902365868b1503d6173474c82171af608841078f29029e091c035885b067a017202dcb0f019a011458b8ae701362c541b780071a7e32dc0ee81c71b2235ec2e4821b1b76088428f81eb161a2c4472e88d9163609ec10a8259090e023410b823b045614b41e58f3b1db22a34107885d1e522b8c1238f4b1e9a23043418a43148228fc4b986150791013e383842e803735ec43482d51d32006c44a404595e22c5a020c687162d006e2e680410fb5001e066851f162e026c58a8b0d019a00043b185c503d62bc40038b1902fe0f0c58d803905ba01342548009018600cc3858693035a06ac1a4823d009e129413b80fa80132c6416e83c3002a05fc0f586ff07ae0acc144853703ce070c1fe85890412034c06786ca800f026c58a8b0d019a00042e28007026e0f342be8b1a800f0334000809b162a07ac2e28af101b23a6402d801b0006083c2358eaf1b763b641008f3b161a1d8c6bd8d9106de048c69586ad03422404443822b1636397446d835901fa27642038405000e03c41088e450bd21f3c110888d02d618bc25e839d0fb2080c1ad40078b8a026c58a8b0d019a000402d8b1116362bc407e832505ea1014203859b0f5e2c3c6bd8d2b0d5a06844808d9106de048c6dd88870456236c72e81eb01b23a64107846b1d5e2b8c57382011e76049456a8ac70f620e0402281ad035606740d980a10496114c18e825904ae0a7400380cd080a2c34203859b13b22c3c001820f083210743ec849704fa0a4c27a872700122122003cf2900f23d2c7a688c10a4e290c52081b9000d049606680fd080a2bc458684070b36276410785c501362c5400081eb08d6036474c8eaf1af634ac35681a1120236441b781231b76221c115876300b6236c1ac8b0f1cba00640018ed904023cec2f4822100d212f4092820f08d63abc586839d0d0605ac310826f1c89049603c8f29024a1f6421840fd841e1714066809b162a00040f58af108d6036474c8eaf1af634ac35681a1120236441b781231b76221c1158b0d0ec6016c46d8359161e397400c80031db2080479d82b30f922b5409c88570bd2088403484bd024a01e41ce868302d603f4310413981362c5400085c5019a0acc56a81eb041e1f242358eaf04023cec6bd8a8d06ce25cc13e86830d6a123c03c41259cba2c6c7578ed90b8a026c58a820f1e520dec4e1835b0fb2080c313862f01fb13d41508e4481b32c340798b1a80b7016c010885b041e1714066809b162a00040f58af108d63abc6dd8ed904023cec5868d7b1b220dbc0918b1b1cba036469586ad03422404443822b11b603cc74c835900f23ca44e187d91af634ac35681a11202221c588848102ae083c2358b1504023cec5868763161e32dc090817304420bf42178ca7041503ce1c588cd080e12ba03ccdbb0d5a068448088871db20d6435481190fbe1c3c25e8069044232dc0b9406583d622342e78e990c5e0e2c1ba8e45080e1014108405b841e1714066809b162a00040f58af108d63abc6dd8ed915c62b9c37982011e762c343b18d7b151a12940a18141076a0a040af8b111a561e440d8829f0d5a1e4c0d0871d0e7e1d1431c81d70bd2096c143888705fe0884079852d1216141c7948b1b1cba236409486a9065e3a641c5840500c9013658c83c300722c54000851f0ec607ac0b880fd04a20ed413b827f0f22079c02685370a6603ec0f883150d260ab4198404d9632147c58a81eb06ae)))) (q (q (ReplayFast.packedGroup 6 0x3b642e28b0d06b601ac04d854b014236ec0038d4103022c4c0008d7b0442083c5868cb90faa098c1b2821d008234aa050c0990105026e72e805d196e001c5898827011a17146a08b0d013608740208d2a813700541078921012a0414308800716260004413808d03d636ec6bd809b0dd602ac587842f0faa203c41b8ad30cfa0a0435b829908e5026e6dd800716260004046836f0fb635ec65382bb1b222c3c1078015194e0254308808d1242209c6dd85c5000e2c4c0008d7b1a822c343ea8263082a010469540998dd602ac1b2821d008234aa04ac0150c762c3a046c08d14fe083c00a8b150c3a024437e8921178e2b8c57380950c762c3a04ac095101e2c3a04acb1515a6078422e87fd142611544b1408d9636001c6a0820f002a2c54653818115a6187404886fd1b1e24842358eaf104e36ec5788ed915c62b9c2e28b13000235ec0e68b0d161e18ec4078837066e0a7407b83690c22397401687fd0176015c2d7808d041e00544908ae315ce2bc441385c5161a210c343845b06ea00a41d681c1078613140ca8ab312e20d0a046cf29012a3a641ac86a9011a39141e182dd05060eb204ac375077e021423a408d9b76073458980011af635040c083c5110e1f3c2e4820f08d63abc76c8b0d03fa12f4387814f00d621a43178154811711ac4624079962a186431d8b0d000e2c4c000827b041e124c0a880990afa1bfc03a81ef021e0ea417c84f515aa248407b82ae80eb05442fd83d7007e041202dceaf025101562e7825e8087229465b4037808601042ad8036809f329c0da4037800207ac588827b006d00562e28b0f02da005404a8055104e001c589800103d62bc406c8e99041e11ac75781cd161a275c28f807912020fbc6dd88870456006c46d83591b222c6c0208d2b1cba080479d836f1db235ec6a08075194e051410e82210b92013c03488d91c8a12f4237870f03b210443ed805a80f3000431e880f0eb6232c12c81b080eb083c2358eaf000e2c4c0008d7b1b7607346a08b0d1636010469586ad0eca21640168359078a221c0938e5d04023cec76c8d910442172403488d9097a1c3c2088cb7114a10bc02dc86d05fa3ca411b404f800e073458980011af60f1444383ef05a6083c2358eaf1b220884034862f02d612f4080839d00d605d2022c28907ad010600081370afa0f3200dc007162600045868b11026e0f342be8b1a802b209c5788dbb000e350465b831b162600046bd8015162218ac69688a506ca07341e2888705fe1ef439c816d041e0cfc27e8b1b029a11ac7578ed9161a15c409b8e450dfe0f341228b151e76006c72e885d02d63a641ba83bf07ce1b14045847505da0b141334015904e2bc46dd8007039a2c4c0008d7b1a8232dc18d83c5110e0bfc3de873902da083c19f84fd163605342358eaf1db22c3472e8015041e0cfc3de84fd196e01040038d410636013a00acb15044207ac10080d91e763a6400a8b15104e001c589800104023cec586851f0ec63abc72e8d7b15e236ec0e68d41196e0c6c17f83c5110e236c11088d9041e11ac023836f1b222c6c0a68ed907020a2445f86ff03ce00ac12a80ad05fa1f6c65381d8802b0f5c06080150b963914022404f9cba29d44138af11b76001c0e68b13000235ec1e2888705fe2c6c0a6820f08d63abc76c8b0d00360fec20384050dfe3cec144859b0b1e1db403e85cb039e3a641c382410786044c6c78e450c6617242a58045860605aa00dcad3101e2bc4413820f161a006c0038b130002147c30f8ad3041e2c3401f8289021e1f5409f835106aa0e5c11a804480370f8406a820505da284c00d4045843e136a020ca7516360534578882710ba29944ec804113b22bc4413820f161a03641ba83bf023e0c040f78475162a0814506826680833a64015880f104e001c58980010a3e27640a6820f161a2b4c30f804115a62c6c0a68af1104e083c586810f0eda08141768a0d003501061f087c906a20e0414487d5050a04fc03a8397046a2834121402b9e523b640038b13000235ec6dd81cd1a820c6c17f83c5110e236c107846b1d5e0d64354851f1cba2c3458a8d91044208041b188bf0b92236479d82891a56079c4528255046e01e4027886c8037099c22d4007841e2c3c00d8035162e13941a285c5008a00ac107846b1d5e001c69f809b196e07740e3801b1b76221c1c28767161e2c5c40986f3019a02bc76c8b1b006a2c545468b0d00820b7417982ed1c8a15e42e2805b02b6149414d859b0512163c72e85bd039e3a6411c8ca71e7604740b5405b85ea17140038d3f013632dc0ee81c7003636ec44383850ece2c6c06680af05ba39143818b1505e60bb42bc8a8d00823ca458b820f161e0d1401a84e508d63abc3798ed9161a09b439c85df0b620d743228ca7023a037c02d85c5019a026c58a80af16360bcc176857905ba39145468041041e11ac75780071a7e32dc0ee81c71b76221c1c287671db2276450783791e763a6472e816a80b729944548e7305d63974354862f0b9e04b4387814f00d621a40798e988057006c58b820f161e00d4272809b019a02bc586802b04da053472e805b1d32036c04683ce80b7006c58b8035151a083c587834500561ef442e8f29015e3b6465b83850136001c0ee8dbb0ece34fc0e38887194e0474296846b1d5e0d6435484e50e72) (q (ReplayFast.packedGroup 6 0x2c3c58883890aba2c3458d801716222c4c58b86dd05e22c3c1e180c30e4e03c40408813000a007a015c0650075007e3cf882e801b2c3c00b8b13162e00341ba8b1d068a007c0a68375163a00d458b82e9067d007e0068375162e2c6c58680171626008c010823d0512056c00f82b10a2d0036097801716262c5c58d865f161a2c3c409855d001a1bcc0f68023004208f41e182f10b9603142ce81e116220a0428b82a5030e018c366401f963a2c4402480ef00a609840cc400d962e00fc1ba801f0a060dfc0f6855d161a00342bc859e803f2c4407780530331005e586808103522c6a009c01700262c4c13d84a7007a164c0cd88d70e8e0eda00dcb19093e05c200ccb0f162a187c407847d0b722b4c1828853109a03dc39c889100f5005658780011632005416e8b1a802b00dc00a83eb00022c343478b190786001c6a0801f162234ac1ca815f0032006c0f587551b1e087401585c50755006e00c803707d6000401a851f161a022458c83c30b8a006c01f861f04de01bc023814d00661bf4071883701d218ec0d880ea808f083c1f58b0d00022c641e18035006e00642e2801b007e09bc30f806f0faa0e04569880f02be0a240ad828515e20f041d6401b95e20eaa00cc037101e0fac00080350a3e2c340448b190786007c58886e90042006406280c3018200a402183d7059e156c1d0828104d6084c02c860100a2038400d8269060e0fdc38a4043961a0fac061802900022c64107876d0eaa239c07c804308b500ae6dd8b0d16320f0c014802a80370fac0008b0d01122c6402a8001027e00dc1f58b19041e2c3400d81f309fe13ec3aa804703c9015600d813f03e607fc111837f080a171417c401b80020fac01b801b1b1e04fc40780150d1e36ec5868b190786001c6a0801f16221ba4695839502be2c6c02a828115e232dc452802b018a030c06082cf0089015600083eb006a04fc28f8b0d01122c641e180210032084c300832304d2039c58c80c30182166c02280f900e2156c146870080573b64794820f000e073441988871c8e39743e78b19163611bc58681330e0600d46bd8d41196e0c6c2e481f70c5e015435485cf02ce3abc42684bd04c61c3c43787db112a0b5403585c5029d006e01a813f0a3e2c3400d81eb04ee09fc01581eb027e2c64202841f0b3620b4019828900fe1bfa015c35716362c641e1824101f60c5434982ad005500de1f580010a3e2c640038b13003e2c443748b0d162a07ac08380c7006e0e440268b1a806f2c6458a803504aa147c58680c703d606c43c8801b04fe09dc1e188670b1200dc20d835701f62c6a01bcb0d1632001c0638b13009a2c6a00ac3eb000200d428f8b0d16320f0c00f8b110dd229c403a800116320fac1078b0d0b8a2bc400a80c3018200a437f808501aa1a2c02340159636007c58883330b8a2bc401b8ae315ce2c340008b1907860fac003815f041e0b742e5816700e600fc5eb80b510a60abc0ed857f002a1adc34e811b088901d658a825503d6041c3c881b1018e10ec21a82c8808f03e422d804390ae13d423e4037961a000458c83c307d6083c06287391636214c0b3401f8002209c28f801e80570a2403e8134803f2c3458c83c3161a00d413d80891632051c2bd86de803707ac00f4015868202d405986bd0391000610784e5000e2c4c586882700562c4458d8001006e2c52000c01501221bf40158b11161a001c5898b1b0afa0004413827b15e217140a8820f124218745698b0f0c76203c082801b0bf6010c03c80f7021e17cc5a98092808700ac5888007162605dc413800103de00545868b1b0afa09ec2e2815100361bfc03a813d0fe61762015c0150056186c587402b800e2c4c0008827011a07ac1078015124236ec5718ae715e217140488d7b1a822c3401586fd16362c3c14e80431636209c0038b13011a17145868041002a209c6dd809100561bf40038b13000235ec6a08cb70636088472e8eaf041e11ac1f781cd1202221c0d288db11b2011c1ce8b1b011a07ac57885c501b232dc6a081cd1626000448088871af60c6c11088d91b220dbc107846b1d5e3b645868e99085212f41ad806b00ba1f6c65381d880873ca4100804101b23cec6958e991cba010c0c0822080873b64107846b1d5e001c1f781cd162600044808887034a14b41ac86a91af6350403484bd0e1e1f7c08b811900d6149c02e8675085e010a015cb1b002a083c65380071a822c34589808d104e171404180411a560874578800103d6036474c82011e76147c7948921012a04143088dbb039a35ec0c083c5110e0dbc2358eaf1db22b8c5738b0f053a026465b81eb02a22c3406183d70dfe00a40154099813220dc3ea82810ffa09ac0838e5d005a098c2398527113e0d6427c8229037e1b2c0fd8e450d2e0a2204ccf29000e073458980011af635040c083c5110e0bfc107846b1d5e2c346c8822103b214b43ed83590d52019c25e870f029e01ac02e8e5c8107209c04681eb15e2171404180d91d31020e72e8015041e329c04a8611104e36ec00381cd162600046bd8d4103020f14443808d06de11ac75785c5013612f4034854b010636ec0038d4103022c4c0008d7b01322c32041c083196d026e107846b000e2c4c0008d7b002a209c6dd81cd1a82329c0c0802d1d5e0d641ce80950c2202341b7892115e2) (ReplayFast.packedGroup 6 0x445878b1705e2003c58e855d0b462c4c40986f3151a003458681eb0a3e0ce407287c907020dfc0f182bd0b3600c4393815903a500462ae82f103be00340028b0d16a60ee41e38011001e2c7458683c316320bc458b855d0b462c3c006800b01c900460f5809f0a3e0ce4072853707fa0e0459481e7008a09dc017818a80172c4c58b800b02b60a5c0088b1080172c5c1a284e51626204c006826d056a170c5888b1307fe2a340518b1d0f5a2c5c37988f7071e0574005856f0511003e051800d9636003458981a90aba2c5c5868b1d06ea004c578800e80272c741ba8b0d002606343b64013962e2c7458d82f115e2072a006cb1515a6004c0068b17161e2c5430f8721007d004e00d8013003a2c4458a86bf162e1bcc00b800d101a03c4587861f013a167c21b818300961ce41b5806f04fa196c07a401b80362c3a00ec013162e205c00b800d162a2c340fc805f02560074144815b067e025c587401d80362c3a009cb1b0aba2c640098b19162e15743798017001a2c544068b0d161e006c07880290faa09bc00f847d142a0562009cb1105be1eb4009401b962e027458a861f16360bc42ae86f3002e00344068b0d104a1cdc00d855d03da0fb200dc17b04c206f426a817d062e042c08685bd040e035c05f80c504f2067c24c40178aba2c741ba801715aa0cb200bcb1d16360bc41ba8b0d0aba2c3c4128b15162e1afc00b8197045d003658d82f1162a157458b8b0d001a06a458d400d963a0dd4587861f104a0034396801715a6065c117401786ea157458b8b0d001e072c1268ad50409003658b880d161a0f9401685dc800b2c6c28f800d07fe021c002401196262c5c40983ff0aba1bcc1788b0d06ea0e041bf87ad05122c7424a859b029a19841a284d900be0a6c19f400b83ea04f2002cb110022001400b8d3f1a561ab4468800b11da2c4c240865f0aba2c34757800d07fe2c5c37982f100360074010885b1e523b6401181af1b762c3c65b8813114a0b84443822b00563a64019836301e203d43cf812104fa397446d8ca706b20db43548069097a1c3c0a9803703f22c5a01bcd91044a21b4101803b058e02dc79d40338022001458a801716262c5c37981c4805b03145a982a880570bc42ae8b0d06ea1774051845b018a0e4c58a401181022c32002c2f107fe197c2ae8b0d000a0dd400782a301a9001600b8b111626017c5878cb70b7a004458b80a5006615741ff86f3005613d45898b171026001400f802d01e20d8a015c00d1e52197c76c855d161a3abc00e8023035e3a6400b8d3f162234ac35688d1001636ec589848111da229417088870456236c1ac86a90042216c72e86ab05e2329c1b68069097a1c3c0a9845b00ee03c426080ed1e761edc015403385e20ffc00b8b130cbe157458b8b0d161e204c2de8011007a2c3402f801716262c3c2de80110d5634fc5888d2b0d5a23440058dbb090223b465b88a505c2221c11588db0b862c5c4098e5d0cbe1574757800d0de60bc400d801d0042216c7948ed9004606bc0ab8005194e0db446c805b0d5200cc2608f3b0a9a00dc412865b06ea3a6403484bd0e1e00ec035805d09ca1fa43db4033814a005c5898b1710261bcc178800500ee13d401980f1003d00f658e83750bba028c14783f3104a03141854037814a2c4c58b8813006603c400f403387fe157458b822d051e027413086208023005c5888b13162e2c3c40986f3000a1b0c0a4400d96360bc400b8b13000a2c5c5878813006e13d4379804f0cbe157458d8eaf003a008c0d7815700660dd474c8e5d001a39146dd8017196e077469f8377007a35ec1e288870f9e223425e802100160b4c3f783591db21c3c2088b0f006e2ebc27a8b1905e20dd465385f7163a25cc35580a5196e07745878e99110a34fc58b84e5007e011c5698b13162e204c1ba8b1d06fe03c400886bf012e1bf40e083bd0f7d011e00e8023035e055c6dd8cb706ee0f1444387cf111a12f43878d91044218bc101816301721f6c41a8509046605840238110809f01440068b19162e005c0198375009e2c72028c14913861c3411f820c809f2c3c58985bd0de6204c54684e5116a1ce4098404787963cea01fcb1310262c5416880970df900f658b803306ea2c74587834501e203240068b19002e2c4c00282e901fe139419f87bd04e6052201bc03306ea003400b8b13162e2c3c4098b1d01e22c6400280370de600f401f855d057900fe31089c309ca0e343828738807b2a3458940378796005c0168b128067005c5898b0d1636197c178855d08b613d4072802d961e2c5c5868b15102e2b4c30f824901022474037400d802e2c4c00680e50027032c0f6812e801b005c5898b1700661bcc5868289027603c40408b1b161e204c0118021047a0bc4002800d09820b040c483d501ea007a006c01d110a197c2ae8b0d1d5e008c0d78dbb002e32dc0ee8d3f06ee00346bd83c5110e0dd474c8e5d00660a2409d8b0f06fe1b540878b13162e1bcc0098d2b031e01a425e802d06b23b6438784111e761534452848101e2020440983c3000a270c54687d902d2048400f85f704ba00446c8842f00ba01ac1a581110466013c284401382762c4c546801280672c34040801716262c5c58d8b0f102615741e182f1029a030c393803311a61eb4330805f09ca22d41134033802e))) (q (ReplayFast.packedGroup 5 0xb74014804307ad00260048b14801b00347948003041e2c3458d8005162e2bc42358eaf1d3232dc1c2800b1af606842378ed9002a36ec00783c505fe221c0098005001a17141fd808f161a2c6c00282dd162e000c5788b0f07962c5430f820f078606ec39380150002059c149803904a2215c4ba801080273cec0008e4700721c0c42d83590d5204643ef870f011622343e78e5c80230f7416d400d8b8a2c3458d800505ba2c5c5788e9900162c3c1e1820f0b961c9c0dd83ad070200340018001162d00367238e5d0022083c2358eaf163600142378b0d026614ec1ac8dbb001635ec58b8af1196e0e140d0800f078a221c3e7888d01163b64006806b10d218bc0018b0f001635ec6dd800f0442083c0038ad30faa23d45898d41001635ec58d8b0d000a32dc6dd85710082098c1d74011962a203c30f8ad30faa006414a88f503da1dd437e83c1029a0a14145400f800632dc18d80071a81003658b800315e20e741ad4009809a12a4004400b80062c5c0008034800b2c5c00180011631000e58d851f002200841ba8b1d0036003c0098b13162e000c029800504fa00d41ff80f116220bc400581850aba06dc4cd899d161e204c0068b1310262c443ff8053006a2c7405380ed003e2ad44d8872705b20d1c3c08792801b015c56a8ac715a20d5c16c81ed001a09d2008c0050036003c0098b13162e000c02983ff00420dd458e80f1002e002c0c98bad09060452006c34f0b39001600d8b11000600d400780131626002c0c28a750205000e0088f2900420dd458e846b1d3203c400780131a7e006c69586ad16262c44240885911f2005c76c82f11d5e002c00680050aba36ec5868d7b0f220ce41b982bd093a0bfc1e283b50a6e08d479d888700062c3c05e82210a5a0d643548cb7114a10bc03384bd0e1e0074035805d1cb9007679487df0aa200ec246816f06550046587801b001e004c5898b11162e0084078837500160614409879f003a2c7400b82f1001a00142ae8b0d002202940538973003e13d428f8791076a0af41b38857091a009a008cb170036008407883751622002c0c2800f00262c4c409879f003a2c7400b800d0aba2c3428f82bd0f22004402b401d963a0d14064801c80430394006401d962201242c281a68037002c00687ad01c9005e00782f1001a07ac0e58b1d001601842ae83ff057a03943e4814705122c440128b0f00160614007801316262c5c409879f07122c74178800b04fa189c1b3848d08b1004e178800b001a2c5c0368b1d03d6072a008c0a90d3a0862007caf1162d002e1ff8b1b161e0bc40078b1d001a157458b85a3002200d400580e48023) (q (ReplayFast.packedGroup 1 0xdd41e180010b95000e00685c50003000c58b80010016147c58680c31636001416e8b1700062bc40038b1300122c5c5868005000603040618b1b161e) (ReplayFast.packedGroup 0 0x162e209c2e28b1715e22c6c58680050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000804000000000001000000000000020084000000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000804000000000001000000000000020084000000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000804000000000001000000000000020084000000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 86, 91, 101, 156, 206, 215, 231, 235, 251] 0x800088000804000000000001000000000000020084000000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

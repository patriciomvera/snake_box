import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16ced229c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x87)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2e85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1181e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1776e72a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1121a1) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xce19431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1a433827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea35462855)) (.fork (leaf 0x14622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c23817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x72064)) (.fork (leaf 0x1da2b45582d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1181f7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee5da)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10e1b9)) (.fork (leaf 0x10815d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 57 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xae14c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61742d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x179eec2a4)) (leaf 0x1ea2d452895)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629451883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c234466891)) (.fork (leaf 0xea1942a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5582f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023045f8a1)) (.fork (leaf 0xce18c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1518f2)) (leaf 0x1762dc59833)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e324638c3)) (.fork (leaf 0xde1b43584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622a453889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee19c1b827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17def45e6)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11518f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3646b857)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 58 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x16e2d459893)) (.fork (leaf 0xee1642b817) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15626c45883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x5602c)) (.fork (leaf 0x10d1ab) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152874)) (leaf 0x1722d452895)) (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14e29451883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x118a2f)) (.fork (leaf 0xee1bc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227448821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1021842e851) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x79072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3345686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e634c49853)) (.fork (leaf 0x1021f43683d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63746d85b)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1171b9)) (.fork (leaf 0xc217c2d81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1141df)) (.fork (leaf 0x10e195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021c428831) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0x124818))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x117197) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x6704e)) (.fork (leaf 0x1da2b45588d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed5d8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x107151) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bf)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023045c8a1)) (.fork (leaf 0xee1bc33827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x112a23) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 57 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x176ee62a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x10e1a1) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da39452865)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c234467851)) (.fork (leaf 0xf21d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3646a895)) (.fork (leaf 0x20220438861) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21e42c855) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x19e3346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14f86e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x19623c45883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x4e01c)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d853) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1776e75cc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1131c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1141a1) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xce19431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ca31452865)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a452889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1161bf)) (.fork (leaf 0xd219c23827) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1aa3144a855)) (.fork (leaf 0x18622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae15c23817) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842e859) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2844e895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43685d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba15429815) (leaf 0xea1941a825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x17e2e45b837)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1111d9)) (.fork (leaf 0x10d18f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1111b9)) (.fork (leaf 0xc217c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de37c678cb)) (.fork (leaf 0x108a0f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c69897)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 27 1 2 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1762d459893)) (.fork (leaf 0xee15c29817) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744688b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d2394718a5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2581b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c698c3)) (.fork (leaf 0x106a0b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x12222408809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc33847) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10ea1b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1766e52a2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439835) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235462855)) (.fork (leaf 0x2022043c871) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 56 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1541a815)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c63857)) (.fork (leaf 0x11e23445883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c4b857)) (.fork (leaf 0x1962ac45883) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x5702e)) (.fork (leaf 0x10f1ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d19b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1528f4)) (leaf 0x1722d452835)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629451883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2444680d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1021842e821) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e4748d9)) (.fork (leaf 0x15229c52889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xde19c17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17def42a6)) (leaf 0x16e2cc53837)) (.fork (leaf 0xc21642a819) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x11318f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116a2b)) (.fork (leaf 0x10f195) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19426845)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29817) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x6a054)) (.fork (leaf 0x15a2ac4682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19a32c6288d)) (.fork (leaf 0x10616d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16e2a4538a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2744d895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16629c51883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x63e)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x10615d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(finish h)⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x176ee65ca)) (leaf 0x1e62dc59833)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac2582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a1) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e234467851)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622a452889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xee1a433847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544a855)) (.fork (leaf 0x12622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xbe1742d84b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x202384688a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x15623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7141bd891b130d0ef65c3814d0ac208c21d6c5610ac61f321d5cb89168a21021d4c14d09e10e9e5958b0c856307fc1584381885210940e141d383a62e1a1becb95162631a4587437b9322262c0e24375843e064c15343738dc62e0a1b3c4ad06c316e42c0433d941e0cf21a0c3cd079e06f219fc32113d60cf650981c486771b9c5c1433997e220aa19bcb3b1656162219ac3cb079206f2199cb8904ea2f641384331930a2e32190cb8f13ce066c4f5431d87760edc0de4267869e099a18dc38d0726070a18cd05f20dd08f611e8ea0862f08f474f4315847a3a72189c23d1d350c4611e8e9881b7036c6d5430f81b636a2186c0db1b4d0c2606d8da4860f036c6d1415182a23672181c1511b310bee0a88d9685f305446ca42f782a2364a112c2251af10bd61128d7685e708946ba42f1844a35ca177c2251ae10bb61278d1685d7093c68a42e9849e344a171c24f1a210b6e1178cf08487090c67042d58486337a123c24719a509761238cd08453330c12e822919690b3e12e8cb085972e0431842c5965619bc41542bd81520a5e24380f4850f0d1c29642699376270c23e845484cf119c22b4265970e1f5c61887d484c70f140de4261971a157c12fc32d06fd09263ed87430f4101c603881bc847b3a540008e968463073c5c3402d81ea00b407d422d970a1e84614879e844f33a4675808d8ce202345c742259ada072c6b741519b1e36440a7c14f0eaa05445c4414f829e2e1a111cd7b17a235f210ecdad1b5e05fe0bf818d170a1dcc5c340db9b3e07dc6d040d781ae350a005c00b1aa6350c081800b049a093c6a980db1a0e345c694800b1aaa34c469e41039a362f2468e40db9a8633e45e08cfa8017097c06d824f1a320934685824919ee090c673810304460894113822d043a002c836906b18ed002e0058c84843b0874649422d84623272113c22d195508961138cba8447088c6654103847a336206dc24f049a08bc12182471a5a34bc68d8d1d1a2e341c6848cf919e6338466980db045208946598cb5195e328c0818ca081b7330c06d8cbc84bf34c46a0425d84ba327c0e38ca084bb0894651424f9a1a0734687424d845e092467a422f849a093c1178229044a33146638cbf196632d46578ca302023282127c24719a909361218ce284930924123823d19ad09261218ce4848f33340018cce8487336c0e48cdc847b088c1178cc88447089c1118cb8844f08b41138ca8845b08c41168c9a846308c411e906b20d231d211ec00b190508c610e8c90845f088c1148cb68447089c1118ca6844f08b41138c98845b08b4117906920ce31ca117c00b190108b610e8c8e8453088c1128ca48447089c1118c96844f089c114906720ca31c2114c00b18fd089e10e8c8c844b088c64a8225044e418c8308c6c844f002c63d4225843a3222111c223044a41948318c6e844b002c63e4223991608765bf8c8680172dec63c40098012309c005421b8012309400542078012308c00541fd8012308400541fb80123054005400780122fd40054005800a2ec400341f7800a2ebc00341cd800a2eb40034003800a2eac003400180022ea400141cb80022e9c00141c980022e9400141c780022e8c00141c597022df45ce41c396fe2dec5cd41bf96fa2e045cc41bd96f62dfc5cb41b196ea002a0d7cb57001506ae5aa800a83532b7c00541a794fa002a0d1ca7b0015068649a8006833f24cc003419d9262001a0cdc92d000d06664958006832f24a40034191924e001a0c1c925000d05de47d800282eb23bc005416991d2002a0b3c769000d05963b3800682c71d9400341618ec6001a0afc761000d05763af800682b71d6c00341598eb2001a0abc757000d0556397800282a71ca400141478e4e000a09ec6a1000d04ee34f800682731a7400341358d36001a099c699000d04c634b8006825b1a54003412b8d26001a093c68f000d047e32c8002823b194c001411b8ca2000a08cc64f0005045e3258006822b192400341138c8e001a088c645000d043e3208006821b18f4003410b8c76001a083c6030005040e2fe8002820317ec00140ed800e17e400240eb800e17dc00240e7800e17d400240e5800e17c400240e3800e17bc00240e1800617a400040df8006179c00040dd8006179400040c78006178c00040c18006178400040bf8006177c00040bd8012176c00540bb8b9a002205cc33f000902de19d8004816b0ce400240b3866e0012058c335000902be1998004815b0cc4002409985f6000204ac2f70001024e17a800081230bc4000408f82d20012045c1670009021e0b280048103058c002407f82c2001203ec15f000901ee0ae800480f3056c002407782b2001203ac157000901ce08f800080e30474000406f82320002036c115000101ae05f800480d302f40024067816a0012032c0b30009018e0588004809702bc0024049815a0012023c07f0001011603c8004807301d4002403780e6001201ac071000900ce0378004806301b4002402f80d60012016c069000900ae0188000805300bc0004027805a0002012c02b0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x49e3e68b86823713ec5eb84f4815f29845368ba080c301843178b8c80ef0c942188416808316f4250403f8cca1b7a01ecb87171a132c2b384a706fe073c0578077038500de4e983e280672d141de8b88805725040df40298abe13aa013c55f0a51009601e8b85007e2e0c01980370082000c014802b004a009c08d847d01fa049c5ca846d02a610b420283e1086e2e545c282b10e8a2e42202c02b0052049c5ca84cd170d0ac65c18439092a13441ea866b171d049e01380250066046c23e80fd00562e0c01f8439007a2e1401b80410006071c00684fd05622e2446c83e1080a18b424f8b91121e241c4898491171e0f5453786a9024e07142498745037e10dc34184ff0a071b4c37b412797061be409386e48a030dec4ab44ff8d461a0c32d83ed13aa11521c1c38317190ac627e802508fa00ac01b82b107c110ee6f58e0087a738ec1408e3c8563010401380250066046c23e80fd00562e0c01f8439005200f45c282b10876000c0e38405086e0f4c5c783d5092a1d145c844fd806a00a40128b8703b20b5a27bca6f148513ae196838a89c72e4c25684e18abe101a267c9ef171d13365c984ad095715842034495970624ec35489570dc21be41bd419b9706104c0cd86dc89272e143ed876d0e6e1e7a238cb3f092511be32e83ec83b32e1c0ec8bd703a5102639f8734880f148c5c941fda01a07f480742b19166230c1588406824f049c09886f6880f2fb415443f19ec610ac7b2411b806e00ac0128bbf02360f820a9c8b308dd046e0a9803d0052009c02084cd177e2e1401f80030056071c08d84cd004e2efc0158029007e00f45c281c7000601040a984cf0809046e2028b8901562e0c21c8b850812131446e83d3171e0f5449d811b170610e41e98b8f07aa24ec4ab898d170a125c5c48409098a237405583f11176230c46082a9041e12543a8837b0266137c42343f181562e245c18409098a23745c28439086e12ac5c783d51276255c20384710ea20dec32e83f11721046e5ca846f086e101c08d875109a219741f88b9082372e24425811b07e22e4226fcb3f1686110a1e9c49f170a19ac33283d3121a12ac0e281bf0fb61db43cf44078266101a255c49f0cd612aa26dcb0f18aa2c52267c409177a1312255c66507a624340df8737038910265c18439170a22cc3b784cf097e2e3c25583d588b2302c22a415380562efc01b802507c200f45c28405007a00a40198027004a2e0c02081c7005600fc5df84cd02a610e424f8b8507aa2ef45c488dd001a02ac20488bb1186230423782a9172a083c26d893b07da255c24b898d092a1d4c0df89071721136e24f845908aa302c5c7891317211026013802b008200fc01e8bbf170610e426681c70812136c1e1845489bb3cdc7a644db970a10dc5c186df0d5a0fc45c844c99f3a07ec7cf4409972a009c012802b00520104019803f007a2e145df83d5177a2e0c0e384cd01562e2421c800d086e10241f683f1172110fe81b84c888132e0c21c849f08b211546058b8f12262e421c3c9131721054e0138025005600a40208033007e00f45c28bbf07aa133401b8003038e102c22a80ab177a0e1c5c2840b08aa11646058b8f170610e445986df0d5623540a98404870f10241c34153971210dc21f83d3037e1d4c0a9884a89b30f0c22a44d1893e07141bd890d12ae2e3c49d84d089a712b42c0445190962e22201c9571316114420144d187721152267cb851166127c1e9890d0cd619940df81c50eea12fa266c027004a00a401a8033177e2e1c26680ef03b22f5c0e944cd81f22e1c16b44cb971a159c1c1449d893a410a264c49d2081131e2c58beb0b0113161558be9054d130e4898b8e8983245c5c844bf970a1e740ae879a82cb05945c24413826a104c0e2415782ae2e12216c42d170512f6351865a82cb05940b08798891f29745268456885b10b4247846f0875104e209819d12a512ae359893b0dc2255c098837a895316642c34413826a104a253cb870ace074a252cadb0a45128e4c48c31130d1286102858c893f255462f8952893b40f4103903e87ab0f545c1415782ae05643cc4499904620840df4473939a11ca24bc98f158e255a24acb8908e221040d5849396862e82248c81d103606fa21dc43b1705123e5c188b30d4e1b7a23fcc0f08ad11de35686de88032934200443d84320a9a216ca4d08590f5621c843d11660f52239c9cb037d07660ec8b86880f255c203843688e32e244258c53108511be461820d055111b65668b9088a304e40af81c4889b1f3462487ce887f2e0c36e84370272057c1bd843e888726344c78ba0887f07144868952887b2e0c15580f9118610ee36f8c3d0db910e652e8a4d08b10ac646182b0886f2e143cd8c490f310f5e1eb8b88833704ec1bd81c50336254a216ca5514ba2e3c1dc84568827066c0e2441183420712205cb8311660d22203c15f06f510165668b9088072e143cc895702c60dea200ca5514ba2e3c1d7845c87ff244c5928aa687fb31141f8433f867e2e3a1f8c73f037e0fbe49c890712a90fb64e9881d0d5a196a1f5c4f717fa13e20bbc177037d0f8e4e881be87c32e341c38bfb07050e1e1c38b8c87b71d2c5c843d7902e0eaa1eac349170603e422c86a714ba1b7a1e9c939120a25521a4cb83149a1acc36f434386920d0c0de43bf971a)) (q (ReplayFast.packedGroup 6 0x39fa16ac0071d190b3e167830d0206361417d42cf843a36d212ec25d06120be41788d8084bb08746d9422785c615bc11382d504ba0b3c2c2461b8c362e0a2cfd0030ac64012293ca850e82203c31044038272100a158c2b1171101c65c985270a5a065403840618392028c030454b9ec63d9429b859e8a7b2e143ef854a8813072429e418583961022041c1c9014e020a090c1cb030a0524090403f97061aac01f44bd839212f21f6c1c907d909261248b848ce30b7c470466d972a2c9c5418b0c86cf0d9c5ca43db87b62e4a2b4c41b17fa10721dac0c3039202941da820b0ad1199e20f8bbf083106de5c186e1186a0cea0dacb85036a2f340db45898b122e52251c4a3171919863e88b868cbf1f5c5c345818b022e522c5c58b1729196e4248b888cb321145c44657908e2e2232ac8431711194e3e98b868ca31f545c3464f8f462e121f9c3f3171d193600088fe8c972aa45c84649800a24da2ebc97f1719086e10d85d68c8f1b7c5c146458dc22e0a321c9e9171d0bf600082fc8c8302ac5c0868a8c7f27ac5c7463d8006193231dc989171918de4c18b8c8937072c09043f587ea2e3a1fbc3f7171d0fee1fd8b8e83f707ec24d43f987f22e3a31ac1f70ed518ce0e480828c63071c01d41d583aa2e1a0b5c1f702d507460e88b86837706ec5c2462f836a2e120dcc1b9170914ae2958b928a4b14945c945298a522e4a311c527172518860e5873484df09bc5c4427184e22e22136c26d171109ce1398b888c1314b45c94607955a2e42302c79f1709180e3cc8b848c031e845c245ff8f362e122fecaaf172117ee10d8b7087130e245c6437f86fe2e322fccb0f172917de5898b948beb2c2c5ca45df962a2e522eccb111729160e5868b9485e7160c5ca42e98392196a004c0090bb1091e3a98b8882070bcc5c181031ac234c46ab8d591ac61c046a18d471a6e091c68d80cf1a39040e2ef82e91a8634c469b8103048d17ce0ff82d3056506ce0d98b8486bf0d5c1af81bc8be3032c06281bc8bdf2e0c457866f06e517b65b484548bd737943f18de687ff0ffc5c845e9801217622f3c1c7127a18ac30445e5944628ac5d045e38a562e4a2c2c58519810ba61748d4a8a0f141c81745e18a0e40aa2efc2e91a99089e1138cec8adf15bc67e45dd82f2060413145db971202a4170826a8bab1f3c5c345d381a2082c2e745d1922627ba1cacf13072a3c522e7c1c9077615a22e6ce3b10ae38f22e5cf63142a3d922e1ce3b10ba38f22ddc2df09161bd407b45b592b618745c145af805a070a2d6c7f103f207142d5c005038516a673d82df1cf116967248e4b1c7638f47178bf31c4d168e78989931e29167e5128ba08b3b21045c4459b829a13e22cbc3410b1916565c984b10b2715841ed454986f615240e24587819a0aca0ebc1d7170d148e0a581491712232c5c344c788b6300422a43db8a56300c2914385942228345d04361936626dc175c36117290b6e2e2826a849f2e2434483aa849b183c4aa422f8442087c0de4225898e2e52111c17d055105461c28b8c826f071c30440ff826e0f6c5c240db937a26e40df40d781f22efc07f40d5884e108c5cf400b8446161c06d81510486363411282eb05b6002c117824d049e35a46ab8d6b1a3634c406a8d1d1ab233ac3648b8281ab33c468480d71a36355c06a8cf881af345c6818d151a5634f406b8d4e85b70b6c6928d311a750bae69882eb1a7a35440058d6a8b0f08746dc42239b9e37342c38dbb044636f22c3c2431b120c0c18782f5843a36da121c2f50b0e0ba46a8824305d634fa2c3cd6705d2352c6a18d651ab22f2c6ab42e9848634c469d424784523482121c22905b6349a114c2e90b0e164c12182470b0a08a22c9c22719dd161e2b78cfe8b0b32f402f8cbe800f3a1c0038e888aff3b340028ece8afb3b6c2be8edb06ba3b722becb8d127e3b722bdcf9309163e422bccb911ff62b3c7fc45079722409c28390248aef413c10d905085db415c004905885d70b6c69582ed0ade093468342db85d615dc11382da8aef15bc6814227844e2e0a2bacebb065e3ae2135c26b171115ce5c3856100a20e040a181dd03ad01465c381e100a2074a2b7ccf9015633ea2b6cd571ab21c5438781c48ad3022404145658c161b7a2adc943149a18344aa45598c32155e526849e8a9f293430c894112a915365ca8b27100e2c4a2a5c6110f451526486895c8a8f214c428837a8a8b19a4415453d9382199432d450d8d461a940df41599fba14347ef4117970e1f440ac8117038914ee5c7853918ca27b229cc9e5171d05665c3812702b21f421f1cb890b8a0f8c5c482b10142070a1f1cb89028a0f8a29bcf631eca0fc45168b8e8a632e545858c651625098e1e0826284eb09d45c442879726157c143452f8a0e2e42290c587172914765c6831b0386014c1f040b1882a02c420d45178f3a2e1228acb8d090e142602c837e8a0f2ca42cd8b948a0b1bec0e242038402080c0de44ff819a116227ec5330a7e2e7a27ac6e5170513ae10a819305a60a9a268c14b04d50186101808280bf018402f8b86897312ec25c81bc899714d42a08b9e8943269c4d681c4892b2e3c4898a471376124e592842c88db2e3c4f58c5b13d910b64f38b8e880b2a9c5c843e384f609ca158c26b04e201e40e7c27d0385054e5148a2f0389) (q (ReplayFast.packedGroup 6 0x25723dec5b90b191e1e16887868f771f6c0e241f19bca07c46f347b99c76218471e47b79e8a1ed67ab8f68845334c411441a983522e823d9cde50fea379a3d8c8bd05891ebe7ee8abd1fbd1eb66f281e51bcd1eae7b184351ec91ea605480f48f4f37943f88de68f47384470c47a1970e2e243a8865102c611423cfcb8717121d4432d81630ca11e7671d88651c79054e7b181531ec904ce09e81330c7d1e6e32b815b0b3904d6267813508591e661ad835503791e5e10a821703791e5616482aa8f27082410581bc86632e3431b8c5d06611e066f287e91bcd1cde75184c11d491a2639b8620849f2d14344824f02b6195a363c6c70d2e1b247be86cb062a1e023c8cc2d12b517565c387db0cbe17540bf84a48f1f18840df478d9eb63db23c5cb9306b21cd23c4c2d70f0f062c15347858abe182221ec2d3087918ee5c6837b038a246c31d4783921e25623c0c6d31f6a1dfc7e38fd51fc91dfe2c2857b093a1a5417a843f061d1de63a486028ee7214c0e2476b85b22e7a3b4c76d0ee206fa3b3c70317251d964ab8c5712b11ce65c985610e7104565c1861312ae1ccc08a8c3309e91d8e33182e88ec310140b085fc8ebf0a9c5ee82ac8ebb2e243a888510cb504464aa811112b91d6e30986fb09e91d665ca820d0eaf16641794755971e244c59c842c8e6b1cd45c9474b8c322b344aa47439706295430c8b830cde22f432347399726062c20347358316159c203472b91661caa2edcb890b8a05342ed4733822a04443224731915a1c7c453472f865e282420a472d915a1cae3b788a68e5305cc25546f7832606541314521964a2e5429782050a41084e10982110dc519f633e86f90ded1c16306813682832e2413d81410e091c9e3be877b037d1c963818b870efe1492391c17903791c8648189190c99175e5c38ad70fc219820c8c2d10565045e2eb86370322045a38fc7770eea06fa38ec60f026d1c6e09487178292126a389cb8904fa028413746e58be21b92386cb911672244c325470b970619ac37c837283db241c32641e783ce07b41c04709896612b45c88b270b051c1e10486e2811b02345c14705971209cc5e182748e0714945f086088deb0c1417e46f186560bf2376c1dd03c20e0225ac4b7096a06f2375c1dd03c2070a373c0cd0dcb11f4230469389621a4a371c36306ca06f2370cc2b17051b7e5418a85037d1b7654186db923a193234bcf6d1ede0fc47ab8f3b1e891a4e2e2814b09e11a467e08fd086273ec47c483128d1f3d9c7bb468d9e823d62345cf411ea51a1678c8f2e800f001c781467f9dda3c0a2beceed1e110c46188857c8cf3390472b46779c82397233ac5791c5516a670a8e2a8aff38547184307860e38022bacdc11bb9087610e8dd685f337046eb42d585aa1a4c7aa42d585aa1a447a142d585aa1a3c79842d585aa16a478d42d5800e15fc78240078aea0b5417c80071d5515d62ba8eee85ab19cc16a868b1cdd19ce31c86851cb118e62d6867f1c8516b62bc86771c5915e62bc86751c2d15e618386731c050c1e17b83071bd90bde10e82f71bb10876177821d1b8500ee007800d038e01641a1803a8aef1fa40fa85ac88df072433c846e8a0f2394346425d94ee18e2114c2291a8e09742bc8d5e85df08a417785771a9107f60fe85068b0b161434b46d99fb63faa36bcfd91fd51b567ed8fe88da73f647f446d19f723f32365cfb91f951b267c083168d8f3d847b946c59ebe3dca361cf611ee11b067af8f708d6f3cdc7a746b59e1e3c92352c30d1df108f6731823c8d47399411e46a19c72393234fce391c9d1a767068e208017002c6fc469b801637da114c69b0452348a34dcd1f1a710bb682382ec861f41141764303a08e412a17ad0452095040e0818de0859f040c6ef400b8206002c6f14243859e3712081c69b05ea0c3c18181030486362a34dc2cf1b951a661678dc685db4124176449da0761272283d0230a0d1a5e81085068bc3407c2f04695a03a17820fecff703f916167fa81fc8af73fc42c2456f9fde15ba18bcf8f062d0c567c6831489933e2c264857b1f2d13262648fa28d273cfc348cf2d0d1f3c5c2d4cf010aff15d4775430d9d6a0c32184ceb106110bee75682fa8afb3aa417c4575800e15f42bf8ea70aea3af22bfc57f1da115f62be8ede847b39d411e42f19ce60bc2171ce7105c50c4673682d4800f1a2c18880071cd616a473e4007800e3a2a345ce550d0b38fc33fce290cef384c33acdff0ce737a4183cdd505ef08746df42ef9aba097210ec579043a0c1c17b8d7f1ab60bba10ec21d1b6115e66a285779a3e34d2113ccaf044d0c66656822685db0c64176857720a90bb6176905c86330c642bc857720a515e6176905a83fb07f48058579200107f60fe90148b0b161480485791ffd16160fe90128adf15bc80385791ff915be0fe9010862f0c5c2bd8f9a862f13247d44315862a15ec7cc431589923e92189c3130af63e52189c4c91f410c3618683130aea3b22189c57f1db10c362be8ee686130c2418685751d890c362bf8ed6861315f477242fb85f60c242ba8ec0861315fc76a42fb8afa3b8a17cc2f905f615d475f42fb8afe3b4a17cc57d1dc108f611e82f90b523a1217cc0071d250bc618b82f10b523a0a178c0071d210b8e18a82e30b523a02171c0071d1d0b5618982d50b52) (ReplayFast.packedGroup 6 0x246049809107b2107a127c24f17111c962e3872e8e2f1ca45c946dd8e4a2e4a35dc9cb0db905b60b6871a8a5b158c296459b8b72166a1abc3571251143e1a684af0d7509ce4e88272842f183c45f41599fba3f7c0ac850e833b12c438b4083842e03441e28082833306645c7819d0fb21f5a4b0c8090e7a1dd431045758b3e15d24a7c665129d25461d78479065a10724a7c68707d90ec61d88420929b027407d494b875e1f8a48cc919171125261698b889283033422d493f9656176249bcb450bb124d625784b1037924ce4068582926319bc496492f8c26256a496c913167227c2495c6b31196205c3954929895e1f1a493cf7d0629249625a87c692471d4c48f492181a606f248fc7410c41246e3ef865292330b4c19946898e9a1a2248bc48108c1245606886329213030c06481bc920b244c3a540fd81f62ed407e46398c721b2a17bc2f7060e10ec3d68dd092073da44388f790991240655a8fde91ff008400c8b8905a60ac247ecb8306e630a427a47bb8fbe1eea422cd59020a355a347c8450af50e8e7898c071e290e7e1cf83a3173d0c4e34783128057250c01548a5970e062c45248fb94de292452148f98e1e2e0a47bc657188e196247ac8050d0e1d8a479c2d301f50d761ae893f171923c65c28619118617fa477cb891c4a17347178e4490832e1430c884091db034437147dd96561f72475c7dd171d23a65a28b88839f09ec0e748e7877223962cc858c91c32e443a2840491bf2e1c3ed87510ca1219e5ca85b9040a16221d5cb890d0e20741d545c39c7638f42e188671741169672585a51c4a38ba46ecb8d068e09822d9cb8905a609fc2d980a904e1135e064863089ab135426b841491b712bc37848d78c5623563b881378c1604da460c7b90f3a0712287c50f173d22fe3b885e6916f2e0c52686190c8913465c485c509a122d606188b1814a18ca454c86f1f8d22962b38230914719ac0e244f18ac213c238bc1870e2d228640b8b45162d227e332890b037d224e4498b90808b02a420d403d970e00f45c68b8700aa159c1c18045094d2276457866f0c8d226e3fc80030385224e3258c450bf921fe0a484f090f72e3c4858b25099d09ce541887a84df2e241398bbd04dd21f65c381d5176a075a01ec05d007921ee4a081ec90ef0b7c465887717111fde5c881bf0dbe1fda43bc0a904d5102e5c18619081521d607c804b01e920a65c685a31e391c764ae8111033a071237aca5514ba2e3c1d7845e83eb37946f381f503f2070a317c4870a0b02a420a42578df2141203ec1b300fa18ba03fc25300fe095a092c125027e126a35dc3b106561bd205cc0b9038518a635d87770c521c72413c1f703891dfe36f81ec8d932e3c3ec864286330c647eb86d9108a1dfa363c319104e20a47918f351e3a1b1a34cc3190efd18e641386c8862720a441383128adf0c642b744c9904e13222cfc59f0d310c4639b831085f71cdc17d42278b3e089c31c8e5c86131cdc18446a58e6e1a92121c59f0485040e2cf8102800f089c2cf8737000d19d62cf82270ce916b62cf82270b590b5611387370b3e0b5210ec2270b3e0872339c59f044e19ca439c2270b3e18e472b43078b3e089c18342f78b3e089c17b42ef8b3e089c17742298b3e089c11445798b3e089c2bc8e308d3b002c34e4585863216120fec31903f915ee18c857a8da320a436846cb90521b2a18ac82706290c5e4138f83062d21c64148fb290df20a47da486d8d561abc0df448394b617ea172c5c10aba120c172800890d7052c24d4869837a098c1958414806b06cc01a81b890c70534139485f971e06fc42b8905085921760c981950379216e1e98e48909f2e1429e86110fbe213a42cc47908a9215e4df89c1037d21562b081490461193e5c2864f109f311428b484d9726159c0c784068fbb29243ee484b9c760a3c71e434b86960d440de4849972a205c5a285f48e0335643808d568f6f2e3c79e83f10f6d211e5c485c5029a09b2167c6df059e06fa422cfe71f9e3f4a421cb850c16210645e85fe907b3f743fc8fde9077089c2cf82f708760c1c2f58dd29067150c0be83918a4a3074311438f871e0e445cf483194ce290a294cb930a8605cc294482f970e0b44416c14d03ad207e49c893d037d1a6e52a8b8288ff11fc22c42cf97222c9448584048017167c34d82cf1ba220b440f800a859f0b3c005482d8f5a36ea414cb931f5a12cc7d7459f9af603fc6be43198b3e2e4a113c2271706187418c48279f0e3e14412ca5d1705207e12181028d731ae434182e88d7b1af4313871c903317ac6de4803865a1ffe2af84f08ff72e1c3a887e90ca11fe655e8abb0389109619284250ccd1fde48384048fc70cb423c841e8fc32d142e3841e8eb72e0c37d86130eb630cc32246ff8dfa1bfc5d0475b8eb62e0a3eec66f08591f6661a84ce8faf06740cc8642809f009402786308fab256c4ae861d0f9e06ca25ec68309791f4e0c587d185ae13123e7cacf17211f365c28acd0e9210da3e4c957033225520bdc61d0c3218c40bd8b8483132e1c02d8b870ad605340c482308f8f0ca417e47c3808618c2226c44d170d1e0e31282d7170d197e5c387db0ea2197a27cc37b0f060712045c4f109f20c9404581c28f832e1c3ed875104c91b1e7998f4b1eb61b1a3dfc37b038a243c4ae47918f22)))) (q (q (ReplayFast.packedGroup 6 0x184c2a447fb8ff6237c0dc41cd839a07124f6c3af04cd27a6131845490b30f1c4dd885893c30c8409981c4809b295442f4025804a0132003c0070d09275e30981c48f2b0adc3ca4973926211d4230483b87e23cea34ac695087d13fe23e84fe8dbb27a44f0431993da132418c86dc85ef27a44eb82f68d8f25cc4f686c68e6f27a44eb883a8d3327b434c468592e61a12113c9d713d2089a35bc9730d6d13764b984dc800f275c4f480068ceb275c4f486748b5b275c4f485ac85ab25cc4f489d70e6e0b5210ec9d7043919ce4eb89e90ce521ce4eb89e910e50c1e4eb89e9060d08a64eb8228887727a421d457993d2275c2bc469d93d21a72005c9e900163834711449d93da127221fc9ed087d28c64b98f32945b27a47044a2b93d23812514c9731e69179e30685e6943f295430e86468eab29543aa48f590da23d2026c04d0c6128763238349019e115250dc457178e117a50cc481019a11523b9c8510ee5010e021899c942f17c422a4a0d8d66229a505c47d09b128261e98e24940f26140e687f89403148c43b49fd83f206ea4face471c2216a2278c5c509e1077e2d885bf03bd19de33b82e292672e54593893292f317646358978890b1214004413f9226271a091c13f0246126a49fcb95137624fa4f7cefd07463bfa4f6d0330b8e40d20f4c37b09422e342af8359065a11e41c441e783ce07a406a49eb8e4e2344453433b86e630ac19d428f819e12041ea428b851e0a2c0e149af971e26bc524863e93d337ec1078dfc8ecf2e4c2a1876690b72e247138e3310b5251e4548fd4928b25144a381be93cf0b4c48482ac8e47060439149e58cf20c4246bc6b1128e235a4f0c9d70bd62e140fa884505ed277e3e7862293bb2e342b3835906fd276e42b8b8e85df275c1778b8293af346c0678d1c9023386c717881093ab20cc78549cf971e29543378538901706f405384148e03202440581be850b0c6c142838e85df0bbc11487011a8527265c7845908aa295c1e384ce938f2e3c52384ce938707240df46bd92861af24dec7ef08f2265a4cfc5430c45227e5c786c9113e11b243cc2c310f2230a43fc99f171120d625a832d10fd190607f84048a0f0ae41068222835704ac41a81ab0c822d3c2838b509263119449849a9813e26a2413c4311452209a1f6c0ab01520fb45c449b98c561c12282c5c50a091c1635887048c5f0cb42e2862e936f10a404f8568935b02a44d249ab85c6391472d49a9886a15a24d3c63d0389021e04381c2934b1054604841693470e04212841b013e070a3eec7dd171d0b8e39b82e286231cdc18842f18e6e0bc2351c7370d4508f639b823c800f1cdc00348fb8d5223ea4d0c6a9149a290a10ac4d1042a2e22413c8270385267e16882a6933b032c02b863091e702a4479499b8ea6149a032c41f00ca10524ccc5b70b8e17da4cbc467075e11824cac05b02f5064615c8190931f2e0c52a86190c8d262e40f8764874f2e544dd83a693131a9c45788a68f4739242d285cd0f45261e5ca881716ca2d0c2ec49858a22144c0e144b389662e4a313c62712e1246e5c3862512351e865c9854302fa14923cfcb890f4230ec3cf49839bca1ff46f3481187a6391236ecfbd1f851b3e5c9876f10221b7227dc51309f51b3636786cd0c9d091e5c382df05a6091c132498193ba2764202497f829e0eaa4becb930c962f7c27148a38c4a1f7c330489b91462e3a3ffc005038913ee288889a80f32e24169827100f209aa03dc7ff0abe01ec27d48a391460cfa488cb8f141e244247fc0c101ba1db439f875310d520462a18b84830b2a140c2409d813a23fa278c14d09e109fe13f8279173d09ee5c4827b028a09ba0a8cb8d07122edc0a8480f901e20440df497b971a15ac02e837e92f30f1c2fa44f5970613d4614870a8e6f39a41618e6682071cdc08189751bb5040e0818df292eb37946f38dd317ca37424b9cf2b078e3ca24b8c6af0e0921ae36f878e8be70ae4066817d0be50e6e4c9839b17191e1610084b110d51b864ac86e112b90c7e18f82fc875316e41d4464b895a1e12303cb910c96316430341e3971a0174240837e83bf078c0ef8b9e92df1994174496d83160aca016c47d005924a61d78479125125ae240879907a924a61a2892892d30ae43c982a8832307fc0c849658d4e229a4b1cf691ed6172c7a8868a8c032e143ed87450c01244648886c8926311ac5cf492988ce117a37cc9070e9513d65c1866b0df213d2492c4af09621fba490c2591776096a350c9bb0d4107be06687d283d307a40f7838087f32e3c1fc8bbb07f5230e1548bc5055d1a8659286d08d3f1a8434f8e3b1c7a38cc7138bf31c4922fe5c88b27080921c652389bb148504c632281310c8d21be10682b28e3714bc59288668e07004400b8263064e11e420a46d1972a160c62985de822f2e4c38182870c12158c08b46cb82de174c37182090e3516be131847d016216ba18bc3170da10bee18b86ca85c70b8c17d4737820637d2368c86f0da113264378fc8861b13247b38f7a86130c2439b830d1df521561848ef690670c2477a44c9899221c218acf7f06291fbe06889208fb30fc45c781530fde1fac2a542c385862e144618b828faf0054492477f81be1dfa167c2cf17211cbe52a89308d7b1dc435e445d88f20d1422e472990662e4a049c18710a9) (q (ReplayFast.packedGroup 6 0xc523c7c7b90ad91d7645583728c77215478545879ed60c52245cb890ea221443ae4331971a0dec31d86250661114e393878e88a330ec228413f82f2126a07ccb9301f22e140be82b90b0d03e607c8b930abe2e3207cc80117062e4c60e80f90b6e239c10640f9983a24ec5c38b890d66291c4898b85027e307449d86b301f22da4519413f878628cc5928b69102e26e44388979027e05f415c808d0cca122c4d4845315061b7c393881088a7307451983c3170a2c5c409852506c60d942298213116206f4094812514b600d427781c308621f82409c7cf0a8617f420281610e391e7e5c488150abe2e1c46585630e4e179c3a98813075a1e7c312846d0c7504267128b891c2237446de8d3105de0be45c18109170d156e3e785430ab5288e3358a1313e123be0bc8a3c8dbb16641d9804082131b742d48108913b12844a94801970a0abc5c940458b7a0112157c17d0a0e2f14157430f90021dcc41542f38a5e2c9417942f585ea0c3a0c8c7ef03211f9e332842c8ebb114461d875c8bcf205443685e7037d1f9647786328eaf1f943f38ba08deb2e0c52a860d113912a63ab8c1f095104264f287b910961bd46ac8d570ada04240028a34944308a417c49a79e1623fe7908a1e90cf119c50d458187861602175c34105d512a61dc84a8887f2b3c5468e450876001455841fd9f8a3f4c7f3857b03fa0bd421f830e8d2313b452d43199e163c8435b86c1063116062db85808adf05bc53143199e0e287c5558f5b063110fe21f856f1fc63ef4348457d9dd215f22bfce111c3215fc567467f9eba3db22bec57d155628c42d18eff0cfd0e3e5c485b9040a219c120826e850b38442d689e5141205c2141c28505060e3a41ac0e701c6226a40ac6ab10291bd66de8b8513ca05c43ce85778aee379227dcfdd09f63f7a26cc47909b1069e009800f1069068e51081a31446069c4d346a5949a1bd2184c0e1103623fa11ec23d06111a8e35186a4893b08f43524303893a0c0a17ac49d05e91ade51486b6945728a47a54a1f94523d22081c10314590bc673082f093eb37c451549c987aa27224dec345137926e65298b8e936329c45c14949901a25224b1c963170925e653a8b8e8db726c436d428f8d660a3a43cca1f170521ce4bc8b949023250c4dc46278efa189a325c64b17250e1e2a187cf070e127a350c6a117291dfe063877e8eab1d545c747b7841e21e219dc33b17051c164a187048d131db43444629927a18a2049c093170d0b8e17189f48d0b1a143db4311902227d207cca471061014e029810901f1028e05180f480870d4402140618112018205cc0c5012f025c05c419182de06420b8c8730621010e0b8804295cf232c40088a69497391433b42e394962042113c22705c5161e10c82d30b0d227644e8b8295cb1ab435881be855f0ae410682ae8db310ec2bf46998db21a623dac7b5062928c678f8a3095c70f0c2f04a4b95be391203bc077149529f61968a7c95c335640848d568797121c1e54adf8b9a389a33cc67906212b760558450955b11f40224aa789923f52165c05f05950ade15b82b28cf32a4433c46dd9a6236f4556843b000a1b7234ccfe50d31043e0878646905336f45c28b871ba61eb455343a394620e8c4144adb9e0e2aaa56ac2c915a71e4c1594acf93ea0f4c7224aa588fa2a92563cf631eca10ce2178433173d2b061d780d50ad12a065c68efd0b462a02519cb950b6e28ca55fc5f114150c667b68f45124e3d5c18b890306312af672f82f0955f11f40668263098d26160698263155d209e7ee89851fbd10d621a8826956b37bc5154ab18f4e2302557c0d10fde0d2e1a586f0955b34c45c18dbd170a10ec17b87810ad9202e131880a8faf1e4c24d434386861f5a1e5c3cb1549107e1c0841e8aef15dc6f347d7866a1f5c0de4aab9e3a28c2554c2e105792a9e17c843a900b201435c4aa5814a10523b2ca550ec92a8e09d89f0954311f42f884c6953b17c44584a958876386a549c6eb03692a4621d85a8951b27d4722843b109607d2544cf631eca1eac41345e188fa0334263443f8bc210fa413ca2f104d294e5928a52950f28d400288c095033c1c36349f59c3638944778e2f13e918ce72d82e2817302143194065883e019405c4079815201e253fc32705f929f6032831a8ce719cc1884a7b818a029407a4a638572083453147d1819a1f423b2c37b0ec929e6309895694ef2e1c46587c094eb244c592813490ef3f745038fde84db0b7c465887717122f9c054826c92c71f6c3a2860491470f2446d483b91462e1a342cf471eae258c41d8f68832f19fc3424183832e060c2674949841e201c4a482a688af115c6078a6094e70b4c06682a694e3184437d81b694db206c310c7530c4129ae0668a0a8f1303343c4496f922614e240ac81512dd10f6066843c94d32e143ef86110a2d043e087837294cb083c40b82a90571116623a846508b10ac605882b088af2974524845692df1a1c4b74a6385ae161a236c33d0cd611b2530ca5d1492116236dc90b0db51d56337875494bf187452a891312a9296e108849a897b199425e4a53922610b2527c9111135292e21a81c2948b0234485842c8fd31fa43f881c4947b04a43c24a3b92161aea51ace3b051638f224dc129093528ce1e1822491bf242c3804757972a0ee43ab47658eca) (ReplayFast.packedGroup 6 0x28f61b583690c4628f422f419f9706067c30c81b694a72164492489d897e2272523ca550c32127a21fcb95164a10fa51ec3c51161262e02e84790ace0cb41308833103e1e424b2c8b312c9078e0f18acd0c1e20cc4c543ff97222b3439f8a8507fd250e1708b88926f2e5440b893691f7251447d41eb83d6070a05bc0b7015a13ca0cfc61914aa2e445928acd112623844a9819f04ad09364a1824c810302041284a3583860c6c02a838a94630b841de48b1831e22c2146c14f0f8a08c2144c28d0512070a516c73f0bfd28a6108816c942f050c0ed46598c2206dc089864e8cab195432c8c51171124064808fdc941b00ac3a549f9895a28ca401c5b71005267e0b9899e939f2e242dc814d04d5218e5c485b910c5069e2db81a6816b02b405a838a934f2b4430449718ace2134458840692d312b41ac87348147063c0c381bd0be2028a49fc481142d22c60c381bc915711e4230483380ba12040f189930715200672282f08fff21843ff828a86970d2c0de47a790a615123afc833134d14ee785853a8e9f1d3c39d886a8e3b03943a3830e8a773d4429d46f597061abc37a46b7972a2da449f45638ac62e4a092c1250ac22e4a33acc61139d18ae79086b6850b27942e682848b130a1433a85cd13c914ee5c68ee90b463bc479086b7150114663e78543122625521e8c91312bd0d561aa8a7e875b0884061875e832f2e3477e85a3032d08963ce884b0aed04961d681250a320f442db8225183a2e4a1d6cb89024a16245c38519172626ec535836306ca08bc2af8b8d075a2e4228cc519171a157c5c94519972204945ca8b870b122e241d68b93024a2e542c482a3041608243718268875b2e1415c8913172605f44e089bf0e4e26cc4dd8817078e232c066847d04d2116c1ae851914ae1c741d6862b12e22e0a1d6c8570dbe072c3a986210dc61a441d680ff014a023431280350ad210d429d46c794aa183424f4589970a16241578b9286230c445c94589824a2e545c98b8502fa0334134836306ca1b8220fc41f11350e565c68eff072a2b6a092c125172603e42af8c1d170e2e145c885891705179e5c9817d0a4a0d8c1b287d70dc516264898b95164a2e245a28b8d172629543638b95164a2d142c48815150a2a0c39385e68d8f05f40668a650bf21e9c1c386130c1a1b7c343866513e20cf4363879a8f4f2e4c0be852506c60d944b446c785be13122c4c8170bf1112e04b81bc883f24343644319885a27c41d7831886071994592891314aa10b41d78913164a102433280ab13720c644f8412586062e4c2af8b8d170a16240be855d0aa20ebc5c18a55024a150428c838711b6187406684c512d218c423e82c901d22b02092c303172616245c2817d183a14941b28363075e2e140be8c1d057225a43c988ed089604a4092813f006a13bc276841e86072e4c5c28c1d06222e4c2af8b8d0b463fb45c285891ca63bf407c9017172a3d446de82431ba2376c5c38e250206002c7748b831a620bbc17c89f51c3e38cc34f849d0d6a1b1c52a8f3b0b460e1c5c88fbd0c1a2c944898755137225e43648e110cca1b7c409893b1eea0c0a363cb930b122e140be8c1d0d8e1492370c2b90f26230a363c36506c62e140be82b90f26230a2c4cb910d8e2e145c48b87172603e460e855f171a2e545928b83102e232c4898589075e0c4423e80cd0e3a1f3c28c879f07aa17b445588b90bb2137c370458992262e0c52a86c7170a2e245c980f9183a157c5c68b95164a158c4dc89790d92023433285890f9e0e1c30686130f5516265c282b9062205f44898a55170e232c5c685250b120d8c1b287930f4e04a413186908f4f1fec3d346e192761b8238ec3b508fa2e1415c817d075e3074292836306ca1b8c3c98129024a1c7424d47ab8dbe10142fe816108211e9e1bd87d48f3f11f406684550bda283238ec03509da268a363cb89170e03e45ca8b251706205c3be8a5512261b1c1d78897112a1b4436f84090cca02ac4f8847d063104266a181088d8f29543be8b89172a2c9440b89b90cca1b7c2c18896887f1b7c368430389ba3f3c7128b8913ea38643d18e2f157a10fc41986331e160c0c7788f631eca1eac7838a2f09f61b1a34cc0a50ad10c66215856886230d3c3d043039e163c8450f8f5b09ba3f3c360863906323bc431983111eda10ec4938de51bce1e9c45481f91faa21dc34c42ed86060bb236ec5bd066a163227bcb6909ed03e607c8b908b130d7429240458786011207ccb930ac22e4c60e80f88a430814473451f8cee2b7c11342bf8c5625c207cc2bf01f20f0c2de852112262e4c5c28b8314aa081436e88ef085a023434888db157d011623e8044899f04d438e84ce857f2e0c52a891317262e14400835d0a3e0d9410985890b6e28cc1e188e70b1a133c2168591011a22c415f855f171a295448986bb13f21e7a458cb85019a141a15fc3c30b6e084c28c851f0aba15445c2847d13521a440948a5b09de199c2188433057e00d409281c28d230d8c54e86e28b1314bc59282f30b121a441a048019726157c5c68b8301f2244c5c285b7114628cc5928801157e2c9452a891302f2084429288e7070e25e4267842d0c1a204c33286de9003295449c893d157e072c10881bf11ce1f9a27bc6bf09ed0c567b4831481f32e4c2b080f88ecf0d3c3b346858d0a))) (q (ReplayFast.packedGroup 6 0x1ae21cbc1310f7509fe1cb827e89e72e1c0b98561084a0144278cb870dd6070c0a1887c88db1d2445f4325971e26ec3ee406583ba0784375832500c9117640681bf0dbe1d042294445835e2e82218c8c711a60e12210c5610a5101a649d8870809701a4025841a880b386442d8e350f450e365c1866f14920dca1b4c05f0c5a0982174c5c508410b8e1318504823703043a7406580ca046a162c2ef0b3e376c55a8e1b0af20b8c1134243865612bc2784203865614120b3cb9516d226ec2c141618be201820a3c619159a1e9209dca55144504b65c981730aaa026e29a8622810b207c36d404591322e1c1c6804502762da47ba8c55025a0da40a38efd171a168c6de824302062e145c387ad1ba6376c55a8e1f1a620bbc4148e1b1c6a1694005869f17260d3c77486a30d6a2e444898b8314aa0d7421a883d06c60d9480b81731fda3f3c2b082e90bf210ec3e785e309621b8c0428b8317223ef404d85c70e8e057c708857f1c7a0bc42228431168a2e240a6820305c2069a04dc60702ce38f41628e110afe0bc42228431168a2e240c8408586f607142da8005036a1bac042826301361e4c48a4147825a01141c68c55170e2e1422e8b6918aa0e340228b87170a2e4c0b9813b025a0da45c68b8314aa2e444898af3028e2e0c52a8b9302e6184c1c385610c45051e0a38561170d051e4cf86230f9e10142fe86c702c21efc0e2893903421b244f88665037e051c62a83af111e1e7a22ec5f909661c5a222c6770b520644712443b880a17f40b0854885d32e4c2b0891314aa0d3c0b984b30bc61f3c36386df0cca0ba421680ab0d950da65c18a551722244c5c28b87172605cc2b38359133e101c31184b30f9e17e420285fd02c20da4399843a86d32e1c5c983590ace2e0c48987f9038a06842e386c906d22d145c4814d065a13ca21dc61312a50da64a58479075e0f7c22f412d970e0e3409d8b6915fa0f1c21d8b93170a2e1c5c88913170629541ae836306ca26cc23e83c702e61584222861d0c1a215c0e5812d037a02942b483df06d214e404686910f2511165c9836306ca0d745c18a550c8e146404685e309621a443c9443b88fa2e145c38b9308aa1c5c09e84b10be110c677e88550a750da65c281731352204c2188a92827b2e4c257871682772e0c52a8b9112262da45c9866b11320e74098870b06e626fc1e389c10c1a1c3c09d81bf0a72072c23e812d07d203f41ea88db0be103f623e86e3088a029407e412d878e0da450d83630be101165c18a551722244c1c68c5515ee2c0421d8a230cd60e744f8888b145e04f409680450cad10ee57f8b83071a2e145c38b9302e62e444898b93099a1584256835d06b20d3c2f18b8d0f9e10142fe81610ec910d64c8892e873b2e0c3358aa306e50e4e2d6851e82e3389c0b8438d964a2e420fac1bd0dc626720cbcee9032d07c633d82e883d737946f381f5170a17ac5c381f103d503d605586f301e90a3e1ac828e86d326ec23e845a844f0bbc2cf8ddb156a0be421d857f1c2216b41138a090ced0d5630a864e80730d6401c42e7890e09820a0cb95164a050216dc18b0c450a365c4814d05b50a26332898e84d7234439541418dbe160a039c2df051900fe1a0893e80732e44144803f0282120402e8b95164a01cc2b3832d07160e3401c83c71376178201cc78b096612bc3688038828311e401f8b9517222c943c584b300e60b9c2ef86d1171217242c1820f0512159c19684b1095e0534168871317120504135831b014e0e2c02d81bc85cf1e2c5c1803f172a0a2403983c7136627044df871f05ce2e240ff82d1028211e42b3832d096212bc2e2880b14fa016c1c542e7919a205c4b241a7814a09aa01fc4ad0512121c02e803f0ace069c19688a307160f0c304836d0dc90b1e533894514850a0e33288fc8027004c00b828281470e341c980a280130b9c00442899722244c5668b8314aa186424f805d090e0982141c4bb12e109d60e7839d04fd078e39f802a833f1c7c51640b5858e1daa051c289050502663fa8634812b1ebc236883c80e72e0c0398b95012a2da41ac8567172202d404c84b108f20f14131832d1162016c1bf8acd0c4617c44ce847f08ae186c1bb80a2816b02541ac8567109a101c0c382628147244c24f4095812a0d640398b9516d200fc2588357127d02560398b9506b2159c203818716d200fc3e3893e80e701cc5b489f880e70d6401f83c309b2031406584b906aa25c2037ca55120901563e78608807f0d642b38055090e017405a878b012a12cc4b48b9500de159c243805d0f1602544b48b9516d200fc51e832d071500fe2608969172a0ffc5c188b314aa186401f898a80df2e44592806f00721b441e386a1090e025419684b1071617c41b4845c80df2e545c88b25096601bc5ca89c117220ffc42b832d03c501be3688583041e176a01cc48700ba159c5c480a905c22aa407b80a30be201bc039827503b600e40e740b7972a20345b483a680ab11e402a8b890f1612cc4b48b950982159c5c88b2511262e0c45986a71362067c2e2832d029a13cc05b8513140e006451a405592d22e5440b878b09662e445928a5712d22e543c58b91164a12c41968479102e025425984c10ace2da452985f9170622cc35389b1033e24a43648a3d0716015402d843504c61f8252bca530b05) (q (ReplayFast.packedGroup 6 0x179e526893b0f71151e42885470bcd1ee63dc879d0f7f0dec2f3ca790f7d16d62f385b4886b10d44c886130bcd114e6ed8ab485072e0c52486ad050501e603c8b8881c3030406e80e11042114a0ebc34d05f900fe30a83cd007d022e1e389c50c2900be017808b03ad234e1ac8b92918f05f40668a650be62e2227bc93b09ed22fe7198e4891732acc55b8ba088372b84543406b971a3bf42d18ada80c7018c035841a89cb139427382309147228c5c941cd93060732451c4b90f15224649287cc8dd319bc374488d91722d7c241425784ae1d62431c3590ced21362db88e4894b12945ca48418cca00aa043cb89029a00bc43189cf00c6021a3acc8af0eb1027604e8b88836706cc5c247cd9726157c1ac84068c072e1430c860285d70bac5ca45798af22e123d9c745028d1e9625789088f071d243d2477f972a2da44e287088eb319a419d473b959a1d24420467788f21a922ffcb850eea19da0d9c6190bfd058e43c898f036505760ae8163105518d60df881f057d18860bf84068bfb0f1c30a45e798b2255a2e9cc4b0c05009e25980268b3b171443444d3970e063c02b876a8637289c0e240218042008c5c6834706360c8c2af8150894b16dc269418183020d4c3e1412b8cb604ac2ce428d85a20a32228c0cd04d10a3e4dd83c708fa1784066845506ba01bc5c141eb970a18643e6403d807a2e320e6c7b3039a07aa043c0870286070a00bc5fd11261f3c00b8b8482470b7c46582aa823f1f3c2b1852a806b00d43578b82806b00d45ca812310ca2e1c44880cf111a225444c85f317122d141478b910a7618d408f83c708e61b7c13381cb0ea61d34310859d152e2a6c54f80ab0d02280c4f986150ba62e34371837b143619245c1882510990a3e3598b8284b322fc5ca41278dbe24ca01ac035043216e445140359712179c2568123006a21945c38891019e223444a817d17222e0c1478b8d07721d640e587530c42248c22880ff0572202c106859904a60964044873b0dc61e0c25281268eb32e343bf87588bcf08345c186af0d5612b45c886df0b01048e091885b0d662e0a276c309037d048e01a80cf02fa0ebc1b1836508fa231c22d846309da146c2f3836506c6048c1da86e28bcf268c2df85b10f22132a276c4ed09620ed437144ed806a05f429584ed06ca0d8c09183b50dc513b623e83af0702268c2b484ed014a179a091c17d0f26048a463c6b3170500d65c180cf02fa04fc01a467b972a26fc0a0413f86ca009201ac3b510ca1acc1478b8d019e223444a8b9110b627b41d7835d06c61b8c33d81cb104a21b437c890706ba05f415c8793025200d43e7851b12aa04fc30e814f13fa09923bfc6ab0d5e207c43684730efd00b6052802c917f1b7c593874c8eff24743bf4865917e21945c78b91112222642b78b95164a160c5428a8310da2e0a45fc56f10ca2e3c067817d172a26fc5c1886d03960b5c13482b90566082c37148a3895a239a236cacd08d908be1178b94911712242f4486f98b2256a432c865019e05f41b1836505ae21ae15c8ad290cb216c3598b8290b7033c23e83d489b30d6426c422f895a0d8c1b2822f0b0121364eb849e90932e34243832d12f520d65c9835912f911b62368b9087a3295430c8acd07a120b602581c2905324344af4815970a1c7c2ff480b857221ba2fdca5516662b2445c85fa8fff2e4c258840680d329bc03447f9972a12b451947e1869e1d9a3eec0e101ba03fc4358b908fab198c19d47c78dc6115239bcb870ac220b22e4c5c912b919ee067847d08b5013e02781bc8a6b19ec29a42f78e6e0bdc5c247a384c62a823cfcb8f01c6039c19e89b30c8510ee1e9879d17110e4e23e8996860727041814111822210ea113c393044d107e5c78a55083d196632c8b848697098c1a5438f871e2e523c8c2b515a91bce3c887d48a4303043794307895a1482162c307058907d645881f4812b02545c7471d81da1c723c7c93b06ba1152313c627170510862108b928ed728c45c342e785ce2e3216dc2db1725004e0098b9284d71a9c13542bf8efa0afa3b3c99f172512a62548b948b0316045ca475d8ece2e4a3a7c0eb10691d365ca85f718ce160a39ec8f71711136e26d8b948a27274c28944519712114432d40f585be03d239dc8650ffd00764da88148033007400c81ea8e27008c00f81ea882f171420b46fd93a61d8a313c6fd0eb90dfe5b4862706fd1416197891d0a090dfe01b89a080630e24018837e8cbb02a401641f18cba07c2385cb93080e2f7c30446f389221882249c4c1060a124c5c74579916615e2270cb930b0612cc27044ab9726160c25984aa810f075c01780868a4b0d7429246e5858622cc15644538e9a1cec22945218b72148236dc7bb0c091b2e0b98b848d73203459385f68cf70d645c64051970e0b5c0284677970a1cf442046578902017443a4635939a272c3a784728c372e1c0b981bd03ea015c0d281d88c2b0d6450c431f86020c7a2e4cc2b12b100be0eb802f0461169603981d197b6074229dc53b172915fe5c288b30ede213a2bccb850ede18022aacb9516d2271429dc93718d6212229cc5f10b9d059e59281668a6b2e3423c82608823238420885fc802f05cc3114011802e004419a85bd082914a607180e5094114963e785248a3f0d7c27145198b121e3c4f24513903a) (ReplayFast.packedGroup 6 0x76418586eb060a024c0668181012e06f225dcb8702de1bb40ec43a1949a00dc27b422992721aea05ac9c50169030606080c7074108766e88b870452087425d45318a62034458b46799712389c1e986788afb0e542be4355970a2b3430087bb06aa07123c1c2df119609c2093c127172909fe5c6855f04fd1d9645787d485270a4c7088404807b2e341ac803c80272e4c1ac80128dd322bc3744759811a01322e7c76f14ed095e12b8b828a0304c42804375814a173a05aca4d06e9023e05a84c48103023c04040c385ee2a444228576812f030c10580968d77241c35d46f194aa26e236ccfdd15723f7a135c18b170e09ac0be8b8488a70bbc2298dbc8d970cb42e28487135908a66e882288cf723fc33d869b93de3c1a15ec05905790ace0be82b9056501f630e807c8c2f2e3c4e087e689772a5440c857483672e1456681b287831dec4cd415f97261b8c266401797260d641d78b8f03de00e45c2815f05c22e2402e8535078a0f044588567002d057e5c983af171e07bc01c8b85078a0f04458856706b2017435c8535002f12ec46987ff078e0f0c1d78b8f172a2e445928913078217c43cc8487102e059c5c989c90d36057c0fa801712f2277c0d0849f0ec2185c0e246b9971202a42ed8be7108d0bbe1778ab513ea25d417c41d183a22e1a32bcb8d170e195c01e46338db226ac31983d30d71190e5c6835f109117065c78b390c8515965c381e710f914265c382d70b810f2e2db832d07950e8643688b30ac909fe19684870a1109d613a83a1039d09d613f82748a132e341af8509037907ae45e81ea852f017414b4331971a299c198443d879a217421e46b99c4a2a420f6c81f03d91a7630c8a4d12ad19f67178800810b02140df404d809a2e3a114c2291bb627d42298dbd144119d65c78913167219d43aa423d8d3a08f2013c0271729145e3e185168a8f214c2a3467b9e46287a32dcf23145519667908a2a8c9f215478642f19c8e0bc2319ce470c65040e0818e1c8b53040c70f400b8206002a17bc2f70b5115d617b8e1a85df0bbc2ba459f85de167a225c7cf0ac61822160c16f05810eee2f8844a802b00541dd45d39012174a307c8a51729147e06087dc858b147c5c94227858a089a08dc81b023517f632c8b828b5b2da44954087810e2e22288c511171d1696354867c8137026c5c9456f971202a448c449b8c1e2e1a0bcc1790935059e0b38b948a431ae45ca45078eb22e0a26cc2dd111511b62368b90897b037c33d44bb8fc22e4a0d5c5c7035501860628060896b270425e401f803e2e1a070ca8501c104fe065813e857f24f415f43ad8ede1eec3c14375927620c21a8c4b30e7108f634f864f04790a761a8899c845308a42cf4293971238942e688be842f12ec5c2415f80721b2a095c8ef0b3903460af8b87137603440958b9308a226fc4e085fd171a2e0c1498363042e05f2149c3ad019a0dd437142178c6a072c2f8880a82bf15bc068412b81a203340958507172504ae4dd815f13820b5c4df8293053a26ec1e3847d019a116c41282d315c629ac1ae82df042e2bec5828b0902562e0a0afcb8d0bfa2e4a095cb870e4e2e2431a87530a4204ac32d826501fe057c3b2837b0f9e1bcc0dc890d0fd10eee25a86f0842f0ffc06889bf10ae13645c98b8306b22e34066821710da141a10bc217077513664dd8a6a877715bc5c340d181a22e141ff40d1970a27040688b8d103e26ec1e38b830bc201bc5c841718b5a05c2068cb8513760eec26c80cf01a2034c1ff8857042e228c5c344d9971a17f45c943bb89b22e4a030c3bb00c10a165c382df029e16920b8c28502e116ae4228ae10b5615b23d6c825146e116a3b3c37b10de1efa031c06303851afe01c8b8e85a3242c09a4087970e0b4410c818b010d144659c896e87472e4c2b0876682ef2e544d98b4509b501a635f8b6900d1047608e817686632e3449d8330839b12cc1ed41319706186409840199fba3f7c55d85111bca379c00c81cd10ee2e143f887ad170d0e561ca83a31555133e3b084ce91cf171c2db85f88897098c22548e58b321816256858c8ba71dec4c445a780722e1a25ec81d097913c656684f88977174c30242c185ae21aa0b0c36302c21b8a10dc5a7058211a410d4027804e059a011c4ad11c9007e0b98023003e006c2b084f0893712ec24d4803895a200a2abc61d0aad239610683b2914b2d1424885f4907723a4298470d97221d04386460f9076311c48d40bf970a031c05f8acd0c1e2052043cb8717121584043486197260d3c39440fb88fa03ea3bcc7cf0a862e445c288bd0ef10a064308281171121367b18a251ec90ece1d9884c8b832e1c02e88a4891b0b4c2af848d0b8217a20e8c1d10461154e5c9834712f9026e2a9809a87330e6413f425f971a11e412f47d182de1f42469c4b30e2d069e2e38b45034d220e23e83c108a9124e2498b908cfb23643168a6f0cf9114e5c38dd10bd6114a327c4051579166e5c9818b111e220c5ca8b2b09560a3c5c845178c62297c5c14397872e145a099c32102661eea15bc2c9056d0ea62a8855d173d028624c826a80c72e24050806304e10a961d482a51726234c2af8406875324945c940b3970a182c3274087970e166c1d480b3010d12de25b8a288023121c054832700210be617782f891c322bc3378b390e39))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c1b282c0817f02fc30187cd0e721aac331876502262e341ae815d105604e427c422f972608bc39c429785ee292a142c7cf0a550a065c789bb0ea909ae5c98b8505ae062c066873906ca0d8c435425d86c6220a009c9d316d225140094257971a095c32141378b7e17a2009c6b3101a274c4e880370e62004c3bb813684af029414b41e59dd22e3477e85a30ebd049e01b812680d73bc403540098912002205fcb910e922c9c4578acd017e17fc3fb41e194ba119c49c86f883bf250c35c41a197062e3c3378b91164e11f440688af0eaa1bd452a85110606215c08786df0e1a1d040d0830f0d7102665c186a701ce02620eecf510d2e07747ad40339ea21b143608f5b07e23cec01941dd8cb21a6c32d41c18a6e21340e041db9ab21c546ab41d992021b645d041d3818a0dd20e8cd591aae2b8438a8a8883831d5c3ec41b588fa250208ecefd171a18ec08e40f381e6268a0d8c0570f2d013e3cc804e830b0f0c1e386d083033bcc7838394800f168c00341699c7a0a0471d411d8b4623fa085c6df02ed041e4dd835909c103d636f84ce81af15840b981da816b0d3c08040ad88f20d641ea409981d6095a049c7730a8a0712032ca51131a255a022ca5d0a0100f63598b69016900ce778803280271f2c16f805f1726004c4668b91007a221c5c488af077a05cc033403d8f96004c4668b8917260b7c02f826b077900ce327867a80272e4c01987cb05be017c23e8a7b007a0d7408380131722019402280cb01ad0116019847d0f9622bc02f80f514162e54022803308fa0f52022cb8f0e8601145ca8b91081209a4093406582e60d7423e82df019e1aac4428a0b0cae207c5ca85270ac20a12009c03d020e00cc02f8b850c320d7423e88af0d4a2e440338887110a1dd43a18b8f075e2874331811d103e004c093403d80be0b7c23e8a7b17261f2c457803d110e01945ca809902e602b40228b8f075e024c06580d6812700cc02f82df08fa29ec3e5845501261b8a06bcb93012624d43718716815b2e443e582df115e017c3a4814703ca076204cc03d110e22bc0338b9080270f0c23e8b93171a27741ac8013064e24fa032c7cb007a221c02f82df08fa29ec5c988af1722019c0b98064807b042c3e58b9300be02640b48b91019a2e140b9803300be0b7c23e8a7b0f9621d401e818500be11f43d48b8910ea035c52a80ad030106165c783af01261b8c22a4181970a05cc457866f0bde21e4470870f0a9207143e780050dd606d20b4cb85172605cc16f847d14f6033c35786ab110a1ea443a8b89172201945ca812704b21b7c1e3854d0b8e20e429384f313b502663e5805f05be11f453d8b930132024c3714099821611f45c987cb00be05a45ca8b910e922c9c04c8b91159a2e5416f80cf0d5e1aac44287a90fee1b7c0c28b89107217da04cc18b172222bc5668b2709060b7c3b58561109207645c48073118a233c0668acd0e92186423e80d70802191428085470e3222e404c416980be0b7c23e8a7b17261f2c0c580648217017c16f847d14f62e4c1a7810b170a010c086cb93126a1082085c03317260d3c57184ff08ce166c5c74101875e219a019c033115e2e44033888881b712fc280406780ce2e1205bc34f08ce1b9a057cb93095a164a033c749036500ce02f803306ba24ec1738b9280671f2c16f805f172605cc01988cd077a2e22019c033172605cc5b48b950f960b7c02f847d14f601965c9809302bd00ce019816f00ca0f1c1e18b95089e2cac255406582de1f2c16f805f00ca23345c483bd172501960b780330d661f2c16f88af00be11f403280af172501965ca86b7016e21c42e38a050966019c03281d8815f04043598033149202b43e5866f021a0b2c12e88e308fa05bc16f88af00be29ec5c889130bf602bc0b780db0396057a057ca43125a06c4033810b007a231447089670b922b0c05785e506350436457860d0691042e33881690719040616f805f020102b608680ac820311f40218a7b09721d72056c10b0dd1019e04f85bb020a0e32019cb8f075e00cc2238067015a04043598b69016a2122080cb9517b61332056cb8f006611a42318441015a019a07bc8f90a0d02b60ee81e103be268a033cb9300be0b7c3e5817303b10126566869c80672e3c0198b69172a16640198b6917262e542db84ad0b1500ce5c98b8f00be1f2c0c0810100ce00cc02481dd03c214bc0b782df077a2e245c881d10aaa171c23e89a2809305bc16f81d88067019c0b7818102022e3c35987cb115e012407b86ed0dd60fec0568b9117262e5459381d10b8e0b7c02f80330ccd03de3e582df00be05bc0ec4067971e166445786b301ee019c0e08b8f0dda060430e804907ee0fec375830117260224119817903e903de3e582df00be05bc0ec4049971e10a402483f680cf2e4c5c785990f960b7c02f816f03a62e3c37683f7046616dc4724049811a0b7c02f804900ce0cec377847d01ed07465ca85210bb2274c36f41818f960b7c02f818106162e4c45781d1171e1f2c16f805f02e60764376859907ed0c2e5c8855517262e240b983bc83a302341a44181971e1f2c16f805f02de12ec0c08b930ac20c2c0e884e509d2199a185ca4d07f213045c787cb05be017c0498561076a190c24f87cf0bc5060602f87cb05be2e3c25d83f91726017c3e582df02de) (q (ReplayFast.packedGroup 6 0x286a181c4cb075214aa16ac17d06ca1b8c49a81cb001e25fc0df403380662e3c5ca820d09510b2e5c9872902fa0d4c1a686e0846f230c26289090f0a052c11b8276849f2e1c5c285eb1b7637446988b83000e15b43a287db159a180a09bc6df0e4100ce0198b8f026e2e4a003cefd000e2e32019c033172506467e786d681c70c540f64033806617cc01981ff171a038c5c88b8717062e1446b8619159a0b4c49d8a4d019a29cc15686e502fe23c43008190839b3f0c0d681cc83fb235c27641a197062e1446b8619159a24ec52684370e8a06461fe86ad0a0100ce0718f3d1ca62e445c6803303223d440d080511e8a3d5c5c78191075e0ed401982b902fa230c10486e30dce118c06682ab05ba1e5403e8f3d1a62167c708810305b210147298abd03ca08f411784dd1ea205e47de83f10f1a0bec15783151fda066a0d0ce111a620b6470c8e251c5e2e246e88b87170608944d582f90bce2b346de419b9f9e05640f641919e7a34c42cf8e1102060b64729823d080a2af411784dd03ca2e3c1f886c3076a2e345c48b91170e038c01982af02fa0ae470c8e251c5e24ec5c18a4d086a3ef406683af00fa231c46187950556048c10482dd0dc61b9c23181591fda027c3e787b9135601440c8819b17122d14114893b149a10d430c88d706120bb427c81bf0d0e1e6a0cdcf45021219fc0cb82fb0d1a0c547e781ec83232e345338b89127618b42d2824f077d00ce7128b89171a038c49d8b911706293421a8fbd1e7a34c42cf8e1102060b642028e53157a0794774823d045e13745c78e191ba22e1c5c28dbb0bd62b3430c88d706121be417c863315221ee43e482ed037e01444f281c5107a3d140cb874512c61d44346843702fe06441618fed00662e241d580cd024500ce7a8803307e2008c345868505f606c40d08fc302ba06b416540e381c607fc5c7819b14e507367e780230dae3f4c0ae8fe70399038e5c780e302fa0ae406688c304160824371847d07a9038e5c780e3033703341da825d10b9038e0668b8f03fa03345c782c301c60d7423e83d481c72e1c5c28fed170618645c88acd086e3cf47088d3105b238647298dd11b760be42f5863300a23d147128a911eea3ef42cf8103080a2af40f28b8f05aa038c21d89e5032e1a340c889270336297418042d58e8a18645c6876714ba0c020fec2a904160824371847d07a9066e5c28b830c322b345c384370e8a2e3427c80eb0ada2e2418485eb1b7638942d18d310b3e040c16c8405157a0794774823d045e137477e8dd1093e1be40cd850115323d942868fdf0d86240c6a18fcf0c720b5455381fc86030ebc0da42ed86120bb217bc3b50e0e0f52111c2b904450bb623781be844b38947178b891356089431942d98b3e114a165cfe5039b073417a42c1972a27443364295972a2d1414a421b9f9e056410d429593661762147cefd1dd227540288ef1006607740fb427585f607b2135c57105b2121212bc6eb142e070a0fec3130da607f210dc6d3043508c60bc868b05f6161c0f6422f9dfa2e342d186b4843705744a382ed1fca0732108c78d03ef18e449381ed8da6251c0ae8fe505ea07362bd813883633da418641ad89923f5a0d0c8a90da906467ae8f6e82f33d6c36241659eb63dba005c00b0d3d057680b85848273405c34a404588ce0112007c00f0fad04de1d780b68243037c0f6411b8aba04da07ec6ad0df903de3788b8e81e70e6413a401587920052063c8d10ba503062e78b86817f03045c1409f87222e4a049c17f039901f62a0821a80e708440bc406b818e12f2033c2ef0ae90146774806a805b29343df401f971238942e6867c802700b45c48b83017e2e4c5c8801f0e9222b400984ad172a2c9c2b084b3031611b456680990c32181c48783ad105e01445c980bf005a2e2425784b10321014630181650ffa0712016c013017e2e4c00f88cd17061a9c5c88749115a12b45ca880d164e12cc2368acd0e86243c4838b8f005a044c49283af171a18a40288b830d4e198c3b286fb061d014638f87f70236024c23e875b104a116a016cb83101a2da420586630e61007e5c188af17262e144328013017e12bc258856103160b5c484802d095a2e544068b91164e12cc5b483a713321c245c783c713a627444f5805109e6007c2b9809f01e610642748230805b11f40908b8f07aa0d941604013817e2e4c25884af12122e0c009847d00e62e4c5c1802d115a02fc2568b95101a2e44090828f0e12225c0334073971e0f541da86e2802700b45c980bf096212bc48482d704ae12b45ca880d17222c9c2b084b303162da41be86b30e12274c4e880130e62258441c8073171206c42ed402d88fa2e4c5c28865017e12c4257890905ae095c5c8818b170604845c783af016e26dc09c83d5036a0d7428d86e314ba03f401680a501ee15a41c083dd03ee22d43b3829500f904e64578b9310ca02fc25884af12120b5c12b84ad172a20345c88b2709662da44cc870909e6274c4e88727057e11743e288a682432e0c457847d1726219416b80bf095a2e544068b91095e12c425981670cde068443c83af03ea06d405283df0ad1044e15280ac817f2e4c05f834f0e7102fe5c8826b159a08bc593880d0e9222b45c9818b1706186405f8b930ac209ac0c587170a5606b408988ed05460482089cb930e2e) (ReplayFast.packedGroup 6 0x2567f68033170629245c38b91019a2e145c481ff05a61b94539817f109e0ab415d82b502223cec77e8b8d0366384469882d91c3237446dd82f91ca617ac319867903023d1405384eb07a6389c1a784510b3e040c2028abd023a2c9411e822f09ba350c09d85cb1222025452786c30cfe093c300868d062a0c5c14b8fcf01a504ee5c482d3014e012a084cb831492227c0df8a110dfe0a0a069c1ed1f7902ce5c980d300662e4459281090166231c157829481672e345c3810901a62e0c0198b91019a04445c281b303e20d3c5c28309164a26cc4888b450bc229ac22b86f7030a21cc3a78a83103a1edc3dd8769016606fa084c0d3172200cc5c181ad021212d40be82b9164a033423e88c7055e230c262820b041203bc37184510bb210fc2e381c710d104267a88d310b3e384408182d91ca608f42028abd045e044479d84dd170e386409d81ad1ba22e0c5c680331722034c10d8dbd05f2089408e81791dfa18ec0be82b9164a042406682af11863bcc10582091e0e1b8c2be845108ae07743688fed10c212cc7e78197122625e43428fbd044e09d210dc861036506b67088b8d0066394c0888f3b1722034c7a88b851b76086c5c18b871a62167c08182d9080a2af470c8dd105f217ac319811d047a08bc26e81791f9e06b2108c4fd013d046e23d811a835b12d40d9834f061203342288239035a23ec1e186f705920b747ba84ff08b2027c2358fed0a6605647de8ac70421086e7a88d310b3e384408182d91ca608f42028abd045e044479d84dd1c3237446dd82f9170e2e142f58633023a05e45c18b8d00662e440d9834f01a63bf40b280cd035a0b2416e821b17062e1c5c680331722034c5c281ad05ba0b240d9834f08a2044459288d705e21b7c33280f685e30d3c3508185041a12b42db86050dce163c2c8846505e1086e7ba8a6b09fe1164493846b062e3fb47de821a835b06cc1a780cd08ae11f42288b25014e131408d81930dee06b437388d708d6119417a86d1087e12cc0e4866510ba124c1a542f5898a064c053834f041a12b42db8597055a163c15a82f189fa0ea4304413b8be60b4c5c18b8d00662e440698b8503660d3c053804b0276158c16a8b8d01a62e1c5c180331722029c0258b85096a06cc184826304710b560c987fe84730d3c22888fb0bc104ee5c384b511b218b40d98b25089a20fc41b8531150607f406684eb0359012e06684eb0095034e5c980d30be62e22069cb9317062e340198b91170a06cc09d82d4814f065406984c481072e240ff82ad054e217404180a704720cca16acb8903fe03342758a73032a06b209dcb83171a00cc5c88b87170a26ec5c481ff164a033416984eb14e60ab4372817f032a04ec148429785ca0d3c25683410f7a269c2c7855112e60ea2148cb8903fe171423e80a90ade098c43482391169012e16981ff0b8a11f447981d10152098c02580b1039e09dc0a285ae82d305e417d8d43046207b418a8a8902a62b840b4800683a30b4c066865c82cb350c6988b830f1a05947ab8f45030207440b841ad84ba1e8a0c8c37b105207120aec33d083d04460888b9282733f0c0d6819102ba0bd43478138846f187424f4111822202da092c2d303fe08da088cb83171a00cc5c881b3170a0ae40be811103fe230a088cb83171a00cc5c88b25052226ec1da81b3170a0ae40be8913127629541d7847d019a230c26282090dc61b9c04f83df07d21f3c46d81250aae06f43858631096603a40888a230ad10a460198b8d17062e440d982011709089e3d7883d06f610d4309852512a5080615c817d08fa033417b88c282772e1449d8acd12260f44300813b06f507c64a78861170a0c240e6c1fd128a28ea0d9c913159a291a019cb930ff200cc5c940eb94de24ec1bf40e78be21972019c033016e2e3a060c801109606ca05bc3af016d00ce5c38b8d172200cc5c180c10d66293449d81b5170a07c45c180c1171a00cc01e8b8f00460fc479e8d310b3e384408182d9080a002c77486a31dfa168c35a84dd1ea21b0452683af170e2e447f6893b086a38646e885ad170a36f40be82f91f7a11f41da85f3136e389471781b303ca1e3417d80eb12760afc1d085a50396038437180e7005903ae6a180c300a23d147ab8315039a06c4345819701d63f3c0f641f18be62e220dacb8311661dbc30c8acd026214043e487bb0f6503ae7088019104e13ec570843b0ce5039e3e7809e8187384469882d91c3238bc5c180c301ce03ac21d81f08187384416c8e191c5e374417c8b870aee030c0da41f18ada0a5a0dac2270836292a0d9c80105e21e742bb8a9081832e3c0608b890152058410084d105a503060608b8f017a2e3c01981b30182205c5c388cb001d02f64778160801f11f403e83af057205f406683b5036a09741ea86e308c60d9410481290962003c3c8886b1242053c16e8303017a0a4456e8ac0818300cc5c38b8f171a2e445c18b850c322b34060830911660ebc23e80cd07aa116c1ae81e110da01120d9cb8f016a2e0c5c38b9100662e3c0d941618b8a0ebc23e80a902c20f5450d85f10656236c1ec83b083672e341d781b3057e08a40f880cd119617cc1da847d04ba0b541ea41f18be62e220d9c2bf045212645c2857f11661dbc30c8acd036615e439f886d0c6a11cc0f8835509f2243c1ae849f14ba))) (q (ReplayFast.packedGroup 6 0x2e1c5c488ef164a0afc48986350dbe215c090832f012a01da087c6b314920b1a00acb8d000e0054087803d1705043e5c38007170600cc5c68b93021e2e4400a8b8503660d3c3b788b313662e0c5c68b8503662c945c381011222044208dcc350f3d00565c48b8717062e340198007172202a400a8a85150611f4073411788fa0c62087cb89172617ca073cb25057e2954489863510ae199418c401597262e0c5c68033000e2e1c00a80e71722043c5c281b301c603341a78a0a822329544bc8354821f2e4c5c485f2821327fc0b086c881cf2e0c0198b8d17262e445c481090066001c23e8b931722059c1a780cd098e1164073410983662e142f940e797260d3c5c482e503fe15bc2d986f704f20842071c6b316d21caa00acb830066001c5c38b91002a039a042cb25057e295448986c90c2e0e140428ac301c2127c3098a4e802b2e4c5c4820501a22c9446882df08fa02a41e185bd0f060c1c3028a0101c608fc348810916d217b455f80cb002a0cac26082e9142a1b22084c0d1164a14c44ff89130d91039e5c48007170e00cc5c88b250b8a09b429180e7111d01de5c485c5015211f413d8417134a01dc36440e3971202a423e820301c60ac2073c8d105be1d342c183c708fa02a41368203016205142f8865d105a03ea071cb8901521344073409588fa0cbc28282e30bba04fa003cb9300662e445c68b83000e0254069c17d10c202ce52a8613086a0e1c1ae809e812b00cc0888b91000e2e345c1817d05722c94461820b04121b8c2288861013e1f3c52a891312f2185c36387ab0d91001e0888f3b1a62167c708810305b210147298abd1c3237446dd82f9170e2e142f58633023a2e0c5c68033172208f411784dd012a001c069862d01661bec3ef8611132218f2059cb8503660d3c06680b308ae038a059c4b5170e236431681b3069e033422c8f7506123d44505847f0bc205e423586f7098a0b2416e80b30ea21d1432f85d50ee2307408740b382a61e3449383170165034e5c38b8d00662e445c28b830366001c7ba81111e7634c42cf8e1102060b642028e53157a38646e88dbb05f217ac319811d047a08bc26e8efd1a86034c2e586c3022e076c0b881811e8a19fc49383170211045e0888b850066034c5c18b91171a06cc1a78095000e033422b80e2821f277c1674109869e033422c8a0b08fe178423586f7098a0b2416e80b281c72c945c281b3069e11445278745170e1d441a78451019a2c9444185e10dee103c20684c5024a0b7c1d587c10ed22a0c485887b013e10b43e7898081a72e1c5c6803317222e145c181b3000e3dd40888f3b1a62167c708810305b210147298abd1c3237446dd82f90bd618cc08e823d045e137477e8f5102ca05e44938317171a00cc5c88b85170606cc00380cd0bc21bdc26282c9069e11fc235845905ba282c059cfed1f7a066a003cb8517222e1c04a830900662e0c5c681b3069e11440598b25022229245ae8b63148228e451f88d7113e042409d87bb000e18b446c84b503fa1b7c4858893035e034c07286fb0c2226c431e81a3117606a2069c1c50822197c3e78182800f2e0c5c3803302222e445c28b8d03660d3c228809511ae04245928a49016628e451f813b0f762d745b181f11f9e3cec698859f1c22040c16c84051ca62af470c8dd11b760be42f58633023a08f411784dd1ea205e4184889f1fda290477e8d4302ca034c7128a910a3206047a28f570236039431286110346001c106811705920b7414c809f1f7a043c299853f05f622ec56381d901c5045e5f48209041603341a780a705561e4c49a826302fe236c373849b06e214b2003cb8d170e18940728b83170a18440d181db1fda03340d9834f0bd636ec698859f02060b64729823d045e13746e8815505be0b2416e8fbd021e0b0c45d82a903b205fc37b85d70dce170c5d08465000e081c11884fd095a045a08dcb83170e2e340198b91012a2e140d981f11ea2044479d8efd1c2234c416c8e191ba236ec17c8e530bd618cc1a784510166034c7128d4315222c945248a39147e04ec28c81811e8a3d5c2cf8103080a2af408e816511ae04247e78fed047a08bc26e883d023608340b48fbc82372e445c28b83170e00cc0888b8d03660d3c228809511ae04245928a49016628e451f813b038a1d14460883d03e23d4479d8efd1c2234c416c8e191ba236ec17c8e530bd618cc0698e251a862a4428c81811e8a3d5c2cf8103080a2af408e81651f9e08f411784dd02f211f4184889f1fda046c16f82c905ba1f040bf809f11861f3c299853f05863ef41678433049e08c433283ed078615a208dc0cd17062e340198b850366394c70886e5049e1a1418b8fed019a0d3c15682a702360ad415d86f70dce119417a819b1f79060e0bf809e821f2e0c3088b8d0c4a2c940878733036e19944ec86370e221b7c4498ad7088905565c28b83054e1b940bf85fc8277060c0cc84a28213292459282d105d9034e16980a7009502560198b83171a2e445c281b3019a2e2416984eb014e2abc5c18b87172203345c280b3171207fc16986e514e605fc42782ad014e13ac0198b8d03660d3c2288b25022229245ae8b63148228fc46b809509ea0a444888a3b149e1eec30087cf158a042454280cd17120b4c0ff8b870c5a29cc0bf868902aa194c29684af0105) (q (ReplayFast.packedGroup 6 0x3ce5c28acd170618645ca8437020a2a3c54f8769103a0df2034cb8d090203341ac855f170a0b4c2468069055a025419483b706ae0aec4788389122e0f9c1f280ff01e609520ddc9c5149a2e145668619171e040c4bc81350e7e1db450786da83732d140dbc60f092231ac2ec41af876e0d5a0d6c18d172606b45c18b9103462e140378b9303662e3c1d78acd0ab213042af835906ae07bc5c381a105860b543f782a9076a21720d6c1ef000d06a65c28acd17061864098889d121e0d5209acb8f164a1742037c18d03462e445c28acd170618640688b95019a2e4c0f7806f170e001c5c7861510c62c9448983c70dee254c09a811d086e1d140f440c38316030c2af835911220b540cf41a3834606340038b93044624940b687ef11da04f20d1cb9302fa088c49287cc833f11e44f4419b970619a4387837283332e3c42b875483272e4c1d787e306b2109c21184cb013d06365c18b91031a057c5c980cd044506365c38789172503d60c6816f01e90646492878682e311541ea8170830b11e41ac80ad08aa05c61e38754822b2e0c5268613022a04a4015416384520afc1e0847311ea18d2068cb91170603440b885b717260f0c472816283032974526830082f32e2434088530e79058e5c7866f02c505c61e184a5172505a67a883f10f69059669882d91706087454a8d591aae21143878576822b2e0c30981150e6621ba0afc1eb170904a65c1866308ed03d639d8b8481a32e4c0948835000e05cc25b815f039212b438b836506822e442b0828506ba2e345c180d1172612b41d940d1971e244c52a86c705e628cc5c7891301a203d20b1cb8f01a203da0b0c6e301121a420aacb830c3222cc3a580c10c8d051e3ed87450ede051a0a9c7db0f6505065c288b3149a2b3430c819f141901be04287d3000d00ce5c18b85116601bc0d980330b4e2e32094cb93025212b42c04033970a2b345c186190066078c21b412997222e145668b830c3204a45c780d100de06cc4898a5512f20d745c68953172612b42af87390c422e1c4b181e8827707bc6e841299726008a092c55f07120e0c197832900be09cc42e8705138502865b486bd014104865c783ff0205047616188b3118504165c18a4d170a2b3430c8355072e1ac41764103971e1254420806e81f324243e940ef841e07fc106883a81cf0c742338460801315842df800881bf0ebc23e83b50f8d03761ae893b08a901ce23a807281b72e0c5c2861901b5030e5c6856b00b60d6c12f4017802e2862042c35901090306260808d13c60fd204ac76f02fe1312042c0cd09020f52039c46308c101a60ff806110ba29ca029c06900a6070a035c3cf087900fe0c98195007d01a6082894c80672e0c3568288802b0f1c4d9862e801f2e541b38a73079e0f3442e4007800e1fe45c9400780662e345c38b83000e2e4c00a88cb012a0afc00789b3003a00f403584ad17222c940d982290dbe1c9c31a88a1039603843a98b6504ca01cc18383b907ae02ac0348363042614e4371407382422c944d98a55149e1fac042406b97062e1c5c68007002a003c019801d057e042c5c84069970a1c2c50d83e901f1003e5c18033000e003c04a8b8d08fa0f0c066878f041a2e4c0688a55170e0afc5c88b250366244c5c2817d05660adc16e84ad0b6e008c2c68617085a04d4364858f0b221b7c0468813060622d404f85e3085e1b8c33384ef00e5003e5c18033012a2e340078b8503662e42007c007002a205c0198b8717062e4406184b500d62e0c5c68033000e005404a8b91170e0afc06184b51f7a3f3c5c980d300d23dd4353862d1ba234c40d98dbd05f2048415c817d1ea2168c77e859f1c22040c16c840500163ba435186b514aa205c4658fed1c3211f406685f304ba38940078e2f01823cec26e81e502f204a404f812506ca158c56c879310d6178c07784b104c61a4426a808d1fba189c0fb811d0f1901ae44b806b0e4d030e5c88b87000e2e345c182bf002a205c019847d01861dec44a889710ae01ac073814081872e0c5c68033000e11f45c88015102e2e1c06180dd01be04ea061cb83171a00cc0038015012a2e445c388cb102e2e4c2f98fbd01a6168c77e8d310b3e384408182d9080a002c77486a30d6a38647128e2f1ba206cc6de82f90182275431580cd08fa350c15c817d1ea20afc7f686df02ce3dd412e800f1e7607940bc8fcf0252027c09283650ac61e4c2f184b1126a098c1dd80a5018613547ee828e82771aac073c4090156039a094c6df1f7a244c5928a55170e1f3c1c387610c8218740a981bb0f1a07dc41e88770cd607e442f875304c904965c180cd1726205c5c382bf0dbe059c12e88cb12262c9415c817d013e0d741b2879310d6049444c8881027603fc0948a6d04c61d64348413b970629543fd86f302c619ac0f44125970e0afc36f8121122606cc59282b914aa205c03585f70c6a1d4c28f824703721bcc3f684de82432d7c2fd410b964a042a08ecb870a96070456b8660812b2e0c0038b93069e00545c38861170a16b42f084ff0dee0de404f401597222e0c5c68007002a2e1c04a8821104608a431a409597222e0c5c68033000e2e2400a882110462e1c05480950afe2e1459282bf14aa244c566881f0c32215c08b85790cd6064204ac015041e001c5c88b83171a00cc5c988211046) (ReplayFast.packedGroup 6 0x2c9c14082c1002a15541e08ae7022a1df4393847d075e006c01b80fd08de198c49985d9130e02ac0d5871d0e4a15a441581c503d210ac5478064802b2e545b482811712171400a835900a500565c6803d08fa0ebc05480b100c60052013c005004e001c065406595161922031c0c701d5014e5ca880d0d96157c3bf870a804f00040688b9500a6205c0048b69000a2e0c0be8359004e002400080d100a61554002817d00c5009e5c7849512261a8401386650ab61b7a031c3af00fa0d640668073056e0acc04d82dd173e16c40c94053800a2e242f9402f93ee21c200dcb95102e1acc5b488af0582031c4f580370cc62012002cb8301a22e54000801f00121acc5268b850c3222cc2d68acd0ede01a409888b703422e241cb80a1171a0a94002890f090e0504169882300a6038c00d80c4803f2e1c0658b9100020344004801f17062e5403086b3149a2e1401986191166102c5668069116e2e3c017800917222e145668b8300962e1a017cb8d12761404032843501b6100c24b874502ae00bc38f821702321fcc238865480970174196856106b214d4419893b0d39007e2ed8b86802b2e2423e82d303a201e403140099722007c0688b950002012c00a804d00ee00245c280070197033416b82b912d901365c78b25170629544898617002619bc37a8b870782013203bcb83003e2e3c52a891300122e14037c32d0abe0d6438584af096217c449f819f0bba016428a89df046e18c200fc3af01a22e540008015102e012c0048b85170611f403b8b8d00de2c9c0098b87057e0f0400f8a55122619bc4708857022e02ac42b89131706295459388af006a03340698763073a03740e28137037d007e79e8001001211f402583af136e01bc00980f101a201dc5c68fed0b463bf41f88f511a62167c6de82ef0b52002c5c28f751dd2007c0048b8500fa0c040be80cd08c60acc15b80ca803f035414986a3003e1ad40f284dd0f1a1b0449383171f9e07b47de40f19b7a34c46e882f9170e0bbc5c28165152a350c04c857681ab074c03e847d075e26dc2e288ef01520b9410180f10256109455685f10e4600940e181cf028a04bc13b82cd01aa07cc285816a81970b740ac406f80122e1403b806f000d02f606683d480ef00240448b8480c32c7c564888c802b012c00080d1172a2e0c5c48077115e20345938013170e00545c682bf00c22e3c0cc866f0ef62a143a0891f0672053c2e2826e80c3012c0048b85171201841d780a908fa171447782030b3a09ec391813f1345005603b80d1172a2e245c1801500961b2c5c44015971e00543aa4077817a012c0048b8501a22e5403b8b82817b176c0034077971218bc36588ef065a0f1c2ee8263171e04fc592891300ed012e0258009170a00040688b951706032c5c680bd057e058c079800700de2e3a05ecb8301a200040048b850096032c5c68b8702e615840228b8f00122e140378b86808b244c067804501e5012e0258b83171200245c285db000e02f433a404b97060d645c4847d00122e1400080d1172a157c081855f06b2012a081cb8f164a244c4d988ef0212136c259870a81e72e5400e810a81e323bc03086e281972e541ac855f01121c2c5c784b30195033e5ca80cb964a05da022c4b3050a1b1a004cb8301e22e340d98b8f075e11f40008acd0c32002406787ad07de032a004cb8301e22e340d98b8f075e11f400080091166051c5668045019903c65c180f1171e295456686191226254c0688b95000222cc1ac8009028e03cc067885912f207a2079cb8301e22e3c52a8acd0c32244c4a98001001222cc0a3813103d103c6000811281970ebc42d886d03960582062c2df06aa00141f140b98cc602ac19c8332811312041ac855f0095011630c845b01ba0112037c3af08fa15840258161096205b2025c3d50e1603140658934805f2e1c2b082e10152018412184d3029a1714458893504ee09f40174009970e00242b0800100962e345c181b3171e0ebc066847d01ba0c040f0846903020b5c4b6818b01be072c0ce814910da09142b281548097021435f4001972601bc0d18b85031a2e445c180b900022e3400381a103160472000cb8300de2e440d18b8500d203445ca80b900962e241848ae500020d6408183af0dce0ed406684870abe0cb40448b8300de03445ca81a3170a2e4405c804b17120c2408183b5159a15640d084c1023a06bc42e40898a6a14541c4893501120474372885d01d2236c1ec895081132e0c52686210351012e066808900020b4c15e804a8113063404481ef000d0226243806f03462e1405c86bd17061aa45c88069149a03445ca80cd06b203c403781a300022e440688b950d960222078cb89061223640df855f065a0da4341851301e22e0c3548a6f0a060682078c53502a203c43728095035102e60f78b8681132e0c5c28120800300045c9407f85aa0a9c3d2840680d32b34483854e800306b45c6855f01a22e5403789c5031a2e440d18b85159a2e0c1ac847904c2017c4248059170e06ec1da8069126a2e245a282d50c4209fc03f8705000228fc0db407f81a22e540c68b9103462e145c18acd00d22e241848b8d090203341ac806f149a186434e874b0df21f2426081af01e60b0c08e86e5032a05fc092885d05ba0b2418e83a5073602e40448917038611a403f85a1073d)))) (q (q (ReplayFast.packedGroup 6 0x2e4c7f689b7004a1f940288f4502d23ef40048b8d0b463bf47298ee91a62167c17785a90016127435a84dd0d820a4c55e81e50f1a0bec0028b891f9e38945c18017027207b46a1801910ee007c57087e500a23d147ab81b10d16065c2c487d11ba100966988b83003e1c4c3c085770b5616946a18066803700545c287d1170d005e49d85a5086a3f3c00b4015800207fc00a801b170600140af8b90803f0bbc54a813b05f1006e5c381ef1725005e41e81ec802b2e445ca801517262e245c78201000a2e0c45e861900122e345268129006100565c98b87171200145c18b8f172a00245c6800117222c9c1008acd0e9205bc45e8b8f075e083c526893b0ab2151c260882b046a08cc03e8209041603041f986e3084e108c224812d011d00260048001041900265c18005002a00041078009170a1d0c5ca8b2b17260d642288017170e057c5c8401797260d6400b818b148212aa00ac01500020a8c00d80050012005400082a1041e2e4459c820d17262e545b48106803700145c18b91030a2e4a00ac001002a088410f8b9302fa0b1200acb95001200140008b83172600541ac8b9110b2061400f875480132e4c004820d000100265c88b8f001200cc00d8005002600945c340338012007c5c7402580022e540028b830542057c1078b69058222bc3598b2706b213844e9872715ce014c5c4401f972a001459383590002083c5c1855f0036005400f815f0e1612cc1be85c702fa157c3ca84d90325007e1d78359002a22ac234855f05aa0cb423c8b95164e083c5c380f50f1612cc257837d0b8e252c20a826b008e079c49a804f00b60e040a181d48037157c5c18b95000a2c9c1ac8001041e006c0af870b09660df45a281ff1711006e5ca820f170e1e2c25984af06fa23a45f681890f2d00265c78009170e2e0c002808902bd00260618b8306b200041058008800b2e4c3fc8b930036001c0f780011722006c0038005003e26ec5928b83171a06cc5c2817316d2083c106820904161b8c255400597262e3c00f801b171a24ec019800517061acc5268001172200dc23e83af136e06d45c2800703160a8c14d820b04121584371809f027a1c5c3c981f5004a015c0d2825701ae139c21240378066006c0038001006e0824105829b0ac21b8c09e861b05b500de5c1801b000e007c0c58b9100c21acc5c6893b149a10d45c286191166102c566806900920b5c45b80db0a02100c38f81570e8a046410b81750fea077c39b84df0ca900ce5c9801b03de001a018c06903f9006e00f8b910002083c5c9801b006200cc1ac897d17260d640b384b30abe1c2a018cb9100362c94489801f13762e4c5c18a4d0002083c106820904160d7c0258045000a2e4401b801b0002083c0ff820904162fa45c18b930abe0d7c1d780cd0dce00c403983df07d206cc4a581af170a16fc2d8885d00e21e542654045938e25e4022404b9722007c01b8b93003600040ff8b890abe0cb4104820b06be244c5c18a4d170a18645668069036609344a9815104fe0bb425084af0c42258a022c17d0f9a027c27084b3147e204a00dc0370002082410581ff17d200145c7820f003600c65c9835f075e1b9c243832d0abe09fc4db8031095e236c18f809107ca0f641f381c30b8e107404080ab0e7a0a2c128807507d5006e00f893b17222e4c06680010412082c1af8487171e2e0c526832d0abe006c42e879300b2135c0bd838b132616d201bcb93006e00045c3820b04120d7c022829b00ba0a8425385670c46069409e81f4808b2e1c2b3803700020a84105820906be277c5c1801f00962e1201bcb9303de2e1a013c2a30412037a00fcb930002082c10486e3004e2e0c000801f0546082410586e308fe29741508b91013e1f3c23e80bd11062e3c3c989130366127c5c2861d00de26740034027971a009c29a401f803e2e34000820904161e645c98535004f033402c819e803f007c00381ef1725007e5c180010412082c3cc867717222e4c00a80ad171e244c0d9806f170900565c9829f112100265c9855f0cee1e2c0c58925126a277c05689950986127a002c001001200145c88015171215541064015800207fa004c00103fe2e240028b83172200240038209172608341508b8d0546158402280df171d00260ff8b8904160a8410482a3041a25ac5c780cf09661f32002cb93000a07bc003400580022e440048b83000a083c1068be9041607fc5c48b95168a27145c9820906be07bc00a8a4d0abe007c1068b950412082c1078b9306be29345928c6b171e17d451f801b04fd007e2ec837d147e12cc3e6870b10ba06ec00dcb930abe12bc0d7870b09821d2c5c24015972a2d144e28b930452157c00f8a4d127610d40668b93172a2c7c58c8c6b0bea2d8c00a801b02fa05fc5c288110f82186417684f0803f0df4259801b0e16015442e8b850ab213040d781ba80372e4c49d8481019a29343e6893500b2135c0bd85b5132600a200ac93b1192048c221817d00922e12004c009000a00041068b9503fe2e245a2820b04122e441078b830f322e4c06684810116021421c8b8f01ee04d459289130cca17e436f855f0966071c306870b0c4201543c98963093e254c20983290a520542004c00703de2e4a002cb8703de2e4a000cb931722001400f8b830002002435980d1172a2da401388af101a) (q (ReplayFast.packedGroup 6 0xd3c0188b87006600d45c98001019a0d3c1c9403588ae0122019c393171d00c60f78b92805b0b2c000400980122e42006cb8f0cde0924534833e801300240008b9517260d1c3948b851712011c169855f03fe01fc0ca817f000a022c16a8b83019a120437280e7109e2e3c5928a61149e2b3430040099722000400480451725002e184894f039900260008b95004a2e4c1a38729170a002418480051706002c4a78a49164a26cc51f8a41005a12040668a3f17260d1c2af82d50062039c00681c7032a016401d8071037e0dbc51d83e0805b00b44a78a3b03f900b65c9855f00020d1c5c1832d0a6a054402f803311aa12cc0df889f121627ec326400980022e1c5c983470e6a12bc004400b971e00040054025800a2e5401a89b3000200b45c88b250096001c5c9834f06a21ce436880ef0049012e01a8b95005a2e445928005136600045c18345172621842af8b8505aa012c5c380cd0902298402680cd00020d145c18b93090229845c3855f05aa21845c28b9517222c9400289b3052a1b44107881d0966024c21f8287159a071c30585330a7e039c4b189110e9e226c3dd861f109e08b416186e501fe2a3c16f82c905ba1b242168661142a0234366825b04a6235405180bb12ee0f845cf893101b207ea026cb8903fe0b4c05380950dca039c42789110e9e071430089a7095e020a025cb93068a2e544d9878b03160d4449286d101de21fa016cb911706012c0008005005a057c5c3404b90c20002023cb87029a142201ecb95138a00f459388bd0e92203c12c81ff017203f201ec1b9172900d60008b8f016e2e4a018c305035d006e1e3801a805b2e4c1a78b950e720d445c88b270e9a083c403802583222e2200dc9c504cd00160028b9280330d3c2a1870b013e12c425785dd154100160168025000a2e540008b8308fa03344308b85003600041a78b83019a115c5ca826910c211f400c800110c22e141a78b83019a115c5ca8269065a157c16a8b91164a011401b82e702a2145402f803304c612cc25789350da21e4c0528915154a28fc520808d11ce2354023842c8033012c26386f70032001c01a8b9080372e24054803d171a006c3378b2b117a2e443a481ff006215bc26383390dee2522018c8bd165619bc5c48749006207fc19c856e807b02a42e2862f0e0600f2025c00110c22e141a78b83019a115c2d68b9100930004430834f019a09a401a81ef000d011e4858490808b033430a825d007b0f140144037800221845c28b9106122e0c592834f019a115c13488d70b5a227c01e81950dee0114257803712690116000834f0dce2e0c4308b8517222c942af82d5065a033422b8269050e0dc40eb8037069500f62af834f019a11f404f8407098a14cc29f84af05920b740148433078a1a6201bc7930392029448a8a4503f900d65928b8500022e0c3378807117a1d2419087a70f621eec42889e10c2214f43bc818280670d3c2af82d508f21f3414386f706da0dac4c2846080630c9446b890b101d00b605b800080530d1c2af848710ba0b543118909037a016401d836f005100960128b92804f00040048006804b2e3c00080b6803f2e240ff827104760ab200dcb89000e07fc146400b9726157c00540178a1e0cb42af86931379002e5c983470a1e0b544de4005972a00045c3800500162da45c98561069e00640c781870f46098c19584af03ae286c1b88608801700045c3800503be002c5c88b95102e2e4c1a7801680332e4c1a78561013e16541ed84af0f4617c414e837708fd005e5ca8b2503161144255401396d202d45c9400b971e000405b8b9280132e4c0c5859501f100165c381ef172500060028001041900160098b83000a002c5c98008801719d45c8400997062e540048b8d0026002c01e8001004d004e002800b00262e1c00b8b8302be2e4200bc017041a000200bc017172a002c0048b8d170600140098b87057e00645c880e1033100665c18001041e002c00288af00122e340098b87057e2e5400b8b91164e1d1c5c980e101da03940ff8b89061e198c0138015037d005e0008019001600041518009171a00145c1801700020824005800500262e1c5c9800105360a841518b9500122e345c182bf115e082c371809f0f9e2e4402683c1006a0ebc24787bf013219a40cd847d01f6009c2f683ed024d00660ff8b88802f0d7449d8b9108fa05c200acb9516d20b02005c001041a00040ff8005002a2e0c00d8009171a0014000801700162e0c00a8b9513662e240668b9302fa083c1158123091600645c8401b82be2e4200cc72f01660cf200bc015002e00145c1815f1721005e5c1800b172a00245c680050002082c1048b9302fa2cac3378a550dc6033423e8269013e131400b87cf12762e44489875506320ebc07486e70a2e0fa446d8792802f05c45c84015972607bc5c3400b801600145c1801502be2e4200acb9303de2e1a005c00b03fe0002005cb91001200145c48b9500162d140668b8f0002083c5c18b27172605f400b8179002a006410040159712083c00a4019971a0df419880190966047a00cc93b0059005e3e88b86802b122c1158122801700040ff8b91171e00545c98b8504022e0c5c7818100122e3406683af08fa037421a83f11ea23cf47298d31002a36f4177859f0b520a4c55e81e50f1a00145c4801b170a) (ReplayFast.packedGroup 5 0xcdc1b08001069e004c5c2866f115e1d2400b8b8f06c224445c28749170e15fc3b7866f115e292446b88eb135e1d3c006801512161eec5628acb08961c04218882b02b6194200bc01b17122e3c1b08b8312222e145c3857f0cde22bc406801714b20e3c4068b8f06c22e1c5c2876f029e052c17581c70e02242c2e08a13067a1eec124801904c9006e19c882b04de053c00d8a5d0786286a00dcb87170a1dbc5c7866f115e18fc0068133158a2b2c218826480332b14218401797062e3c337842d017e237a009c005172612b40008310801300245c28b8f002600e45c9401380262e4200acb8f0e360d845274013800a2e241028009170e2e0c2bf848100020d145c78b930c9612b43e7871b06c215e45278a5d14920f0c22f4009800a154c00040058012005c0008b9500262e0c0048001172a2e4c1a78015170e0e8c5c288b30ac22e440028b8f164a26cc4888019168a03cc067801d004a1abc3058777096617f402a84bf102a226c0e28a8f0235006600a81df170d00560048b95002e00040098b83000a00245c88b95171e2c944d9801b002a2e54004801716d200045c9834f0746001c2af801880372e3c5c2857f11661dbc0a9815c802f2e545c88017171e2c940028009136624dc00d81df170d006e00b8b9517222e3c5928005001226cc00d8b83170a1dbc48888b30221006e5ca8b91002e2e3c59280051366006c5c98001005a2e342a184b3050d006e2c185df041e006c00b8b9517222e3c0028009104620845c18a490d662e3c4d98135005600ba016c01500022e4c1a7802d096610842a18287000d00b65ca8b91002e2e3c5928005001226cc5c185830bbe083c4108823021e006e0028017171e00545ca8b91164a00244d9893700022e4c5c4801b000e157c00c401b97260d3c0a682e10086069c08640179726005c00a80070036077a00bc01b1712005c000401b972200240028b95000214ec066801a802b2e4400a80050cea2e0a00ac001172600541a78100802b2e540048005172600045c1834f101a1dfc39c87a1170e1b3c5c886b3172a20345b48b850e5a0b7c2d68b89002a1d2401e8acd108500965ca89cb1506136a004c009004a2e4c013c0070002062c2b083db095e009a012c0cd005a2e140048b8d172a0094002800117062e440188033172613ac01a8949032a011401d8aae808b2e4c00080b7171d00ee51f88d71476203a01ac02d172200cc0048b85172a00c45c980cd09d600041698b8d000a00ec0ff80a7006a2aba01dcb93000202dc5c740358e922e0c45e8b270cde0ce4005856e80672e1c0f78b9280632e445ca80cd170600240008b891726))) (q (ReplayFast.packedGroup 3 0x2e242dc800905a6086400180a90ade176c10a8b93095a00340038b8901520864169801f0482032436e400d97260f2c008802880072e24002800904322e4c007800917260014256808717122e3c10c8361000200341658b850b72027413d8b9117062c940138911068e157c56684e3007e0b543108a490e9e1eec1168745149e000c42781c305860c8c4f383c905fe0bf2006cb89000a00245c9821905a616e4066806b055a092c3024009800a2e24004800d000a2e4c5c48205095a02a41e1804104822462006c1df000e0f0c317400983be2e240048205000900265c88005172612b45c485b9170600245c68b8f000e) (q (ReplayFast.packedGroup 2 0x842af8347100601ec14380590a3a0f6c0a8836b00da0d0c19a809680072e445c98001069e00240668005055e2e141068007170e12b40018b8f17062b8c2c08457001600dc0244009800a08340038b87172612b4001800110c22e14002800117062b8c2d68580800f2e4c0008005015e062a001c0050002) (ReplayFast.packedGroup 0 0x17260014011800300022e341968487000a16dc5c984ad11ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000000000000000000004000090088000000820000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000000000000000000004000090088000000820000090000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000000000000000000004000090088000000820000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 59, 87, 91, 100, 103, 122, 205, 230, 234] 0x44000002000000000000000000004000090088000000820000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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

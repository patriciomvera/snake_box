import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc658523e)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xce19431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xc21742d81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1422644b889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c428831) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb5d64234)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d5254)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0xf21642a849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc35867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcdd94242)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1a432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c678c7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2022043e879) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c234467851)) (.fork (leaf 0xc217c2b84f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b124a)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11d88a)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e460881)) (.fork (leaf 0x15e2444788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10d1cb)) (.fork (leaf 0x1b21842c857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12620c09803)) (.fork (leaf 0x16626c49883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c69893)) (.fork (leaf 0xea1a432863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021f43d875) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742681d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17627c4d893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd8daa248)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1962ac45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf1ddc256)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be344678cb)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd1d9c244)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ca1d436865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b724c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21a432829) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4f01e)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12e82c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b63346588b)) (.fork (leaf 0xb215c2a819) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x12e25449883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0xd619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x17e2ec4f89b)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xba16c2681d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22644a889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61dc39863) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124818)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235464859)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb7d68236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13623445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b61742d853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2644b893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x122814)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d434865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c841) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x129822)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a433829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x85)) (.fork (leaf 0x15e27c4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf7de825a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1b21e42c857) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2644a893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1d432863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021fc3783f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1742681d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12589a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21a433865) (leaf 0x13b846))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ea1b)) (.fork (leaf 0x19a2344580d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf3de0258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437851) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x11a804)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18628c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021842c851) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e440879)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021e43b869) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61b43582b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e3346584b)) (.fork (leaf 0xb215c2a849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de33c5788f)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c4784f)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141852))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb6d66234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117195) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xced96242)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043c871) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c48851)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4d88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c72869)) (.fork (leaf 0xea1942a835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbfd782ee)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238460881)) (.fork (leaf 0x19e27c4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12d8aa)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1b21642b849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd219431825) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1458da))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd9dac248)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ce19c23827) (leaf 0x126645274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbbd702de)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c828)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446784f)) (.fork (leaf 0xf616c2981b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10a16f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd259d338)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca1b432845) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb2d5e2ba)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeb5cf252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac32863)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c54869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb824c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x5702e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfadee25c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21642b849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16625c49883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69893)) (.fork (leaf 0xd619c31843) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c578a7)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22844c889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd7da8248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646a859)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1b617c2d853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x16e27c4c897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd0d9a244)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ca1a432845) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x20220438841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0xfe17c2d81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12689c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x12c651278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x87)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xf8dea25a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346288d)) (.fork (leaf 0xc21642a849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x19222424809)) (.fork (leaf 0x1aa25449815) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21bc3584f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121892)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca19431845) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba354668c5)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043f871) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c66851)) (.fork (leaf 0xc217c2d84f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xd219c32849) (leaf 0x128649276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbdd742e6)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44680d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf4de2258)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x107607262))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf616c1d81b)) (.fork (leaf 0x10d197) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c434851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ca19422825) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xb4d62234)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xed5d3254)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc4087f)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12781e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x10e1dd)) (.fork (leaf 0xf61bc3582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11f80e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xc21642b855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0xce19431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1be33c4f88f)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xba16c2a84d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda19416825)) (.fork (leaf 0x1722644b889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6565234)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee5d53a8)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23344684d)) (.fork (leaf 0xf21642a819) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10e195) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xce595242)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1a432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1a233c668cb)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043e841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e234467851)) (.fork (leaf 0xc217c2b81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde19c27847)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbf57723a)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c460881)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d82a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14620c11803)) (.fork (leaf 0x1a626c49883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b2354698c5)) (.fork (leaf 0xd219431845) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec578ab)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3d877) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xba1542681d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c53867)) (.fork (leaf 0xea1cc32835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd95ab248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1181d9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba56d236)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf25dd256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x108a0f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c336)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee35c63857)) (.fork (leaf 0xda19422825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeadce252)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c64869)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b736c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d21e434865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5602c)) (.fork (leaf 0x19e27c4780f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12e8ac)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642b855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13625c49883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1c61ac32863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da394568a5)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c678af)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x620bc1682b)) (.fork (leaf 0x1722844c889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39853) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x124898)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb8569236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf05d9256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2644b893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122894)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219422825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1298a2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0xbe16c2781f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde1ac2784b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b3364)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf85e925a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1b21642b819) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xe21bc35867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd613425843) (leaf 0x121812)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xca18c22825) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e634c59873)) (.fork (leaf 0x2022043f879) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe65c5388)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdb5af24a)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21a433865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbd5732e4)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44888d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf45e1258)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3a473867)) (.fork (leaf 0x1021c437831) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x123896)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432825) (leaf 0x139842))) (.fork (.fork (leaf 0x10813f) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10218428821) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023f44087d)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0xf61bc35863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4d82302)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf025c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642b855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a895)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1742d84d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xea1941a825)) (.fork (leaf 0x1722644a889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd65a5348)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b826)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61742d853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2644b893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcf597242)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2d857) (leaf 0x134838))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda1ac2684b)) (.fork (leaf 0x13e26c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a433849) (leaf 0x13c848))) (.fork (.fork (leaf 0x103145) (leaf 0xc05792f0)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf75e725a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21642b819) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x12222408809)) (.fork (leaf 0x16a2644a893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea19431845) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021fc3785f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x104151) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1b627c4d88b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12581a)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xbc5712e0)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12c8a8)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c437869) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd2d9e33a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb355f2bc)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12a824)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x10aa13) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e43b875) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0xc21642b819) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1a625c49883) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1da1b435865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120890)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622bc568ab)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x104a07) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ba1742d81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b22e44c889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd85a9248)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce1a433847) (leaf 0x125643274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb956b236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf15db256)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf617c2d81b) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239452865)) (.fork (leaf 0xde19c2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd159b244)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1b432845) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb155b2b4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe9dcc252)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0xbe15c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1be27c4781f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdedb624c)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21a432849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf95eb25a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0xc21642a819) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3582f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcd593242)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1b434865) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c678c7)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2022043f841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c64851)) (.fork (leaf 0xc217c2d81f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb035e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11d80a)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xc21742d84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x13225c4a889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c434831) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5563234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xeddd4254)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0xd619c32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3345688d)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12789e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61ac3182b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f88e)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7506a)) (.fork (leaf 0x1a224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec44ee43e38e721a3a1efc3c714be0f221edc7110e2a28321ebcdf109c237ca1e9ce310ace38ca1dec851150a213a1ddce4103a2390a1dbc6ad12a90ebe3a6874b03690eae185899c874f22341d343a98e921d1c0da43a7911606d21cfc701151e1c0a1c6c85710b228321bec4c514be131a1b2c9fb10922a8c423435b873210f2125c30b04950d663d5878486ab223c0da435386ca27ea1a8c74514010d2e0e88582851b0a344fb433b8a9e2802191c47f0a010c0619183008673071c39f86930d1d0c5e4db899e8623055c12b430f8d521c020fec409080a06fa0fbc1fd141607dc0eb870283fb076c0fe8702861b1af417f430b925624b40da430990b621540e04307938e2802181c8b906050c1647688e714190c0e45e81c086030c6c0d742ff8d5224b434742fd8e162a3438242fb909a27ea0cdc9fd1146066c45342f9874e0e8c0d742f1810603aa16cc36b06e206fa16bce611ce1086610c8cc68597086466242c78432330a162c21919810b0e10c8cbe823304645f042c182322f7a15ec11917b90ade08c8bda856b04645ec41ed83da2f4a158c1ed17a10ab60f68bce855307b45e642a783da2f2a106c20d17690a7e1068bb2853b08345d84285841a2eba141c20d175909fe1188b5284fb08c45a8427984622d3a13ac231169909ce08b8b30843b0874590426f843a2c7a116c22d162508e61168b10841f2c0c11c820f15e909ae11c8af084cf27b431d425993d21882030c9eb00c1092e4e387e912a909263858a850e11091e1d881ae848b14b411fc6a30e1108f64fd852305ee0d72119c6830d0a2832117ccd919b6086e3f582f913f5086665d8001197908464fc833f00a60d1a106cba9038e2eaa0f6cbc717921aba0f5cbb7148a2ee20f3cbe317ca06160c289f30d8504665ea81cb17ad002e0058b8f16f9002e11e811904622d5410a8b47045e2cdc10e8b2703da07ac10682110432079c0058e6f1cda2ada005c00b1589079e0f38ad28433086456e421184222baa106c20d15f507ae0f58b0a83db086c58c41198462085408b821d045a2da45b58b5916a62d0c5a28b3b16662c845898233041e07b45798af515de2b8c08c8ae084672c0c57f8232847b2db45bd423984722b7c0e18ae0847307b457142338cc627c2118cb4903922d2a10ac117045e2cd208bc2310466085410781ed160a2c1c57f8af315ea2bbc571811715c108ce1168b1484630874591422f845e08b410d8b16845f0874592422d961a000c587421d9636071458e421b83d6085458441eb841a07ac57c420d8422083457442118432084456d42198432086c7368e6b1569086e0058ac28433079c568421583d6083c57b41eb841a07ac573420d8422083456c4211842208547358e69156508560058ac08423079c567420f83d607b457241eb841a07ac56b420d841a083c7348e671561083e0058abe841b079c56641ed83d62b540f6820d1cca398c556420d80162aea0f6c1e7159107ae0f581ed1cce399455741ed80162af20f5cacb03cf27ac563400b93ce2ae2004c00914fa002a0f1c00914f6002a0e8c00914f2002a0e7c00914ee002a0e6c00914e6002a003c00914b6002a002c005143a001a0e5c0051436001a0e4c0051432001a001c005142e001a000c001142a000a0e3c0011426000a0e2c0011422000a0e1c001141e000a0e0c9ed13d228220dfc9eb13ce281a0dac9e913da28120d7c9e713d6280a0cfc9d5001506763fc800683371fd400341998fe2001a0cbc7ef000d064e3f68006831f1ef4005418d8d72001a0bcc6b1000d05d6327800682e7193400341718c96001a0b7c649000d05b6323800682d7191400341698c86001a0b3c641000d059631f800682c7184c00141618c1e000a09dc60d000504e63048002824f181400341258c06001a091c601000d04862fd8006823f17e4003411d8bee001a08dc5cb000504662e48002822f171c0014115800e17140024113800e170c0024111800e1704002410f800e16fc002410d800e16f4002410b800e16ec0024109800616e40004107800616dc0004105800616d40004103800616cc0004101800616c400040ff800616bc00040fd8012169c00540fb8012169400540f98012168400540f78012166c00540e38b22002206dc57f0011035e2be8008819715e400440c98aee0022063c53d001102f629c8008817711e400440b9861a001205bc30b000902d6184800481630c1c00240af860a0012056c303000902ae180800481530bf400240a785f60012052c2c70001028e160800081430af4004409d82ea001204cc1730009025e0b88004812705bc002409182da0012042c16b000901f60b4800480f3059c002407782ca001203ac163000901ce09d800080e302c4002406f815e0012036c0ad000901ae055800480d302a40024067814e0012032c0a50009017e051800480bb0284002405b80f2001202cc0770009015e03a800480a701cc002405180e20012026c06f0009012e0368004808b01ac002402d80d20012015c067000900a60168000804f00ac000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x69e0e3830c816f02b405b84c4834b27cc0d28a41034d0ce64968338877b0ef44fd466f8f0a27da059c1c9016519b637a89f287870f0c4fe466980021f12333c1cf132507460e889d68cc700143fe4661908e27ea32fc0ef13dd193e3c389f68c9b1e0c4fb464b915227f2324c8a513f9191e00082c884cf027c1334645914e27f2303c0030c0d07360e6891e8c8720bc4fc4641905a27e231fc85113f518ee42489fa8c6f212c4fd4631838e04f21e0c3c113f90f161e289fc878f0f1c4fe43cb879627f223ec1cd08f90f261e489fc8c57072c35d40e981d227ba075c0eb13dd03b607689ee81e303c44f7433f867e27e2017c1c3005d0cf619e89f882ef072c0bb4543839e150a0d5c1ab13e518a60d289f2834306844f94621834e27ca0d4c1a913e5140628089fe8c3f071c34742bf800e0afa1afc35f13f518761a389f8868b0d144fc4341868227e230bc82513f1184e37689f283c7078c4ed436786ce27ea1aec35d13f518464d08a008c1f2694500460d80122772305c99d140118263c489f68c0b269c500460393462802300c99f140117fe33b89f08bfb071430a45fb8cf627c22fcc67113e117de33c89f08bbb19cc4f8429d8cea27c213cc78513ed010e3c089f68083010c02089f90bba27ca116c29d04f22e7c5b689ef16fa2e0c5b8822d16ae03145ac427984f22df2197c9f70f062a4c3c341a3834627ca193c327065e06ba2faca0113921d142a745f398321c5c60d45e1873207f41e645d3891206ba11fc70f047d174617e81790e2607022e7c059037d17364ff8a6d0a01169e2d38b0084f309e45c343d387a638da2e5c3d31c69079e0f38b2c8b37166c59e45c98302061c12345c793f200f402d83408a73097c12e89f9037e0b6c29c83468b8b089452382288b871f5c45545c19a5e0dcc69845bf98ce1da463445bd9afe22fc6c045bb93f20cfc05683408b731c8c0fd81c1000a06fa2dbcca104e6327a2dacc7318ea319c6348c5b14b2314a2d9cd2f10ba34c22d8c8c514190d0e1a189f88b5f1eac3c045ad8cb21e02296c52d131a27ea2d5c9f9068e28841a145a9936226b4506436385be159426042af917622dc50640f393de03cc51080ee84fb268c43a89fc84e709cc3d989f084e70abc4fb42318d5a1c0210ac153044508361b189fa83db070c2e941eb90fa21e40da4119880e100c50541179a5e0e0c698400b83d616a408c81ed043a2f14106827d04e6002c08b821504622e945d38b6d0b562d5c5c98b29019a27ba2d5cb31168a16ac5ac8b95167619844f845ab96a62d045a88b6716ee2df45c5427384e62d845b68b7484fb2db413e8b77171a002c5d345a983122fba0f5cc03180216a45f881eb17e516a610e8bc105620b0414fc18917d9087614f85a904f22e3410e827d16f116a65d18279170e2df213cc21d16da2dd2116c20f16b90876107827316c5083e13c85a90b56087411685a7041d16ae0f38b2e8b53166c59f45a793e22bfc2f88afc8b4b32b40038cae8b47339c0028ce88b4333d42d08cf5064233da2d0c9f90b4233d41968cf68b4327ec4028cf68b3f27c46d984011b69155670484e31c150f4e1e98e330aaa38c21e9c3d31401167672881e31ca509fe72c80091cb509f61398b6704fe166c10a8b4284e709f42ce81e704e516762cd8b4083cf2ca44f7808f165506265f1818917c6079c4fb86c917c906264f98be5031227fa2cdcb39013e2cea2cccd291a7a34fc6978d311a4629bc68c4597838216560e481be8b2728044da87371349164617983270591162e500887b0a7d160e3ea88aa8b031a8c383457f91ee23d4506457d80020c6416982c889db37c42768df287230e4442e89f88af71c140bc8127038115e64fe8579154a22a22bcc8a113f905e638081790e0915de1c98389037d13be2b984ef00f301e42b8c095037d13be0ac84ee8ac735fc6c0842d119a27f22aec1fb0341153e500899d154a2692123c3ad048d152e3d58670830b061436489f68a7327e412d825d04c206fc1c28539141515061008203035d14fe4d98921134d144605481be8a0b14142888a0a8a7b27cc0bf89f3029607540d4453b84ba052c114453993f214141c383468a6f080c03f453584ba08040a082288a27143424384c089bb137426f81be8a0f141c2898a0a8a63219c43781c08a5f27f43eb88eb10f626cc287416793e219d40b386708a2f0b641a0450f914627f2277c25d04a901e6126825300f213a612f81be89cf023407544e59be225946f940bd9192233c0e0407b800607e405e807a8447088c514822689c7143c4ff44e18e5a1ca4506407780ee06fa1aac89106a9135640381b4806300c44f744d39c7215d471d43d39c6238cc1e989b913f913463848a810e0d133e4fb87a70e8a1e1a266c565078512464b3896d141911ee1d3899c86c30d844fd44599226116223ccc1f186911de633826318d111d648888e488e71f2c454447193ee1afc3c5446f915627f2236c7e913160d92235c55b044d11a62798a0a88c71b1422fc6950d1d11663db89dc848b14ac12244519c3a073c70f444d8d2a06d2216cd7f08163602214cdf11be625cc4ba81c0884b354c6b3441f9b7e07346e044139c7a104a1ddc3bb1c8d104e1dd8e4487bf0f7c4fe4401923a11c44fd43398d7a1aa419c43f1938a270450643e7938a) (ReplayFast.packedGroup 6 0x1c22320ca7f0c811f162f789f08f872e545c9812d026606fa3e0c61f03691efe0e083030fba22d23decd771b190486087810b024215ea3ddc05502f91ee60bb81be8f67136450547af988e316a3d6c5ef07cd1e7e2eb81b48f3b27c448b89f10c7217bc2fc45d58baa07b23cdc30303821f4c32547998c6a17f23cac86310c228323c7c79308e11e3605f80c1035d1e2e3e886148f1327e428a803f067d1e1e1288a4904a51e160da876103d91e0e3c986bf0f191dee4f78039026603b23b9c9f30c52290c0d5476f93fa0b7420283ca8edb04dc09a8a0a8ed71b3c0c180428ed3010c548864e8ecf27cc28a81510ece061c0d1476793e614540a882d30ebe068a3b2c25d02ae09523b0c6cd0d9606d23afc181035d1d6e04f85f88eaf261438a87048ea3198431b81930af51cfe36386c503691cde2eb81ec876300cc273409b876202fc04d4731868229741a2472b84be025412847258d8a117a390c923124a06d238fc7cd0cd11c6e2b785750c151c660ef81e503f91c1e0d785410279189e4b08963038116b631385ac84ab095451a82568acf155c2b386008de30c7406086f08ba7121c2e944e793de0a6c27342b3854a0acc50542a393fa0a8c37c808907bd1bfe3d087910cdd05f601980c102fa00ba37ec2d50c8d0a8e0ea81d903f90a4e14982a30c9d1bee4f9851902a2068452581a28df307540ec81be8def02341e146f593f20b7c28c833e8137026c236c08108d91bce4f9829b028a068a378c035032200ba377c6510bf9115e22b88f913f91bb61988333035d1bae49389290369115637588ef08aa27f2375c8f313f10b8617087d913f11ba66c68d8f085a35cc6aa8d5e8dcf27f4475850e8daf27dc35f87930c111a5e4fb86cd0cba010a341c50b062a1402162cdcf1b560b1233dcd851b2d19e66ad8d748cef356c6b746759a6a352a339c22f1a3d19c66848d1e8b4b342469245a18b4a1682312cc6d18fd188e6368c848c33310c62b45b998863172153c2a7186906260c48c108b6f2fdc60845b18312302a2d3cbf71815168e2d186831b0d168e161867b1ae10b0e16186791ab90b0e15486771a990aa613785b71a6d09be11785a31a4108be117826f05520b0c668422f845e342a137c59d04de19d464b459d8b2e19cc6404597872619c46374393856a186462c42b5856a16c462242b5854e169c61b42a785060ad4610428383120a9c6064189850606245fc43898726217c43283890b2d163e38e81f30b7115564fb86cd0f5619543c043e38d9624940e386a90d2e0f8a231c1c712521d2c23145338f721892228c9d90c450e5e4ec88fc80c714cc03142398b1e0e5a107c20f170608e42ce8b9a8507083c141855517090f4e22883d28b3f167c1e946d59bde37f2369cded1bf91b466f78dfa8d9337b46fd46c39baa378a35ecdd51bc11aee6d182ca8d7335f46c946b79af6364a35acd7d1b211ace6bd8d908d63354c6b446ab9a563502352cd2d1a811a866968d428d3b0af468a42199916086234ccc8d04311a4e6328c768d1f318c63b468d98ca31e2160cc3d189d002e0058c2c8563002c615420f8562083c5af42b196b62dca13fce4904fd0a7e7248e4c843b087460a426b843a304a005c21d0016305a116c26b17f50876346829f05820ac4116821d17851a361358bfe8d0b09ac5fe427f9c9609fa1ddce3f07750f4e71683d28b9738a42e544519c0e11422cfce0508a1166e701859a859736c416542c79b5e0b1a20fcdad083e167c6dc441f883e3712341cd6d0cf7356433ccd490cef34cc2dbcd1d0b4708bc68342bd99ae0af215bccd5056d0ab666982ac8b43333c154422f858616842d18ccd045e33722d1c5a319d516862d08cf88433327410c428599360a1213acc9904e9169664a826e858719d416185a5192616dc65145a58b4a32c233acc7d0ce731ac338cc550c3331042d8cc330b4f307415acc09054f06245fa4283973208e20c4c59d03120ad41538bbb172e0a0a0c4c18917cd16765c0855596b62dba0f3caef03cd0b5e57681e684ff0b5c13f859d1cad09fe13f8e5e85af0b5c2aa859d1ca9155613f8e5c88a3114470d85551c2111462288e248b37166c70c85551c1d166e2288e2285970b2c2cf8dbc8597107c6e442c7858e167c6dd42c7883e371a162c2c50b3e36da162c41f1b850af615e82c5045e3392162c5a319e50af62d08d00856f0adc15e822f19c50af62d18cf0856f168467f42ad855a0adc1178ce0856f168c67742ad8b4233f2154c2a9055a08bc66f42ad8b4633b2154c5a119f5086610c82a90b6e32aa154c5a519710a1616582850b6e32a2142c5a5196d09d616382750b6e329a13ac5a5196909be162826f0b6e3292137c5a5196509ae13582bd045a2efc156426b83122faa11cc239056e0aa41428bbc847306245f441e784ea166c0f3826f047209ac2d34511808227ba200ce130a5a38521a3cda90896369a164c40113e109f600089f9068e084428882c882b7154c2b4856504f904f60e3818b02b604f22b1cd7f1b02158c2d846158002202c3f287c48b5b071430c86148b0727f446085828b031c3c2c0407f838a020403f459193ee1eac2d6453f8002164229bc5ad13ed117e0e3845e88db071429b44598a7e2802004c00908b10f9e23689fa861b00241f342b984e60ae217fc1c705fd))) (q (ReplayFast.packedGroup 6 0x27e21c8cd2f14de34c21c0c391070227ea33dc67b058926a64fb86bf0f4a1822402c9f704f219341398a9904a5135640484d48c6f27ec48885ef0c6d0cb64f889110bf10c86196832113f620144fc49a58f6604ac09884dc816b02d40df4069844201a411349a398b631c24d0c565011a08aa2ccc59910c1222601c81d9035913a612e84e8876327bc22289ef01820ec2442c885111206d24cec035067d266e4fb81b5075e196c02141718a1205c24c9c9fb041a29841b046fd85e60e6c37e4991828a06b24c6c2a105220d661ac89f688d337c46f984ed08d11dc6633877118d123f618588fc930b27e428585168a7314e428589f880a7014c02c80e892f707d40fc8a0a926713d40df8973126525e62dd85c7037d25be6cf8de9058e25b61718ddc92d327cc0c0893c92cf023429749638a561a0a4b0c65d0cb606d24afc9fd05ba0f124aec08d011e1b9a4adc71705f901de0d4805100ed0f164fe83cb14560f1229cc53913f1256610d82f712ab257c5468958928f1434260408f811e27ba49ec9f30a2a24f247fc8ff13ed14e6398803b0a7125060018415037d24f601f81a28a2f27e418a85168283050412e8222926b1afc4f9447393fa23ac239493380060702493c7e70cd1249614d82208e3f201c38f48dd93f200ec22988dc923f27dc39e8793065d24760fa81f90231244e1508220921f1afc1ac490b807606fa479c8f313ed23fe3d2869691fb271c4d448f38f4a1b5a478cd1913f634e469d85b31a0a19c2477c9c90c1520ae075806701d91e8e3d1882a91c7306460d81f303f606fa46ec9f905be142c19f48d98346021431440918442024411248cd8bde0a72465c0b9037d1e0e3d5878286c7142c1b143ab940227241d548c5841e2df2461c6550d8e19fe2f58736868b27ec4c5830f0cfe0d9219ec9f9067a299c1a243c193fa230c1e048a793fa02344538565118729c41e143598cb20d623ecc1cb03811aee536835a868f0d1c35d42c58fb20d1c162441f868e107a342c7d10d09168622b85a0845f1f4422b81e7045e3492156c4570559165e3e881e70b2e321215bc457056d1a7622b869c84d71f44135422d8fa208b20c4c1e70fa2062210ec7d104390b0e0f384570fa20b0c6b7426f8fa2115c0f3826e8ce7079c3e884570ce50e4e3e881e707250aa60f387d108ae0aa46a545b183ce1f442d8459d8fa2079c2ce459f83ce1f442cb8c7e854f1f440f382a685071f440f38282841f1f440f3820e856b1f440f382b518b90b0600582c0880310042cf43d388020f4a2cdc4010b351b0e3ec86c28d7b1f6435e42c7868e0b1a165c3471b4a0b2a460c7d91ba10b8e3ec8dd285c30b8417189fc82bb05743184051834601440d445af8b5e27da146c9f7147a0a3245fc9fd036a22e43e5850e8eeb11dc63947718eea1dc40e047e18fca1f8245dc649153a191245cc881110606d2308c9b30c2122de05781be8df727cc01f829b0df522ce4fe839903fa0f7a1c4cd2f071234c2458c9ef089200d407548af93f200d439848ad93f617bc4c586609157319c13d8c68881f103c20b8a0a91530c6418f81ae914f27f40468565078122964fe844507bd209e4fe8d57085a209a3c0c9f70e8a27dc26787a715221e02451c1e70fa20a0c23c85f2914322741a0489f853603aa44ec36d06de282a44dc80d10fb2424472487985b20bbc1b34873811a023c28740f193de03b451480f090df021c12f822890cf054443347f38aca1fca433c03f0a3206b2431c9f704f2182432a83ae90c3346c4fd8d3d1a7e215e2e08d231a0634321adc44506b521463ec83471bae346c4fd8d0f1a4634fc6a88d631aee36346cf82c71ba637744148dd91ba2107c6cd8d891ae6357c6a7884f9a7234ec2e08d030ce120a62008deb10521b541e9859b109b0eec2e584131091211e3ff880303690ac604689ee80171f44158884d180a212c423800a909b09ac005484b903a2fc23ecc9ff1b96122c6e647d1976e054c5dc4401880227fa0f3c1e713dd115e3e887d913f90d1e4f7834708ae27e2424ce4f04fd211e116821c8f371e6c4fe48458cae17a439b48438be62fca420c9f3006614340b1c151034501260b181610bf100c60248031005d20f6410876f037d20e632b85e903d91f1e3e387db0cd106660cc895c906b0bdc23283fe8ca7194c32b81b4906700cc017482f8bfe04742fc40478062011c017467f8fca06d20ccc19912a919f633f867d1419190e04c81be8c23248430846418c82190a1bcc379037d05c62818a0a82d305a40b885dc905b1c3c0e0482b8e221c12414cdf71bf20f5c6f28de68f931f2433447f3811a1fca413cd5f1ae63622107cb6d041d0b5e0f2812f057d079e16b804103cd20966868d228e4f30643938c1a8cbf197c02680ea904327f4044840907bd207660c81dd18351ff66bf841b1b011fee4f981bf0df200e43b9418d8d4625740c687088ff337646f342e593fa0b844f382e48fef03942e24271810e09c42e2411f84621ab408f47f5987e311a3f9c151044102f66bf80bd1b011fc60b581650c8905d60ba816d0c891fbe09781be8fdb054426347eb88de05bc28747e18f9619a2105c32b064a06ba104c209041606ba3ecccc905c6332a22bcda708ae36a23e8ccc905c2332a3d9c4db0f651f3e3eb89308d231a4430f411f823e) (q (ReplayFast.packedGroup 6 0x7022e5c85f0381168e20783fa83cf19ec0f3842d1aa9104e2e5841289a7149c44e44578ad226cc26042c589a6212202fc77514c2017a0f3ca0f14c21dd436182c508ae079c3e885a31b2d20a6269882890a3134c507885091471dd453088a28ceb283c33a422f8eea2984361822e8b2f29843ba85968d63283c3584425941e10920c4ca6103110b0e5078a610eea1b0c161467394c21dd4339439394c21dd41c945b194c216c22ceca610eea16722cfca610eea167a153ca610eea0a9a141ca610505083e530820e88f31dd423c42b58eea298415a42c18eea0b02005c775001630f462843bb89a60eea209c4d308252ae65078d4e956f1dd461d4ab58eea30e2559ca0f1aa12ac62b485530c0126f621f89bc955f051c318484d82a2154c260473982aa18c2154c9f908921e22137c775141e298413786750b6a0aa21e9c4d307a621322efc7390f1d17562ef85d48c47188c13a4aad8d5e1c024ecca01136a2762551c519034528f60a48a3c953f051c0d14a9d93e22444466406f80de016405a4a9b8fae11ba09fc13f0c612a66500887b13b51c660a88a3c8b6b34641c88d1a84f731842da41e98e3207a408c427784f609dc0df4775985e081c61844c998a6317c3ba44c58992291c2624a9389d21712548c057037d2a3e2c782fc95171eac431403d807a145a543c96d1bd12a16405880d03692676229899c94f3114c53c475f830e1d7a53fc6250b4129f64fc81bf0076261253dc2df0c3929e601d834894ef1f7c17d495587fa28d41ff419d832606744aa426998ce09a46344a75987e11dc62389a294e705445374a71890a154c3f64a6f853621ba533ca6d0879111e2298446827b052409e4a6593f614ac194835c94c713a412b48c5918a29865ab80c516b128de6248c5b146d297e2f7891710a5297644f8d268fdb14343f6473b82a2281a39cc7390e7606d2237c9fd11d611ba422c80910892326047808d0c91111e4fe82df114d10fe21f84468fb3105446487d894b727cc01c8045034115de69785771a61296613a8c711905295669789df1a612946528860a851b07fc14642758d8609d22d0c6c30b410a1636182848d331b0c34c42198d860862137c6c304dd19ce361867285531b0c1544a51952e181243fc5690c091f663ec81be87370e6c175c2eb0c8d0e861d0887f13f9293e4fb86cb0b21292e4ff847f148b1434280415f82be135a120c241046a1712521c3ff00ca0fda2cccd290b310c5e500887b062d290650088870c1528fe0a784df098d21266af8d790d720d1c36484010776212420985cb0b3637dc6f4896d13a6363437487f58b7a35aa065cc730b6a16fc3fa40c9819603242634a3d8aca0882245c48b13fd1d4640687508e5f30643978c1a947717bc3d5817890cb34bc4328d30946f11dc638479d8f3a1ed44f84a338e6623ca518c7b50d5a1d8a517cdf11be625d450441179a5e34c408b83788e171c2c38485f10a5a0d72516c2730bf128ae3c887971419092e354824a8bcf179c3898704944b115447587888f071cf43c14a238a46135a510c25d044d287604984c8925318d42fc445f9252117a50dc26104b6282a50cc52313fd14c669785311a61285e1d9860a942b15a42a8860e9427095412e80788d8732441508c8e843b1b0c10e8a11181d087610e8c269423306460d8a551809283e6a383b31a8928266f889331be51f0637587c08d031a0434381c0891f0804247815c940f023414d8a058442280e52b821e835727cc020829b03550bc64f781af0f1a0bc24fac9f90a160b4c19f49ed8ca219540da406d83b6075c505405d80da01ac02e80b2888727e422182df042127ae5f985b713e6308c612881d180a169a4f4c9531bc9112e22589f893cf1f2c0f58668879717bc1e549e59372278e6c48d8b0b7a35ac33b4097844e01a404b82d88be317c44f84447888e282a1e5c7b5046107a60f081e903f90f264fe83c9145a0f2a4b1c7a700851a4e2c689fe8d1b1a4c3468c6718d2317c52c8c52914323ac43d88e48d7b004400a824705e611941fb45059a5e34c42e0886d13f10b8e4fc850511410b2e16582e2855b0b2c35e427584ea0ab2135c26b184d1b0e10e8c2885c70b8c361441f85c6377a15ec41f1b0a367215bc2b708ae0af468b48c1856e344a44fc2b71a21107e20f88c0858f368416342a1854227ba37ec327035e174c37e486792c627fa37bc9fd0aca1bda422c6c11089176614d88668baf27bc2eb85d9113e27ca3f0c7ff0fc127862328313087918463088a008f17248c3c5478f8f1e27da30dc73b0c361bba37fc6ff13ed267e50089b31242267a341c68313fd277e42f857710ca1f62499c4f7126514fe243839b05aa14fa45dc8bb13f9120624083ad05ea15f23b4c76913ed1cc639889f884b3023c12c45b78d0a16da4eec9c70c09276e4db86029397272c301448d891a123c0d749d98e7a18024ebc9b3140127560a889f293a7367c16349d18bde1c023a8c5ed0ea126fe43a8a00833306640e049bd913a1872062c0c513dd0d1e1a386bc80bf0a0c1538479103a301202ec05d00be0892079c9ef010e03ca4ddcd89137323046cd841e87d71d0c021407187d635aa035c06b00e20892036c06700da0892416c71310591d0e3a18741036926c600f801d0f8627ba1c0cd2f070234c24d6c9fb0b66) (ReplayFast.packedGroup 6 0x280c48943b987720efc16a8a458f1a10f20f1c9af03c521ae43586168e4b05fc522418b8322062a271c4e30a01190632089f8866f187c3928153098d0cd619a833701e12d5e396884b160921b66ff859a8e8721b4506468b8e861a2a02ec08700b90cee102856f06750f3e1e783d106b92d5615080ea96a7311c4d1c9a315cd1cb62db8b050be51bc60a78223013a131a056c0a7015a0da234fc25d0de11a4634f86908317062c0d746f1829e088a0e6c0550de1049e274878682471cb42708123024e0abc0e64b518a12140c2598a1b04452d3e39e87930c991f8649587e0969b180c55586008c9b193454486089697280449085f4850b31c41424b27913e2c9a5a4c069037d2b764628adc968f00fc22480ec8883110422d8a668a5b14b44ff4b4580822b525a1c019002e006c3fd45bf9a7a1ac21c5cd550ced0b0e53f85bf0715079e16181e6968316cc6824add8b6e2c1249ec9f3053624f2192c32515b92cfe4fd8d190b66198a59ec10b01792cee22489e0967302f46c447c593f6346c2e08b0e82c70a6c0b1432d8f8a0cb2575cd0d15d50a7e4f98abd10a200e40d0427f853e09fa373c7cb0dcd2c5e2f8863a946f27c43d589fb100227c432c89110c6e17bc51b47ad93f6245c3d648ad93f61fa448b88ac81c7145407142758c462c5c13a4b378bde059a071c03f01c511d632c847485573624163428d93ee0aac1464b1b8f562c6a59ac8c11a4d2cce01c81a496332c642984b318f4a1b342f482308e430604318471f8e421c7c0da4197832e0702247c181091d2cbe3b081b50bda1e9411842a993f20c741544b2d8d46255a08ec11d03812cae5ca868117252ca610785a6964f349c592cd3d156d2c8e01f844901d52c862ab808d04492c7e5ca876d1725279633c89e4961b30fc62385b916192c4e6bc8d8c839b15fc0e64b03888211f2572c5a516022ae42d98d1b0ce12ace32d887c871730fc1c9847714fd0a3e50d838b051d279e5818c188d33201c08489e6856f1a6415b421984320ada34ec6990d390eee10c869c853f0eec14f46b195661ac2571cab31ac92ade5598d6284d709ac55b421d843a2ada142cc8905092ad66128ab495b3111457247518ea227ea385c2490e151a2e34589f6952b2a544fb40ef854203ba381c70313f909e613c89f6933b2b644fe480f933a27e23c1c6590f050e6e190880e859b0b341cd4a33946627da461c80311852b6e4dc86791b1128de0b3830890fb23ac43e4775972a2e4c58987c28b431dd46f942e985d2191a2cfc59f0b41165e56d8df0870b0d1c6c68ae286930d2451b428f870a13a213ac59704e90a364fb828f05191ede3db8918963b11e42dc4b1b8bd21c02310c1a9143e18824f5c9eb15692ae669d8ab886932c5c63840e388920d2206bc0e301ae282a05ac0b507fd167617b859c95ff0c2431b4963972a2e4c57f87c28d1727b44b14689972a2e4c344868b07e12c660e58116962f16fc62946258c4a168258acdf11be610a427b84f50b292c4e002868095c337a441486d51bb2375c2728ae09623107c6f4462595ea1892432cd0513f227ec68d85c10cc5172e6978d3110ca172a499c975126523c655c839111e12c3e6918b00826f2e5409b8b92818703140618042961b11dc6384b0b818a0a2c02144199afe3604208c4110832282a551c9f3007e2a8a584c12f13492c1e0f981be8fb3321c142441b88361f6205aca4300b602d2582cc2315692c0e2c78c1a960334e455c4aff83961a0257ec053037d0e161c28a1a95f7169c23c4ae5811a1782430c2a5057d21466bf8d81157a1064208897a909f375c4308ab31ac635ac6bb86b9068e37944278851157235fc6c087fd15ca233c517424f94ae093a56dcadb1be52be623c8c4895ef1eac4e84af588f21862579c39903fa0fea282cd2f1a6214144348a0c95e335fc6c087fd0fb119d63388a550ce92bbe6878d228fb3233c3ec4aad955a0942576c61914fd2bae6918ae99ae62a0e69c8ab91abd1c0e4d98a82831b178c381411f823e063238ecc191836238c0e4871c95cb35ac6b28ae48ae335cc4dd43fb87fe0fec176857095cf320c13a48cb87fe290c4654ae59aee1ae4374834715c7274c364896d1bd22b866fb859b07a52b7e2b08a0a80c317c40304add85e6191a4dec9f9062626f22ceca4305b106662ce85a0831b06340cc4adb89ea13dc0df4ad98fae26cc3f54ad793da06d456ac5eb03d91fbe09487ee95a700d4017435786ae20ca54ac9ed04f1186e31a861a84f31eac2d78a9504f119ce339826f0cea231e2e08d028cc719c433a44918922231c3314ad193f2112419f47d58faa24c2136cc6704da31a2567c9f70e8a26a203cc76500f12b3604a8acb881e02ca564c9c10c091f6e69787951a611f263ed87c8958f1d1c562c6a70c3d2b0e11f81c10bc61742560c7df10be18ea4a0cc050b62250255fc6350ddd2af63fe81bf157735fc20a8d80928311e4421805e909f346c4fd8d0f1a46213a48cc9190c19095e12d825682ab35fc6c087fd128202f209fc155027d2a0e3eb850e94c315d42b784588e3b1c7439181c0891f0514247427798ce09dc6344631828a18c208ec11d02461c12507c1c9038125c60ac817692d7054422b48498ce619d23e8cd7f082236023bac96b12e2283217dc9fb05f62a0c31f46c392e6)))) (q (q (ReplayFast.packedGroup 6 0x78e4f7829b164506c61b581b083c3109435941cf939a2462052c20f0d0a3654062835b16da35540c480a4837713a41bd8a1a83731e5c0f141b185da0d9a0bec82d0e19057e462872c827b0a841df40dd912a225c320404f8652013c4f840ad94021cf418b404f809e27ba052cb5709b1013e027849b092e122423280dd08ee314c052848b0b12389c500852b0b1a026c06d878d18f6174c0c58d0300aa05f4018802f015a2fc4274822d043a002c34783bb02be02ec61f82231896081c62f854f18e6271c3ec8d6b113e04f4462872d14ea2b9c0d886590ed21eaa0d8c52b08ca02b46818489014a1e3424e8dd7092637c423f8de5093636541dc843d1aaa0b941738dff04720e144fc8d7f0fa22bc455e83d1079e216c0ab817706d207841ca415f90f6220c44083b30e7e10f45a7813d81ce073a06ec589009e122c2fa40bb94021cf44db8b4c80bb13a402e81be809f27c402780d705a6036c4f740b58ae6057a027c589140202d44fc813d13de27e42c48a01016a1d2c45c88c303860ecc43a873d01ae081c5ad84650a56026c2c381af01460b3c1ae836712aa013c05d84e901ba12bc5a8413d89b627bc2c48a01016a1cf406b820716b61194295809b027a013c02a81af059e13a40d880dc827b035c29580ad06ba028c3c6818b035e140401884b3095e04f20d8c4b3095e088a09ec4e90445037628081bb0372095205ac0b50d7d031e11b8243044d02d62c680d713de026c05a82d3018d02d62c880b513de026c29583f708ca19344f78589140206c45a689b701ae0ee46aa8d9518f611dc5ad8c53187e2db44628685043a312c62f8c730fb2340c44f89f905821a3c15b82a10ad2267c6eb8e270a56128428184b30a1214346f88bf11bfe1cb42c384f914ea2b9c68685991a522adc35086b1027a037421a824700aa00c401780ad09d2087c06c8b9302be37941628ae514fe18644518b7c81bb162405a8a01096a16245ad8c53036227e46818d9508ca19344f78a01169a26dc06b83b91aaa140c28484a11be214345f882a11bfe161c09e8b6d0f2231ec4d589af133e375c713852b138e271428280dc896b153c49589ed0b5d0fde280818b000227b42d74337938e153a0efc899116904f663d8a01169a26dc23b8c3f16da2314342821d1896317c63987d9113e1cb453a8ae71a1a1664160868f056e34a435086b1156e27bc4cf8dd71c4e15cc2b68de5163e0b145728a7f0c32228c5be40d7840204f205ac591016a03142d740b58b122804496854f138e071c0d8899f169a15a44db89ab0e3627144d7864d0f2227e423289ef0a56077c2808191048e026c0c580a30d7a027c52182cf0b0a161c15082e1087a110422780d7071a190441d883f016a0b5e2fb8a890bb9077e32689ef0b1228040d88b4d136e389c5ad899f0ad226ac0e3892d0e36153c4e389c5135e1e444fc850508ca0ee46aa85871b2a375c63d847718a630fc4628685043a312c62f8c730fb2340c44f852b0e4a2fc43968a7515ce34342cc8ab705821a3c15b86a5084a35ac6bb86b9068e37fc15084a10a0612cc2848df109f20b5c21a824700aa00c405684e9043e021c0df815702ee077c20c8d8d13a625b4368840104fe104c2cd8df71bd2057c6f242d78a1219344f78589140206c45a689b71c4e2d6c4cf89ab038e24b438d854f138e27144d7879113f2141423283b90b0e14ac3928bf11bfe2db41508c7b1bae314c06e415f85ee057a06ec7ab161610f422080dd05ae379211dc0870165073e072821e83631a4c2c48a01036222e42aa41cd835e150409e41b1838e06c416980db13dd06c62c685af08ca071c2c48a0110f619344f783b91aaa340c63d8b4f08ee2d6c6298c3f16da2314342821d1896317c63987d9113e14ac43a83b3036224b42a78575138a27043928bf10e5a29d45738d0d0b322adc6ff82c10d1e0eec3cb89f90f22141435284250b0e161404d82a11bae365471382e1018a2a2421e8441089e0b5c6f280dd0a02062c05182cf0d7a290c06b809f16fa0e34320883b107e177405a8d0313f2156c2538df1058a2b9453f861911461a240e78b1e81b7026c063c1cd035d02d605a8369009e13a411d81be816b0cdc4aa80db018e282c159876d14360afc11d80b4866f0cdc35440dd9aaa340c23b8c3f118a1a1410e8c4b18be31cc3ec889f0e5a29d45738d0d0b322adc160868f07761a9421289f91b2a128428184b3095e37c450d821f058a03745728b9314fe18644518b7c81af255452183f706ba02bc02784e9037e055c0a7823b094e05dc0f081df01ad08ee0a784c7043e1a7c27584f10132037411d82bf14150b5e17b883502be02bc25584a705ad06c62c48a0107662a9443a846505c214ac25a84ad097212f4490854f0aea27bc04d81b1096a25f44fc850105a6062a0d8cb5f1172070c38380a30afa0b3c52189f911860d74280804f036206e427487b896bf0cdc5aec695127e24c25adca010bea24b4495869313da1e024e5ca010e8a272a098c4e90262286a5acc25d04be29f247bc25f0445095e152825683c723dc0f14ae9825604c40df49db8cb2243426a88a09227280439e89da8f6726e45748d8889b7230c3f083ae89b329d457383859a1a16646948ab70d4235dc35886b907090b5e26d84d909be1ecc50d82b3043e021c16b81be877f) (q (ReplayFast.packedGroup 6 0x23143428c0f160a312415a834901bd0f4e2cd83d288f316242a7444f8136123c37641d993e6076401c877287ef026c0e64275872609d21f9cc530b3d0f462d08df0879f245c31788b4877f18844f943b9810202a21dac47f09ba1fb21d2c6510ed107362e981cc872b340c59f438593f60d7c53583528707238c4f985f286f728043a288ee86f31d14305434b8ee62364548433b9402271c5204337876610141e2416382c627ca18bc5af13e108a64f9829b1081049e1d28a1681cf2724316876281bf23143428c0f160a169c23c8b0d187e0e4c23b862280630ca42c48a01006202ec44188810e7e16345a789f081b71cfc5a740b5940226cc19b4075875e1c6a018c03113e10156400887c806300c44f7404f8ab60d2a018c0df090e122405a858901be122c2fa8489090e1e34500804f0aea119404d85d30316070c02a8031005e01d41038999075e136c0738a6480eb163403a87690f5502d606d89f8809f162406f848b0bea163463d8477187e0b04629868f08fe379424484870f1a389c500804f0a56153c103874b0e9a119404d80db0ba6062c68181c300aa00c43dd83bb036a22e409388c517e21f846ff84590c0a35ac342872d14ca375c2b4821d189a132453a821b05da1a7c3ec8ae70d3206fc55e8ad9118236540e48d55016a0e1206fc04f01ae037c4fc823901b5037e06f804f0a560c5c2e64171918606d206fc58916b6163406b80751402013c295817101be15d4555823908ca026c18b878d035e070c02a8031005e08a44cc83af09b6039c1ae42298ed21eaa06fc1710a06162406b85851402013c295833b0e961d3411c846501360c5c3c681af03860154018802f075e0c2c45c87e10c0a264c1ae85690b0e0bb434f81bb00ba06fc514829701be2b32073c21b05da1a642748787012a0f940df843d029e039407382288677163403a87690f5505c62c68075040e1da43d540e190d21d0a052c69f00b901d64f88b7d00ea27bc05280550136174a054c1511249029603a848b0b1211fc2fa847718a630fc5b688c50d0a08746258c5f18e60b0434789ef0b1a31ec3ec82b70cb2365432886550912121c0628a010a56119404d80db06b6174c0c589f91a0635543dd8031005e227c5f8872d14ea2b9c6868d290d42109409380a501c2081c26d8dff13260d7405484e902e215d43c383e506f210f20b8c8c50e5a29d45738477187e389c22c8605109e15a453f869f0c321f0c45140e1814a14ac2c4807508fe122c2fa86550ca21194244848713de036c4fc809b031603142e98031024e35ac32c835b1aaa163463d847718a630fc5b688c50d0a08746258c5f18e61f64681889f05821a3c15b87bb17e21cb453a8ae71a1a34a43508425005e14446ca8a891bca389c500854f0c022ac44cf89c51bae37fc0b882ed09d203843f0884f14fe18644518b9306761f0a070c9af1a0627e432c8d9513de1944544848b13da1cfc34888630f2203841c28d81017a158c44b889512ee21aa1bcc0e70fed0cee06c80df029e087a0b8c589140226bc23f8489090e036c68189f90b1a3794713852b14ca0da43f0885d0e7e218c3c880e1070a36042b18897112a25dc30b40e19be2165c24a837a814b27bc2328659018a0d6c6aa80750916162423f85f50b1a31ec23b8c53187e2db44628685043a312c62f8c730fb2122424380db1a06227c04d85d30f762fc43968a7515ce34342cc8ab705821a3c15b8d290d42109429586550ca227e40c58031024e35ac6bb86b9005e2a246f28e2714020ecc44088b9087a1cfc1d780e110c6153c6ff8b930f2e1e444e2837912fa25dc3718dd70ac6187c052893f1be5049e5008875064a081c26d899306ba02a41f983f5024d02d66f88df3092a23dc499407593e2031461f82c10b12389c500852b0caa196432889ef1b2a2314342821d18961a3419d8075040e1d143a5877f0efa1de41d78c53117231ec00080d708ee317c63987d9056e0c2c0b884e309b637fc392850110ce2fc4681872d113e29d4573846501360d6c0d78d5500aa00c411e835d005e3794176851109d2184c10a85690962127c3028dd71be215d44e387871ad60f7405a417181ae000406d89f8816b35fc1c24075867630fc1608b6d118a1a1410e8c4b0d1a19646ca89ef0ca22a2432a80c50b12389c500804f0a56035c23b858d18f62d6c185832518a6153c6b58c5f0472119404d80db18e60d6c0d789f91a061f646aa80550f7600c401784e30776227c5f8872d14ea2b9c68685991a522adc3508d770d621ae46ff85010b0a161c2818379133e2ac46eb80750b12280429580b5047a128c26e87e1010e1cfc09e886280eb37941c187d1157a05c4152807487070e146f885970946025412f8087043e0a5c06f8aca86f7021c09e437993f206e4288846506b6355468189c5061631ec6ca83b3110222e4552843d0e7e218c3488379089e03843c88dd717260d1c5be88a30c3229fc5728d5f0dd235cc4e9896d105237644dc8d891b0202f42b1889310d50de63eb8b5d08bd0cee4f7804f062d0cde3758600864b28041858336862f08e404d818a85df0ed443d833a85cb052411141d387060de2042c8650ced01d617284c3010a01d40e942e7943a13020b8c14f0982130c278817085cb026403e81d2858b0bbc26b4243875e180211cc3ad0649) (ReplayFast.packedGroup 6 0x1df2350c6a10d4a16d469348cd919a27c22b6c7e90ad9269e4fd85ef13161b2c3b089fb12221f9454286608797262c1e545a7918a169a4d2c2e10c9526664ff85150a0125fe0ee870c814f029c05783fe921f303c582487f93fa04641e2431b8636191a19ec90f13ed08960468225164221fa029c9f900a600ec19e497192420cea4b3c5650d3d173e07685bb0b9d1e1e3c38aac9283023c4b3493b865227fa49ac52d0a4a1afc382493393f211244fa49278b1a010a45dc80108e9013e07d8a1b009d192632488bb10ed0d2e076882b06952496062829b126a0a02238c9f70f5611c2491cc5f18e5246e2cd8aec923327ec68c85b3161d05f635f817c8e5f17c41a946398e5e18e2392c3990e4906c623281b091db23b447383da91f71d1430748f98aea15bc30748f793f627c408785e5024a18ea42dc809107118c642d8a00818f18c40a280c681d304cc0744599836a13542cc48ef94021d2c19d431184ba0c42471c14f144122c62328af2914727cc0a88aa2913715a42a986e8912f22343cc477f8ad215443bf4089825a022407446f593f2114c01f86f48e7327f41cc876e85d30b3c17442eb859e0baa37ec08d147a1bf20a1c1430e7105760a4815c823b28ec08e432d93e21eac32c832c912b2a1448486609127154441e412582ce0a7409281c084db12ec41e426984da09a206dc0db13ed0f2623f85cc8647142c191421190f6267a01bc42b13ee081c2c886bf13f227cc28a8659065e0a843678211006e05440d14211840a080410184370b0e16144fc89f7040e164435f89f30a2a196419782a10aaa293c1aa86cf060206bc1088893133e12ca108c9f913fa0b4410883c903fa27f416883c913e6052c0d481f103de0462259c2d30965224e10385690dd12216164891114cd111e22389fc90fb1eac4f843eb8f4a0faa379c6f313e521e64f886591222059a43bc2e105511dc6500892113b109a63b8800304d206fa39bc5690aca154c4fe887b0dd11c4e19083150e6e27e22f1c5e30e260bf2435c97516591c9e04c8a908c731c9c50783828bbb27c42f789170f6a18e42ee45cf9056173c398486993e605fc49e486793fa11144594599910a166242fc30b0675217650088810169214e28f85291415213e0d785d3155d07560ea814d0359207e4fc8515007e16ea2a2c5690a8a183a406c93b1bc90ef64fd89170779144604f863904a10dce43c81be849f221c484880d109e239412785eb13e1093e12789ff0d9a16344fb424f903e27e4427880d13fe0c7422a87e91212142c1b9898a849b093c126437393f2198442981ed06e614422a6c2070a99216e4e38763152e182a427c65d13ee16344ff4841885a362240fc81f13ee16344ff454d8a9a182a1f3c5ed07cd207e40688870cba226c42089f10fd2040c07f810115ae207c2b64841820603fc3b0483f840e1cf43f947378d8e1cda41ac39f0a5a1402414c5ef13160c3a05cc0af017212fa140c2a1050219ba186c987061912be48884ae8fef293c1aa43fb88ca0fea186c91b061913ae27581188fe70a6c3f947e193e605340ea83be8c43086c49586988bef18842fb459b918a166a02fc8a300be27ca3eec11302222cac4f8415b8aa6056c5004729836a17a43c2426b84d6306410e822d17e62fc45298c1a84eb27bc4fc844911f5048e394812281bf09d406f461590ee2aca15ac61513dd0a9e15382b4871f0a9c1c7449f893e27fa045c08b13f9136626c89fe8b33248c2cc41b1836227ea3e8cb4f13ed015643880548f9b2d1c4f740e3863a038a3ddcac113f51ee654d89fc8eff28043078aa70c011df64d38a008a131b2c28441b992fe06e206bc48901ad0b5e16b89f086570cac3dd464d8c9a27da3b6c8810fc1186e43b861a8d33040c34c476393ba280223dc103021228044e3847a8e87006c00b83828e6b008400e83828e5b150453146f3807e1bca03ac35500e90ff64fe84050792029c1fe472583fa2552316c4c70c5a06a2025c36700960d72333c3730ccd1c6649089dc86f30de450042c793c60b1a2cec9fb0b3a0bdc1b3459b9282166a121c24314011c1e4fd8353144e0d9a374cb4d140113364fe82df09991b8e54589f68d73159416a84b28d2716344fb4423884601b2303c85b0c0d1a460a8856514061c62344c9fb0fba0d9431d885f0c39152e4f885e90caa152a321c73d136a183a316c0510c85144628883408c4727f416f86f68c430ca44fd4409934a2c2409484dc878727f422280830785022e0458409078d187e103873d0a7518563c688b1035d184e4fc850b14f517de4fd84650479155e2b485570c1d16860c186cf13ed167e4fd880115fd166e60289f317e217cc57d45998f9a249a2b6c98b14bd144e1ea8d7e8a131d2c17f450593ee1cf436b438f856a2b9a1c3cd8b13710cde43d89fd05ba0cda147c25d04be0a3c1c3838f037d00f64fc8515002e006401e437586ea286a27cc05b070913c6047809089c72ccc0df44db861606d41aa861489b314ac39244c393ee1d842c84295852a089a24fc52b093d12d614d84e900ba052c11144b382a2144a257c80111410bbe43d82ef1401128e39a8ac48197311c2648c61019512862f885ef0479127e018872513e512764f9850d02a21be40bf83be892b0b7c1e6444b91f2112a249c4dd069306fc2748970856b))) (q (ReplayFast.packedGroup 6 0x183236bc9f3035e1d7c11444958aca1252312c7ab119911ce26e8a1086bb27bc4fc803f0a2a207c57e834086b31eac36b8bf30b6d0d0e53d854e860b162401141d398a611dc31241bb964a215c54d419588ee2d4a06ecc5b005311dc52c4027908226e2011c195030a008c1ac89f0804706544fb8a01030e27cc0c88027004a008c01481c3030a0a843c989ef15c6081c1d7874d0e961ddc3bc888f15ca27f418288070f9622842c282c9068618843b6835d06a6147429381bb0b8a023c043895d08e615a447182d903a603721a1ca010eda27ea182ca0113de27e42858ae713f2142c4fe8a01111e27bc3c987910f2e0a841a1892b15da15a420c89c51382287400c8a9315a20b8443988d711ce0c1433483db130625445214a1d86862872576c34313de1e4c15088e314392b9e4fd8ad105c2136a572c9ef056211145aa4ae3832a06142c889f095c3122c19d4adf8b7a35ac6b9425384e61e9412947e193e614343f04ab9803e007400b82a10f2601744f74a6593620e0a4f3cd0d14c9278e14d81510a1a22260bf8888912727cc4fe850d0fc2224a4d6cab913f9169668785a4909b143442643b793920eda3c7c9f70e7a1e3a420c9e31081172e018832b13e5168630c8af51362279a0c2c18513e6168208ec9f10bde0474466457793e6143402845318a62172c4fc85c113f5045e08b857713592b764fc831d0de928765628017143a021c33782a115252b164fc81bf05b22ab2031c5b7139a2fca030c06300c12ab62248ac494d3301455646398c722bd21afcb25153616d4691420d841a29a41af4acd8aea10621a1c9f90a160d0a548c9f906d62a42561c79906490d0e4fc836b05b60d0a26bc7ab0d7e2b0a0acc15909ad15764f9850d0ab914e62c28a0a88c327ec1b6846106cd0a3e29c828f13f1139e4f7844509cd2b2e2ad8ade942311fc262495789161362435c58d13fd1b0e4ab886b0d8516de2db8b05156a28442d348f38e6623ca3eac1c10c4e1f52562c03b0e612b0653f838315e92ae622286f6956f2c1442580f69567107c570490188ca006c176872491cb240447488e4851b2bd4425861882f705ec14641b193f60c4c0d8497d8aca281a49cc9fd073220f2384c939127e1c223e7c97d0f9d2abe3668b1a86ff06ec1bf84e886eb1f643d841bb86ea06ea459c8c5099109e64fb86cd04f11dbe2d38af48c57098c315446b9416286c235406793fa0e64459876f00ce06fa177c87b1402154c17740f781ee2c1455a8a1116512ab654c8c0f156a27345f98b28954f27cc5f885f315b92a963428af917e617ca4dac2c1136927ae2dc88c50d1a13244f541899532062254dcd3f156d230669f8ae28d6334fc35846a191821a82545c8c11a51227e44f86a094cb227c694426b84d6312a47bc26b1899002e135800a843b087462548c5843a31322dcc21d0015017e02f85b88c33017c30c468580be31222dbc8c50b6d083e462868481ef083c2db404f81ee013a1b9c37313f5014e02989ee90bf043447b472990be28021f5c3eb13ed177e2ef89f6854f27b439440df854e037a30ac8010c29294653289f6934326844ff49338b1a27da1d0c88707410f261e489fe86630cc449947198e3228024b8c9711401190e3218a0082bb08040ae485d820e2172108c21114010f9e1f389fa8bf72944500454d84e6027c2fd4281891615320b3c0c5050104760b3811c83d7200447581eb08e91b9e4fe884503d61b9c0da49b58d1a26d24f5c7d9043126d64da821890a321441dd8c7b0b1a27fa428ca8b17e608b410e8851118a27aa545ca8b043a23143424a9798a611dc3474a8b80162a6c54b8a8a9537312c34683bb153631ea551c97902a206b254dc58d13fd2a661078684951731ec1dd8a8b13ee30fc39988f29247314c23b8922952f16344ff4a9185b616aa545cc53001611dc34748518016313434644198ad2154c3be41f190a207bc0f8841891f3248447c4a7b8b1227fa53ac06d077d29ae365846294cb1b2c2d744638f5620a21c9c2d3115e06ba161c39305850e561ca89f887e71aa423142c385860fca407c9f905be203a36dc58913fd07760a9817f03ba1b6c28683be94c72a2432889ed0ec220a24afc09d044510164fe840512bd297e520862c93c719e44f14a5393162cba427c75f109d293e3b681b4815f0bb405783f894871c2443e4a4181621302513c5890175288601889fc943b007c00b829109d2021c0ff85c48faf0b843eb82a8941f196425749dd88ca1aea4d0c50d02fe1732478c14f09d22682420cd5713fa19e442047c58f8a23c458043c98a4a0f22338c6cf0b990dde4fd837706cd188e5808ab90b6a19c2229c9fd08a6188a0f1c9ef0102078a29dc29b0a7502b650080ad15562a624b5c30b14012556190832911590a2e062828b00851ec668d89fb0d421aac463889e839f261c3d881ce84ab0954274870386ee0dd2322c3550755143e4fe87031366143a2bcc9fd0af21914170896a90ef081c53981be8ddf1d34377450f90ee143a352c9f9007e1454224831d0b750e861d0887b0d4a25524ecc9f7075e130a4e6cc050be6243a4dac0cb0fb1151e2ba85470c1505d60cd81751059148625884b915a10f3e45e83ce8497092c26d451b8a361484505402b80560114314459b8b361862352c40513f9152624585750a92) (q (ReplayFast.packedGroup 6 0x20e6f28a8680cf10742108a0a800f001c033808310e202ec2c489fe81b7355454140078106019c00389ff0aa2121450e400781b627cc00389ff02fe143429585cc800f036c4f989fd0106019c4fd89090fd227fc0bf850d064227c40e783c3110e1cf423a85cd15ba161428f85290c7e23a442c8007073a27fa003c6e90b520234003839902310f0e22389fe86430c8440086f481b727c406d80830f050e9e425890e831335cc5738a82824f03dc425818881b728042c489fe8107019c4ff808301b621d451340db93fe1624500408393fe019c4fe8445088e1cf44e381270652020c3c989ff10d6111c39e89f101b624ac49689ed08e1020e4f98957103e05fc286832b09b216142c38489090e174c50b877f148a020c1e1845d07be0b7424d83bf08461be206dc9ff088e1cf44f8806710d6271c4ff858908f60e9c44680da874f27fc2c4860a824f019c4ff89fd088e271c22289f113f61fa448b863113e62b74093892d13160d642f5830b074e102a093c06713fa27fc3188447138e1cf4222812710421514202849c8c63019c4f889fb122e1fa44ff89fd088e271c39e84450f2618c4495892d0d8e0e9c20581b48c63019c4ff89f10b12111c2c68631111a222c06d46318c62019a205c6350732102a363c9ff0d8e1634326440b916a023420583de8dab1b4c34783d71bc91a366ec868c8da334644fd86ab1682227a134c9f91a0609a215ecd8905791b166078ab4883f107c36846b7883e37aa347c96d0da11a364b68dea8d0b35e46c746439aee1ada312cd771b1d0b06160868e8b7316e4346400b80161a32200ce270801104e71384128bfb023c2fe45398a7227fa2e5c01911e1031e10080c68abf278c4fb40f990822802027c0f9009d0f261e489fe8aa31214570449f8c4a27c21bfc70306fd120e0108900888f1624500417b82f627da152c8f313ed017e0eb805e82bb120c0ae429982062172132c95d156d075e2db86848253075c14c82a5025209920c4c18916090f8e21286b487a727e46818afa86b327ec48b836485ff22544fd42699a1a24646af41dd8cb21e9c3b441378b12190a033c0670b1a27fa033c0670f262bf439e89f10c9a1afa033c9f30a4a019c09b844713dd04de09b8afd13e21f4436386c513fe1624471413793de1bec033c06715fa27c43e886be826b002c54b40678ff627fc13489fd073227bc2228b7d085a355c0ee8c7b1a062fcc11685b915fa1cf44f88359118a1a341dd8d9513e605fc40e89f91bca35ac3f082ff11ce208468c8e27155a045c35588b31bfe10943ec86b315fe35dc6c689d305962acc4dc88271232343406e8b6d05062e545c98137026a04cc03384990ab2157c42989a084d32bf44f881dd13f209a44fd876d07a627b41f143d395fa1cf44fc826913f6287c4f888cd0eda278a134c9ff13de0ca42e5849f090e0fda0eecc7b1a062fcc11685b915fa1cf44f88359118a1a341dd87fb1b2a27fc4f9817f1bca27bc6b58dd70fc207744fe8d57085a0e64222882116fa045c17f8d190d561094359834711ce389c6ff826913fe27cc57e83d3125a27c449589ed13de07740bf87e113fa1ccc5a1808d10cd09a662988b30fb22bfc6bb8d8d13a625b46f486d504d10f4e4ff89ef15fa1cf44f887fb03ba239c7138dd71b2a27f42168d6b1aae31ec6818bf3045a16e41ac88c50d1a0eec4f9817f0fc20e642228821022e0bfc68c86ab084a1acc1a38b7d103a37945b683d303ba27f44ff89ef07322bf439e84451042272450a873909390f4e45987d915fe35dc6c689d312da37a436a8dff13fa10b46b58d57045a22cc3ec8aff1aee36344e98d0313f2379455983d3137237dc4138a2f12321f74686828301b909a668189f91bca31ec6b58ab307a626e46fb88271be237cc517891909ea25cc3ee8d0d04d22bcc4d142ff93fa154406289dc83bb2bf44f889f91126287c466876d13fe27bc4f9873d16122a244f6898b0bde1d8417f86a903b92c2657e873d13e227e44498a1f119a1db44f14a1f8b1227fa4f1c7610b5d224e4ff89ef13f60ca42e5849f090e0fda3fdc9ff13de2bf44f98b0902fe1f844f189fd011a219a2a8c9fd13e605fc3f084450732240441087fb0f560a4a1cec9fd13e614340bf839d0aa2101422288930546287c0d24b098e7a16240564aff9a0627e44fd8d190b662c9a0eec1dd0e192bf64ff8589140118e631c8a7e95f7343448c489393e605fc5a188928e671ccc3d3829295e703dc5b686848793142c1e4417d8d4605f228cc51913f529de59c89b88a330c2453b81c086330c6428c441b9afe36045718ae708352ade68c89fb166a2ada28cc03f0a320b4c568435b88ca0d6a3e2cd0f1a461f12424cb411091098e634826318cd2bb6010801f022d2b9e085810d0a612b9608981150a612b8e00b8019022d2ade5928b4106bd14964ff852508fe2682556ca011392190a15fc5bb0df1022604489ee84cb099415f4a9b963a00a253dc6231abd290e6078ab68c7f14b4295863e943b1cf450040dd98a60372189c9f906260dc4556464f8b1a193a508cb011181257659a81ba86bf34341af40dd95f2037248acaf91639046608c88a486bf2a2c1af48e78b1227fa471ca01117202ea466c8830175210618585f4903f27fc24284d88c87280449086428ef30304023460d922a) (ReplayFast.packedGroup 6 0xe2e0da865315a90e1e6b588411ae61a144e982cb0ff20e1c2b8838a81eb05143c680f4808f0ccc0c8804686d327f41e9808a81d300e407441d7885a35ac1078127118a16e41dd86ab03c22fcc14181d70fb22974453882506d21c0a426c6bf109906ae02089f3053625ec0d5484d8d9e24f2379c9f30a2a00fc0d0438f93ee1e5c4d4416393e614340b1430193e60a6c4fc803f0a2a1bcc46c830103490da61c780071809016602c83688127024c4af40b194e202c442640079346001c4fb45d18d121742425c58913fd1d9e4f9829b007e1d9a40fc81d1096207a399c66315ca1cca42bcaef10ad231e5218d728b6b09942da8b2490af284446386228d6b1acc42b86b492f729340d0427992f609e41d989a313ee289c4ff497b93fa0e6413c487193da27c2231c78312f5114e200887084f327fc4fc845308c6268c4fb858914021cf44f8827914a2238a4dbc7bb0239118e22489a313ee001c0628589140202ec441888113c227c44f6876108c627ea47ec6c91127274c2008a8710e3224c13f461b93ee186c32c88710e7a26dc13c88fc8ea31b343a8497b904a35ac4bd4a4993461412229c45313f10da6016836894872bbc51bc6b1118e2a0a4f0c3b310f6278250fc95d13a5285e0d68a158be2256a4f1c151034126e635784d08b9f0a842e749a38b1a27fa4bfc3490ee920ae41589788cfb04b407a42338cfa08ca4bdc95d021a189223ec47d12f521760aa885c8cff18d42cc46259ad635544fe87bd0c4a19fc578496d897216aa180c30112f125766aa835f104a06266aa89fd0f7a18940c480bc923714340a88a5f0fd924662b98de4921727ec4c58a368b433014594859b0fba1682484c5e905f924064f88911166d15c66b5842d0ae123066b9834713a62302342cb1315be1a12479c24f06150c8e19189fe91e3174c474c75f028506663de86250ffa2aec6b983830331229e2168d6b14221e0c4e982cb1506229a473c53f0399216668c8b3510b1098e13182770f652336441888114a521261af8425068e1b24200827f082620744248a868c733794436427795da2b9413b8638918326ec3fc48ab8ae21fe2453cd7313761fe244acde50ff32c4436984010ff209fa449c81d082500264e280088ff3104c272c81d103e13943fc44219aaa0e746b9842083332a0c0cc8aee911b1a3440e488b93a621b6543881c89cb13946eb400b84d6002a435c8f700150d260a7801d003213741a4485d87121eca014c915005109de5768ae304ed09360ab8311049a081c47c44219aaa1082042cd1b1ad6341423b8c5314b22bac6b589bb070e098c042484993a61ef431282631091216668c89fb0d6a1acc5a08824908734644fd8aef10851ac62d28a7a84f709ec3fa86b0884321640888420873b34641ce48599aaa27f44dd8b3d0843346421089fa90a725fc380484b87ae37943fc45818b022a0411f48498b4a29ec6b9484394222d0431148418f8a2d043f042c395062d0453d422f81be2a0a02fcc3f00bd037e06f82c31a1e08ba1a4c019003a0d221d5ca0102020eaa146c20f051a018a413ca691532290a40fcdf910d920766fb886c8c87343c54544019bfe10022dfc5bf0c851ac63588642884b109432146b38b7e1aca35ac6b10d6509ee35886b483af075c13d47fb95f209ea311c62311811f863118d608f8b2c046b046738ce6108a3bfc6cd0efd017e3e2805e8deb1bd4500436b86d62d623c9c79313e5172e01085ca8c7f0dac53e45a98c7e28020eec5a914010466404811881fb07744fb404f81fa013a378c6f113dd083610689fa86330c644fc47c5824e2a92368c2b70da11ed63ec89b50da11e9e3af89988f2b30fc4d888ab1235094e12987868e671ccc1374127824e018a3c9c50d097a068a026c05700991e0e6b5842d0f791dbe500876f0c150dee1bd8a0080eb041407f80748eff1b2c47147739402271c49089b310ea1df23b7caa90c05170e4fe89b30b851cce39986628e930bdc02543b786160eda322c64514011d1e184856c8e672bb438e472b885a2c4a391c03117e51c0e5f981d7187e017a03cc017003e1cac5248078839f30fc6298477039d01360268772839f073c53f46078bca181a37ac3af06491b1e2b9872a8693008438b83488d6f142c23942c589ba0b140df429584b60a52045c9fd073215940458739037d19fe6b98ae315050be617c849487430bb41d0463f90ea1d8a30ec63f13fd0dae4fc850b062a0b6c1b5861c8ceb14b42e64657925a23ba31fc52314950eae082874707550ede1db81b481670f8405943b78fce0eda318c4870c610636391818c8c630b4c11c45a993562b2222ec45d0d7906ee59281bb15da2b8c13b8a58899330142644263987e1ff455d82631581151623b8284899327cc5f885f30edd0e761ce8d5e893712040d7445d8aea15bc2a7430f93160c3c527444793161ab41cf43438dd60d0a1bdc92106f510f66ed86b680bf00a454d884300bd108e68c89fb109209ba1d4c74907521f94185898b076d10864dd83870ffa19d433b441d8d5a262c2f787b5073d018e1078062881723dc264420b8416119421e44059aaa2bfa1ecc2dd114d0f4e046865e87870dc453c43a78f2a2c5a1cec7c507a50c861ec83c681e703c4079890a846708cc0e0428d874e16da0e7caf514ca0a3208cc6570cfd))))) (q (q (q (ReplayFast.packedGroup 6 0x4b407a4119816227bc2c4883f1401038e0e281a8816327c42c48a010162163407e40b18b1a162450089ef13e202c432c87ab0ed60a4c3b4832f01c6180408c809b035315a439d8151045227f409e85d31366128a08cc6590c021d6419740e395562802058c7ab0cb22804301860b0ad21634496892b0d2e0cbc0da80b10bfa1d540a8813c81631bbc26140af82a225f2034c187018220ca02ac0550b122802023c0c1008d01564f7800701c606a44fe887b016215a41028119000e27bc0d489fd10f602c42b4820500aa052c29d8941015e27c202ac06913de06a44fe887b016215a41028a6100f210e414d89f1036e01544f78437035227f443d8a6113e202c42b4801b0d4a1ee4507841507f627ea0dbc1bf03b200c44fd8a0f13f202bc224821706b9046605381b70e6e29cc24e800106321d341d780310e7e27ec08c89f083b30a6c0bf81d8816306a44fe80e3086e02c400389ef013610e414d81510a1a16240e685d311120844175824e816306a44fe800713de026c071829b014e02c40a881cd14ae087c18c8087093a00c44fd8a0f13e1081610382050dd1093e10380a48353001c4f7829b011a1a4207ec7ab0d2e1fda034c9f113de01a44fe8445086e03f414d817f02a214341ec82a3035107ae14d817f0a7a138a07ec745134603f2034c74513e201a42c680fc80d327c40038745139221ec2c4876f02a2180c2b48379091627bc14d817f1236228c03489f9141e27ec19488a681c727bc4f8832b13f605440578a0f076227f202ac58d01c6081450081eb049e27bc003815112fa27f40718205040e015430a865d0e51093e07182070aa2080410186ed09b227ea0f5c03713e106de4f780070536029c0a8850d039a22240408a9281c7038c2c48a01110e06dc4e380b10832056c3a688f2836f1fa44f78a0112e2221c127874b0e9a0ebc38f878b0551038e4f789fb06560ca425f84d8816f141c50040b193de001c14d80a702a2143444480a4815f27e401f86a504f20a6c28a858d02fe06b437c886f040a00dc50040ab93f2145418e89f1122227bc3498449007e19641a0834d02a214b44f885ef0f5621343dd811d02fe06dc2ec40a78862029c2428a0113de1a4c2868151091602bc477874b0e6e0cdc38d8437015502be05384bf13de121c244878d0d2610b44fd829b090a28040e186a500420d544f8880113de11d40f5845506d1029e4f7850d02a21a4c05880b71402029c4f786a50d2602c450085bf0e6e1d343a584d50aca27f417788eb08ea27c2053c9fb085a02bc07189fb08ca0bb44f7809b0a1a054419480b706ce0d4c383852d0be2029c3af85c905d5029e23283a105da27bc04d85890a1a0544349829b065210dc17580a7006608a44f881ad0d7e1eac4ad40a78a82213c0d786af038e029c1cf87ab13e1029e00f850d13de0a6c4fc81631236010444d874d09aa029c185892b0cba1e12053c5690042006c20c87630aea029c46584c4815f27bc3528693016228042df87370e9a1d2c26a856513fa0bbc475860f13de0a6c34980b1140216fc2b289fd05de02ec39b82070d4a23ac2b482e110e61714167874d0e96135c3af884f048208dc05784d513de24ac05c89f0815f1d8c23280ae8c1f27ec23a89f08b7f14340a88a410fd9135e04d89ee897f27bc04d85d2885b14340a8829b06520c141958033045203044f881ad0d7e20cc3d58a1480fb1624500809b0fe629cc286829b152606fc0478873117e0b840e185d30472131403e884e84c730fc131406d93e601b426b44058f0618921ffc9f913f616cc68c8d031ad6297435985bf085a101205cc5fb054e01040b140ab81720ffc05380ab097d18362e2821f0ad2081c301446b82a2161423545bb8b1a27fa004c98900110f364fc8449035e22a401a85ba80cf0b7403383cc87b30f644fe4507910e1c6213bcc3f04ed135e28383be878f262c4f885ef0f5621e426b406b878e197c03588b68bf71e7c1534277950609dc5214593905a0704351862a89e327f458c8117117a1fac325856909e1150e48a8544898f263c4e7860c86f328044e48378854b0a9450044a3810e246a158c0cb0f690a964e488fa85131c5c2a1409d813a16344ff409d93de27fc143809d02961594503409d93e61afc3d28745124e027406289dc850f02744ff8287018a2772143c7a50f1e27cc14389ff09161d143b58921013327cc286814d077e02641be4287850e16244ff4287854a27cc4e48593029a1d143078569013a0a1c36789ff0a1a0efc4ee8099018202fc2e984c6850f1d143d2828b13ba27fa04ec9a3050e128c24589ff0e8a02745198acf05620a84462409d93e624840a589ef0aca02342ab822b013a1fb2143c4a30f4a1d1414486cf050e010c47f865b06150a26251848b13fe1e943a2801d1392162414488ff0aca17ec4f7892b125a155c4b08769123627ca2fdc6eb11221dba2abc2a105362102251c9ef13921d142ab808d094617ec1488289012117ee25189c90e8a155c2fd86bf13e6052c50345fb8e8a23fc251808d1392155c3d286090db60de41aa8ac702a604f2251c7451392268c42585fb11fe183c447889106aa1d743b084a2800f001c4f748c58aca0242453c74512ae27cc14480fc908326a44f94703918e26ea329c073035d0f064fe844507810f4e4fe82d51359) (q (ReplayFast.packedGroup 6 0x228a048c9f10f560472035c9fd011a2634048806a82df27bc4f9829b123505ae50d85c482cb057c6028c7b0b4e00a20b0c2d91325052e4fb87450f4a010a098c9c713121eda092c9f9089218fa074c9ed125206d2058c9f10b1a27dc05880e90e961d34542812510f611d422a8a0f13f210e4055803d13e6142c098858d13ee02c4074874b0e9a2a14092887b08ea115450789f90872070c01a833f05c2136a098c3f7000227d41d7873f168904960748207000e026c4fe8445073215941e981cd0d3e011c04540e98b1a27dc01e89f301561da44f887aa81c71a3c34684528163162450040ab93e219642c689f6814f28041858762812f0ebc50040899096287203fc3ad05d501f610082e480ef0a442ab40758cf20b1a02ac82504ed00f6001858d13ed00de13c85210149000e4f7800304f20a6c4fc85150872112401f8341006e00f43528589140227c43d5842d02a20c644268055040e2a4c25f8a7301022b1447481ae80ab054414d86590ed614dc39b85d90412025a001c43b13de0a6c01b8589140227c432c808900fe10b4001808d0d7220fc37480550f561dac14d892b0b1a193c3b4855f0eb2038a02ac33b0c1615042ba85cb01d1000e2c48a0113e202c44fe80030c6a195c4ed40038b12280404489fd017623ac03f815113de0a6c01b805513e21eac32c8003125a24ac03a80ff0d9a17a440488450172216c17e876b0082081c4cb855d014e01f203aca0112562aac245815105361eac32c83af0ed61cdc2c680fd0ed2246a001c589140202244fe80bb11d601fc0a8850d13de00dc216829b00aa27c43d58659016210e4053858d097e026c09f8003011e021c2bc816b015601d400088070a821d7c42788a10d5e01dc335883480eb28041d782430ed60cbc3b481a8800727c432c8589140201fc01b80890b1a04fc4f7809b014e11944fe80bb141e0544286829b000603fc08185551012211410882a7040e01040d08a92800727bc04485891402026c03f80370b1a029c21689f10162027c02a800300021af403a89d8800727f405d88eb02a2143414d87ab0a821d7c42785c5015229cc54980770ad2106400186bf067a1b8437287f104861c242c988070f8d02ae3d580ff02061b342f48809108a0a9c17e858f035501fe2c48a01011202c43b8837b024a1624500892113de25044f880b1088a01fc477867f0d9a04c203fc9ef01121624500894112421dc40558445053600dc24180e900fe13a401c80ea824b27f4297877302ca04e4133863d08a20962074c03713de111414d865f116102ae14d814b0c3e159c503407f8aea1c6c1038224806f01fc48580ab09fe10dc215843b0b1a162450089f100aa27ec2f787ab0cb22a74058809f13de00dc35f833d0dc20bf203fc9fb1316072c0448589140227c402a89fb0bde24443d58659153a02c404f89ef02f2061435f858d087610ac21b8431006e283c4008365117627f431b821b103601544f887ab0cb227ec48089110ea2162450080ab153a02c404f89ef053611b41d8877b091a03a201bc9f9006e00fc03f829b0602021c33e40e98e4a05bc12540ab93e201544fd85ef12221eac32c8a9d0b12280404480b113de058414d8125027602ac0e5817902e6283c1b288bb13fa086c22a808d01d210c40b741738d7e27c43d586590ed627bc14d843913f21454224803f034a10ec41540ab93e202c409287ab0cb204ec3b5816113f6240421c859f13f22664055412580aa27c43d5865913f6240448881610ea21624500812502c227c402a89fb0bde1eac4d38178824b0494405858d13b104964f889fb0bde244431b8661032604920b7c6350e4905864fd898a827f1d2c52841318c6a23bc2cc84d50bae20e208cc7450c66157a07ec25f010e183207ac76d0de902264f8808901ea163407e40f58b122802044c0b102c2027c4f780890b122802044c9f10f56237c47088db076621ec44788870e9627f41d782a7088a02342f480410536187c14e84e7011203a421983fd037d02c62c48a0101621d2c07a88db0a960d5207ac9ef0b122804058873d05361d343a58207065a27ec4f887ab0cb210e408c89fd01ea0064010861f04ba052c04082230ad204c44f78589140202c439e829b01ea187c04781190296081c12e82230ad219240e589fd0e9a27c43d586590fae143c46b88d50a9620bc2ff83af0dd605cc0cb8668826304c44f788d511d628942fc8319092e17c43af813f00d206ba098c87305c201f415440f5823227f44f78589140202c439e874d0e9627c432c80f50262001435280a711d6135429785c3133a239420a858b033e2344469853304b104c62c48a0101621cf44f7811913fa026c19689fb08ca0a6c3a6874b040e27c421c81b711d629cc0df816f0ad210b428680a902a2161410885d3011e088c14a804b0af21474293846b06fe04c42088b0282df10e402a832d13f611944f780390006162450080b10e961d3426a809b023227f414d89f10f5614340a882110096068429686bf0bf608fc49587c90dce1f2c0e0816f08dd084626a862105e61d7c05c41a18342296c27c41d993f6148c3a441b794021cf410389f90a2a112401f8a730a2d03d64f78589140202c439e829b0e9a1d2c103832d13f627c43d58659121a276c2a585ff13f20ebc28a8449007e000428b808714de) (ReplayFast.packedGroup 6 0x279458a80e282eb27fc4e387ab0d7e05f44f7861b0a6e196419e813f0652081c15089db13f2219428581a511e62a4420c80a4808b27fc01887ab0d7e290c3588d1b1a0a17bc022416d929e128438040ed82fa001402bc6bf0dc616bc0d389ec800b1afc3d585e30b0202f44ff817d16da083c0318c0518f6065c4f782070e7a1d343a2874b075e30fc3718c53081627ac4f681c30bd22abc23b82a10f2e1ebc3ec871305fa1abc52c86df0dc21b6436e86a117e213241538a7f0c8607546eb800510ea21ec6b58d9501361bf46aa85b5084a1ef41a389d300ae27fc0cb83d7162a37940d287f91a361c0a02bc68f080209fc209881d150e015c4bf8de480af21ec6ca88751ad611dc62985f3180a2a1c3468de513761b1c1a48d7316fa045c11740058e9627b41d781c30bd22abc0be86bf0dc60a843cb89ff0e261eac17e86df0db21b845f8874d0dba0a9c3a2873d08ee31ec6298c3f099229fc0ea8dd700c61ebc52c8c0508161f6432185a7041e27ac35087170d5e081c2c085e3032e27bc02b874b13da0ebc0e185e9155e05f435f86e305421e5c4ff87130f560bf436f86d90dc22fc43a686dd054e1d1439e847718f6314c61f84c914fe07546eb80630f5e2964602840b0fb2190c2d3820f13d61a8438b86af040e178c0cb89ef02da044c2148005118621142328d1b0136365442b8aef0dfa174c13d8d55068e290c34289d30d1e100413f8413103a2a1c6f285230ae607643638208800b1afc3d585e3022610a40be8c7b08ee30fc0318c530f5e2964602840b0fb2190c10789eb0d421b8c15089ef1a0a1694311827b1a0a00142e08c3f0be627fc0cb809b06261bf40528a931aaa15a4523808f010e03b4249819b0d0a379446b82ad1b2a23f20b6c74b13da0ebc0e185e9155e05f435f86e305421e5c4ff87130f560bf436f86d90dc22fc43a686dd054e1d1439e847718f6314c61f84c914fe07546eb80630f5e2964602840b0fb2190c10789eb0d421c543c882070bc6160405e89ef1656070410889971556252c49b89491bca37cc0fc8d050b4a188c13d80db1ad61edc181862f079e22d4482890d141a0e6c0e8809b102205b437e839704ea05d2108c1c902fa31ec3a2873d08ee30fc35f87ab00c6314c3d78a59180a102c3ec89ff16da17a417e86e1099229fc3218bf10b4e083c4f586a10542070c10385f3032e27bc108893f128a379410b88c3108a346c04d8d9510ae2bbc37e827b1aaa0d1c13b868513a61fe44f2867316f9085e20c869f024908460e482a103861d14629873d040e27fc0be8c7b13de37cc1088569132a1a7c4ac82d9024a27fc2f487130386065c461884508ca346c1b3809b1b2a215c5778a190dfa09ec6f28d55068e09dc3648685112508462e089ff032e16a43028d6b13d21acc0fc80da80af27e468181a1108a11942d286231a36026c6ca827b0dfa174c1a38d5514861a144e9821102fa31ec3a2873d08ee30fc35f87ab00c6314c3d78a59180a102c3ec86430b4a188c34289d304f60d1c10385e313fe065c4f7800502262b94214866300ae27940528a930ff2291c04384931bc908460e081c904220f5c2cb8de515c61fe433189e4842305f463d8c0500c61d1420587d913fe083c4f5873d08ee30fc62987af14b21a840cb80570d1e100413f8413103a2a1c6f285230ae608261a482c483f3205c40c809b0dfa1faa06dc5c1032e34142d286230f7a0ab4364840104fe104c40e8a87055635cc18981a901b5075635f87ab05fa1c543578745040e16042f189ff032e27bc49089b30faa044c0ea86bf0b0226cc3d585e312421f543ee8113039205f463d87450e7a11dc61f806318a61ebc52c8c0508161f6432185a716da083c4f586a1017a07e441d809083f3065c3b9874513de1cf443d809b1b2a35ac4d9892108ee314c61f82070be630144ff817d18f6346c42b8aef0d6a1ef44e982cb03f2346c2328d9513fe17045be86730f8a35cc4dd87f91bca148c246857303b205641b941f993f21f3c37e89451aaa379413b88aa83ab077422c8a61138a24fc11987cf126227e4170850b0b562a441b884e91426153412941a7834e1aa436c84d0828708040a141598a460bdc26e8158836f1b6438641ad863a1124285829b02fe00fc0ea8a73154506a62b282df12ce2b620bec58d13fd0456088811502f906960d280310d7e1eac53588c30eda0ebc4f68926834b0c4c4f741a18d7e1eac2f7875713161e8c3828a3b061a29ac4fc81b911861db418783af117227b423885ad0dbe1b740e083090fa61f7c30b88f5092215fa076ca830d6220940e983cb1a35015e3d586bf0be6065c3a6874503a61694358827b0d0a0d1c4e9868f080209fc209881d150e37940ec84a1008b230c187400393fe026c0a884650536067c35f89ff08ca24ec0a8829b0a1a22240018039008a11943af82f309fa012a022c1ad008a07e402d81fb00ae07d40348993070a14b429382f3035e03b4103884f0d5e13444f840ed8d7e163407686bf0fa227c2076c1a1084e10d407641a18b0a0684062831683431104505855b04c201f20cfc50d007206842bb82f30ebd065e2c489fe810b27e44fd85c11a36341423b8a59104a2a0c61f81d3010a21942de8ada81e71124079419380760dc439885ab089626920b9c9f3030205ba08ec1850d7e))) (q (ReplayFast.packedGroup 6 0xa8e3108a00853b1b8c50042958a1228020dcc1b914010a264ed8a0084eb1db4500427188ae2802137c7c11401099e22f8a0084c3266c500425991722802129c7811401093e4318a008497133c500422f86722802112c3f11401085e4e18a00842b2704500421192562802104c9ab140108164418a00840726bc50041f9938a28020f7c74d140107664408a0083ab21ec50041d1924228020d6c92d1401069e3a58a008337083c459892300c608740038c3e830f28043a688830dd102de68289f910a209e461f89ff0aca27f45238085180a09ac49187d9113e355423b8c5300c61ebc52c835f13ce16c40e985a504f61a142a98a010ad2365401e887b17e209bc33c8075059603ac6eb80b7093211646b585750cee27c407dc9ff023a0c4c4fc8279148e15944fe8085109a154c18a850b15221eac4c685e310de2bc456282bd02b22252075c2790aa6280439b89ff023a0c4c2b28d55187e27e44fe8a47010a301413589230fb2213418a850b152227c43d5898d0bc621bc58a8ac50d1e072c20080b3017a09fc33b8413057a2232042c03110d101c64fc8553140215944fe844913c215a40388bf1040a05d2038c279187e27dc2b289fd13fe04740188c0504d617cc4fc84490b0e154c50089e11b2a3554682885102ca057c2d380cb122a151444f89e706be03ac13c85651aaa27dc4fe89ff023a00c42f98c3f0aa628040b28d05180a09ac0af80cb0b4e24542a2835f13ce27e4428889f089227841b583131b2a15a463d83150a162a441eb889b040a1d343a281d30b4a1ac413d8685068e274c347840104fe104c40e868d010a262c59d857309de09cc11f85e7017a26ec6b98d6b00e2029c2f6825281d737944ff811d13ee09e42b289fd0be60c4c6aa85531402156c52385610ad231ec61f89f90a16341444d82050e8a074c2d286b104f61a141a389d3150e1b54200827f082620746f8859709da129c43782971379008e4ff85870046129c6f884b91bae09e42a98a01092e156c61f89f7023a27e416f89fd0062301413585f31aaa0c4c18e85850892070c06088af030e0c144f0889d17e236540b2815f0b4e032c48a85451a0a214444f8279052e154c500856918f627dc4ff889b040a1d343a282710616029c629863f0efa35ac2ba884902b23792011c9f713fe04744fc82df13fa00c44fc82d304f227fc224836b00fa1e3416f8d5513fa30fc602826b023a17cc63d89f7030a0c4c18e850b15223414428858909fa13fc01189ff0b0e27e41698185023a09e4224836b063a161428582a105360a5c07589f913fe09e422482d306d601f418e836d115e026c0d740eb81d603ec1b782e3115e01042a08215044619b4255828881d727e416f89fd1aaa27fc08e85f304f230fc2c48a0105362fc40b28d0518f6301413582a1159e248c3ec835f0b4e074c358868510a21a842d289e704f60a5c22482d306d601f42c38585141611a40758035013606ba075c9ff0b1227e413c844906d6061407582a113ee0614103860910f903ae34f8223130a12f4255819b1bae365415689d30d1e100413f8413103a2a1c6f2856b082e013a011ca01014a278410382030a821d7c0e1803500462fc46ca816502be169c06589150a8a227c0d3821301d5069e10f80870b2e18fc4f885af0ca202d46eb8a3f1bca0c9407c8d6b18a621220cdc98d13e1064e4fc89fb0b8235545928553140227f468d8c3f1a0a27dc63d8165104a09ec5418685055a1b24200827f0826207454389d300ea365443287370e8a074a0bac31313fe27e418e850b152209e42c2844905360c643c4803f14e612d454987310c7e156c24b80810f4e1d7c26981ef0bb1047618989f9063a142c548844904f227cc14d87890ece02041018a9281b727e43d589ff0e7a081c43a89c713de17bc3f483cf023a17bc4fc89ef089227fc18e87ab0e8a1cf423b8c53187e081c0be86bf18f6036c4fc850b088606a206dc20f01b609e44fc8063035a2a9a06dc8b30f5e0a1452c80db14fe064c018809b02e9064e5b689c710ea1fa41e789f9063a27bc4c585ef122e1fa431d87ab022a1afc4fc84490a161d14629873d187e081c04d8175035a035c5f88b7d0c3226c459589df07261a2206dcd551a0a279c4e388750fd20f3c2f787ab13160454298819710a2227c3a5874d0ee6375c2de85a5142209ec3588685055a064c682819713de27e4428889f138e21d43f483cf0bde1eac4c581150a62279c2d28a1104f61afc48b89ff0e7a081c3b98dd70b7a00c41b580b30bc62bdc21487bf0d5e036c48c85108327346417f86631b2a034208ec9f30df60a6c0a88a73023a2a3c379417593f20bf426487170632038e3af85d881a319e44f2868505561fe43468de50daa0f5c22940b3832e35ac3b989f913fe142c43a831d02fa31ec35f874518a61d3410389ef04f211dc61f8d0510a2227c3d58d551bae16f40188a9100c6178c3d7830314b20d7c02283e30d0a0ab407189ef1ad627e443a89ff063a142c54880310d7e05f43a6820704f2271c0ba88651316069448b87e908ca112457b800509d222d4357892b0a2210641f48a6706261a7c0628ac500ba13a4043809515720344059880481c701d4071898d08920dac2e2808f010e064c58a80a50d1e15a420088c904fe0b8420984730c71038e6eb8d950626) (q (ReplayFast.packedGroup 6 0x79a0c4cd6b0f0606220a6cd31102a05320fac31f0ef1075e04682df07862a4a0a6cd31102613c2049c093169104ee21287f507c504de4f9817f02dd03a63ec807a819f27c435f832d02761642056c9f70d7e1d044fb87a5049102662f787ab05f901ee6b58d19156e118c21280ac805727c44fd802b13fa27fc2c48007134627dc50e855514d6238a02dc9a313ee1eac4f68280809b3014146404981d227c2015c27900561eb44f8402b800e268c4fb82f9143a01240628b6d03be0cbc15089fb131627fc1758c7b04f216cc4f78d1913e22df42f787ab14d615543b588e3088a16142c38a6d085e00ac09b839913fe143402d80390aee01343c984bb080e0f1202dc9ff0a1a00f46ca8d570732016c069803f019e22944338d031726100c2038735029a075c1df89e903ed016e46c826d034500ae05f80c1073227fc28688210ba60264280802b0ab201340df8867059a034c54f878c809b00e40268629123a016c23e402b8732208439c89390c5a00e4015804d028e0bc4314807b05aa07d443f404993f6001c4c589ff134627dc17c8a1d05d609e44f789f10bde1eac535855504ae238c2228399110a0d943f2827f13da06d40c2849f05260714024877b0ee21ba42b4850d0e7224e41a580990066174a17cc58913fd0bae175858913fd0bae4f989a313ee1afc11989f085232fc42d3419598a606520f6c7af03d9085e4fe83a307a5047e356811e83db29642dd8c7a82c327ec18a8160828b27cc14d814512d1079e12f821e831f082410b860282270a8414884708217096c43040ad868e02b206dc6c901b502b636480ac81b721b40cb40ad9116065a048c98b0bd6040c07f8101012227fc01e89f30d820bac01e89f30d8216342aa833d13ee1ddc19b4091812216244ff40919b2a036c08981111656042c05e827908ee30fc602826b131617ac0818d0513de21444ff858d13ee31ec2aa865516621eac36682c50192314c49187050cde026c6b587d9031e227c09185f30dc21b743cb800516da2fc426481ed1a32059453f8a5d104a2164421840513a60b2c68c898b180a09e461f8d0516fa0244211890710621f841e88d311ae6079c4dd843d083e20740cb40898112212c0564197862e065c20041d783ae27ba076c0ed13f903ce07989ee83d707ac4f942eb950a0e2a173c7a713fd0b8e5248a0085af168426441cf800e073a167c7a9098d026604c89ee827f27dc09f8a00855315bc47c8a008503268c2ef427f93462a52034c33300d109ce4d182ea84bb084423d425793461414500423393461f4450041df9346247c50041c1946e0e720d9c857108505e6521839c81b727fc06d858d13ed036e4ff85890bd6262c36687ab02f214c46828c0504f230fc005826b0202040c07f8a5312461a7423b82fd18a619544ff80c913de35ac04d80db1a321aac091817d00c6178c63d866f0f5e10a405e87d90dc21b6436f86dd14b221642648a5d15ae209453f8a851422198c6ca84050fc2274c6b982cb1376107c200827f061e20743468dd713ae07443ea412393f227cc3b382a8821f262c4db40db820627fc4c589ef01da0472064c5eb13161b343d58179020627fc4f78307137e1fa404f83cf019203b408e40c990061d1a04fc9ff0caa245c3d586cd07ce036c49340858892023417c401d860e008400e849d006227ec4df87e9079e245c0e58123000e055c12e8021003a127401889fb0bca0c7448b89bf060e021406b84490042007424e803113f61794087831d0a16245c4df83070396081c140809f01920b9c17182d305ae1e341fb8681066a22ba042c69f12ce15a40ad8419010a272c0d3821104a21eac4f6875a82471efc09181b3040e056a091c3070fd226fc1e789170396001c3df869f040e048a0dec3790756094c10889ec8367055c003825d063a259c042851082470a0417140c993f6230c0dc83070fd226fc1e782c5122e180c07a82090c6a1efc4fd89170fd2043c2f285db02460d9430389810465027e183815a810b27f400386fb006227ec167850b029e26fc2ba808503be27f4167850b000e1bec042803113f6053c06489bf0aea081c1a881ef034e1a7c2b48419014e08441a0850b013e06f400386fb006227ec285814f013e26fc0ab825d039614b4294851f05c6081c1a881ef04ae1a7c188856904e606cc05389f102ee19542f589170c5e129c42f81c1087e1a220dec3110a0206f21a0c9f1122e27b42f58a2d0ec9077e305860302b60b8c13886f105a615040e1896b13e219443cc891703bd0b8e2858007029e26fc305860302b609c437882d30a82070c4b5863513e10b3e4df800709160b3c2b4869f040e0b8a042c7e913f6053c04242498d4e26a43708248867730fc2a14339819626d41ba43378dba1c12091c1231206138202fcc050b62017a18bc30f04fd09e613c89ee861f065c20940db81b62802059c0b314010c360228a0081db03b4500405780ae2802002c005140106860d08a008007000c500409d813a28020a5c14b14010c2e1a18a00826304c450040f581ea2802143c28714010c264e48a00860b2784500400980122802181c8cd14010c061db8a0085ff0c3c50042ef87522802175c78f14010b961f98a0085c7151c50042d993b22802167c54914010b1e44b8a0085030a0450042c5861a2802156c4af1401) (ReplayFast.packedGroup 6 0x2cc171430381660c0a1a5c0b310910d0e05987f8849b02cc1268a00868302cc3bf430181660c0219ec0b30c890cde0598772866b02cc1d5433381661bd217fc0b305fd0bbe05982ee865f02cc47140f9816603e2139c0b304e50b9605982e485b302cc16c42c781660b1a14cc0b305310b1605982c4855b02cc156432d81660de212ec0b304b90c96059829c848702cc121431f81661df214ac0b30529039e05980e714010c5e05981b8816b02cc05a4315816608ca189c0b3169509be059826e84cf02cc13341df8166077a12cc0b304b1094e0598252862302cc12742f98166184217bc0b30be90af6059899e855702cc2a7424b8166092a117c0b3045d08960598224812f02cc04b421581660852151c0b304210a2e059896a841302cc104420581660812101c0b3040507e605981f8851302cc1a84271816607ba130c0b3137d076605981d884ab02cc0ea41d181660742109c0b313ad07b6059860283d702cc0d341cd816628720d2c179034906ee40e80bb12dd069605d89d282eb30fc629847703d9056658886d309ca065a092c1bb084903fe4f9870110a605fc31440fb81fe041c32d83ea81d727cc37c81ea81c329a439180f681ab10f440e40bb8d0a1cac4fe40b38b1227fa038c0c50f3901a66bf8d810ffa0554467801914121a3c0cb881d150e3794022c47f0ae60562011c98b00ae0764011402f8f1a03541984023817627fc19489ef0b0a05f435f800104ea27e403483130892142c274809b039a00bc14b81670b0e008c4fc855b00e222744b68dd6804701f40d78035115e2b441a7802315a500be05d8c3f0be605f463d8103020e03e44ff8031180a09d44f786bf000208444fc8063032a0734017820702ea0a440e98d0511ee032c3ec89b5113e0c4c4c585e715e206a46aa81f713e2190c1c88d050b4a28444ff89ef006205f435f87ab0bc60684224836b065201a44c58af70d5e026438b8a3b008a069450040459b2a08cc0d48a93014a35540438a471136106409280b313d228042b4818702ee27c425485e3008a375c5788685118100be4f7809b06260ca403484e913f2142c2248ab10c021824145807d05420ad40d780a5042600d4457802f004613fc138402f869e00ba02bc9ff006205f4002805680eb11940be833d0f2e1afc32c86ff03aa27fc194859103de069c004864300621eac68d81b315de09ec070846502fa0cf43cb81d513fe196419486bf0b2207bc0d3800900621eac03a884509aa0b644b588e50d320a8c0ee8a2b07b6260c4bb82fd0e1617c44a1866706a501d64ff850b03aa0ca435f817d0b22081c4f7898d03ea08cc63d8d0500d20c4c43281d7152602943f08d55010e1a1403a8679024a0b2c07581cb1bae02cc53084990cee03ea070c9f9108a23ac26a82d912d623943e582a303ba0f6c32082fd01c21cba0a0c15113fe14344f7829b02fa1eac35f81410f561afc000824f0dc21b9417e82950bd227b404b876882831d7c0d7803280270054009829b0a2a00fc3af89910e421c5c4dc40dd81fe041c17c40b784a22b3403e402d803200b202cc9fb13e61a0c03981c708ca06c40be8c7b180a018c43585f3052223dc3fd87d904321ec40fa80dd1a362cd435f8233187e074c0d98aef04f611dc629831d0b0a161c5b687ab0bc617045f889ef089228d404a8b7d016e02540e38d1b15de1afc11987ab13f6142c4f7805907ea0f741f28d6b080a35fc0a089fb05ee37941198d1b131a075c6aa81791ae60aac16587f9057a19dc4328845054609820a0cb3b02ce03340b0405993f601642308367037e09541b7814101422b2a05bcb930ce61f14342830f01e200ec57881bf035205040ac8d550ad2379433c8075030e0b2c3fc89bb057a365405b8677051235aa187c9fb08ca06c4285831d13de10ec21a81671b2a075c4e98d55059627943fc82631bca1dcc17b8a2309be16720b0ca930a6a00b6016816085f3025c02b41f582fa0d442fa82530aaa19444b541cd8f5627c2034c9f90a162a42019c0690066285a09cc1391169017602e89f913de020418389ff0916122424385d30dae070c01889fb04ea025c23c405d93fe27bc2858007010228a44df82f9061e07d410381ef012e029c00080d7039a15a40c5869f00b907d6187808f137e0c9455f89f080bb0f340fa805c861f27fc4f786fb006227ec04f89f085f327bc37d89ff0062023c4f882f193f609d44df826d013e025c56142eb93e20b3618389bf0832122c2e681ad0ad209d44ff82cd0a56027c0c381b4859b06b413a80c9030e06d2146c29b09661f3439380e284db230c32880f4830726fc18389130ee627bc4ff89f30536054428680a90b7e079c040849d0c5a06143af81830002298c4f84183937e0c1c48989ef0ee627cc054808113fe14340a884c10ece0a6c0f385bf0c5a060c4fc875f000209b440180970b5e27c2136c77313fe27cc28689bf060e244c0a884c113de02a4040829b03ce16fc3b389f9093a0a34166883704d90b3642a87e9131627c43d583cf0af50a362b689f08503021c054427f86d601f213cc84d0d7e2752136c8ad13e1098e6eb868d0daa207c0cb40559ad601544128d7313ca098c4dd841b0cc5015661f802900a905962f9816484af35ac55e87bc8493275c0c341f786be0f8a054c1510536280c05441e7810e)))) (q (q (ReplayFast.packedGroup 6 0x375c08c802513160d4c0304119828200144fe80bd1aaa341435880d100462192012c1411bae27f42328d5513fe0ca468d81790176274c131868f13ca065c331881d1a062a1c6f28523047a0c8c012802c813b050435f85e3085227f46aa89ff01320bf468d84a102f2379405d89d30596056436489e5032e219440e8a871bae074419b82130c4e35ac3e78d730d3629da048c16113ee0274144876901220a8c0d689ed13e1027608d89fd13e602bc0158399000a27bc0b089f713fe27cc2868091035a0a8c0e8848b023627f4222828906120ca404e895713e227b4356824b05261dac2af81190c3a17340e28a310a5a047c29f89fc823f047c0a381af148a1e341ab411f93de27cc4be8051077e0df43a7818d0d860b1c10d84650e4902be05789ee812305844fb82a513de046c4fe844502c227fc2b4811f13e60e640488739005606242c38585011a0f4c1ef804703d207f4274814f02ae087c0bb829709d5047e2b489ff000a27bc4fe873b00560ca44fb82870a1a1114144839913ba0244232883d0a7e031405f8a4500721d7c0a382930345046e08d81a7032605844fb89ff05120c2408f81850d7e289c27d89ef13e60a6c0a8889b01fa05ba08fc11b02c206944f8411b832614b40c3816113ee27fc1448309040a07643b082310be2046c0ec816113ee061c1028761032614b435689d113e1046e2fb811f124e046c14541a782c227dc4ff82890612074423c419393de026c0b089f7032627c407c81a593ee0a2417b8555066a0a8c34540f993ee0a24102855501f1064e4ff86bf13de27cc28681850ce208a42e9418993f610744f8418782c227dc0c3820501f227dc14489f10aa9061e0b089f713fe0a2418482f908f2226c2458137037a27c209bc9ef000e27cc140813682c316344ff41419b2a00164ff8005126504be4f7809b0935011600c8044822729fc0d2410d8612122c23f82ab05de17b4223410b93f614741bb40cf8ba606bc19382e8815727bc4f9829b0a1a278a048c9ef13ee00144f8832906b603141294047808e27ba044c151128d00f6202810d031100164ff803d000900364f7800d001e004436b807313e101f64f78151053629cc0f38207156101ae4f986bf0296035200dc8dd13dd00164f8809113f6022461f801b180a09ac5f8822d13e617cc487806b02fa31ec4da80cb0fb21afc0b286a104aa01f406a8004812301ac4f9817d0156095400d89f1019e0f1c09f809105b22a1414587c881ab27cc2f98c3f18f60a440e940ab815627fa013c1c1004e19dc20f867b01aa065a044c08900d701ac4f840fb85961ecc0ac406b93de27f42b2808d078227bc4ff803d13e61afc4c6865903be27f422287ab0aca023416a80c3073201ac3d5865913fe00f44f986bf040e249a076c7ab0161030e4f7878d0186081c51e40b1840e07fc3b4401b93fe00f44f980b113f600c44fe80fb05ba27bc4ff89f1007a27cc05889fb006227f42b2808d003613a4076886681f727bc4fe8445086e1bda058c9ef016227fa077c9ef104a31ec61f8a830d620e0453f8b1f16da1862076c9ef0cb2001c05489f3029e1a7c10f82070225006e4f789ff016227bc4ff801b002e12744fd803113fa14fc023c04707ed03363218843019a16d206ec1e110b203360188d56816f27bc63d8c3f073a2a0c53f8aed15ca258c5b68618814b27bc14b81e5025e042a00fc01f00360b6c35b409193de27fc15680b1012102860a4848906c501f6144833501f623fc19e407593de150429d808111e206ba034c2c30c8616d405d405793de026c6ca86bf00d226ec6b981c11aaa0d6c29f80c10a8227c437e87ab02cd008e0598022801302cc02b4005816627fc01886bf02fa07542c88009034e07bc03a898b01322a1423a800511da08440ee4073816627bc04d814080c302cc076405981660372016c0b303ea1afc11987ab13f600c40be89ef08920c740d88631013615040d785d30d060b9c039858700b201f4016814902ce03344378160805b0c1403082a1053a084405b825f005a13a2030c9fb0c62026c0d781490a8211940d88585063a21bc01680ef014a02842ad82b9113a0aec030836081df1cb404d865280fb05f463d89fb0062301403188f70d7e08cc61f833903ea065468d8b6d041e22cc3ec8b350be618c418e89ef01360b9c14881d303662bbc13d805917e21a0c039850b036211dc62987ab0b822e4c03e843b02ce36545be81d70ce635543e289e50d0a0c3c4e985730596225203ec1c702fa31ec031820f03ea22cc3ec8d1b0d7e08cc61f8195166a301447b83390f56178c2f989fb13de112418280f100762c5427481a904a201f42ba857314c215a43028de51bae061c1088193049e17ec0778819102e21ca1b4c0b303e90176059805c86cf02cc17842eb81660baa166c0b3059909b6059826c830702cc0c14249816609221aec0b3030d0076059801c813f02cc04f41bd816606f21aac0b3060d063e059818e86a702cc13a40c981660322068c0b301a106b605981ac86a302cc3fc430d81660c320d0c0b30341000e059800281fb02cc07e409d81660272152c0b30549029e05980a6823302cc4fb8119140104fe059813e829702cc0a5430b81660c2a098c0b3026103d605980f4850f02cc143430981660c221a7c0b306090d36059838685c7) (q (ReplayFast.packedGroup 6 0x27fa004c9f10d7e0c540a08007180a27fc07589fd0b1a018c47b8c7b1aaa27c43d586bf0bc60ca461f80cb136a1f6400481070546076423280131ad600b400482a3187e001c4ff80eb13fa16340318c7b002a0654184828908f100560a089f1000e1eac35f85e301d627f408880bd002635ac232800903b20a8c4ff858d18f6018c60288f7187e032c3ec89b51aaa0ca435081e1004603ac4fe80090546041c6aa89f113fe0c3400a8309051211e2011cd731376008c4ff8309051211e2011c0150c8616d43de89d30596008a016c11b02320654321830d0d4216d46b9813b013a02ec38789d3017a0b2c4dd8022802b27bc04d8c3f002a001c4ff858d18f617cc4f88c0503a60354006850d0ebe01cc2e9805880471eac4ff815904c63794109831f12a605b2009c14108ca03ac4fe800903b20a8c08181070212001c4ff858d18f6018c60288f7187e032c3ec89f116da355435f85f30f560ca41aa8131066e1f9c18f8dd70412080c00987dd0c5e22f41e788b51a360ce448283db05fa19942508b7d0dfe37942d8805f07a22834132898302760c041a381d30d920c34007401393de03ac4fe8009054607641aa831f0412106400389f1026211944ff858d18f6018c60288f7187e032c3ec89b5002a35543d586bf0bc60ca4009811b0232030451c80c50f1a24940ca86430a821bfc0a4827f04421a842da808f0276027438a870f0afe1e6a007c1bb032d00264f7814101d627f400783371bae16f4130800713fe163463d8063180a23dc61f80cb0fb226d400a8d550d7e27c43d58143064a0da400483330542314c0ca852d1316026c08081c30bd21a840168d1b035e150417e89f91a0609940a4886f0dc217ec41281f7052203540a68277068e198c068400f93de005407589fd13e2001c4ff809b001e0034286875f0ba617342968008801f05046b5800713fe03ac4fe858d18f6018c60288f7187e032c3ec89b51aaa1afc2f989f10f562fc41488165122a1a8401181c7001e27b437f866f0f2e012c68d8b3504ca04940a1800900d606d4186852d130626242f480bb1ae600b42b182fd13a626ec4fc86d905960564131880d042607443e74023800a03ac4fe89f100aa008c68d4055828227bc002800713fe03ac4fe858d18f6018c60288f7187e032c3ec89b50d7e2fc40b286a11aaa35ac4f887ab0bc600543c68013022202f40f0809b035e070c04b832904ca1ef44e982cb00aa340c224834f06d20af406a8dd704c62bbc02b405593de05044f880070f561afc2f180eb13fa00543c68013022202f46b58c3f13fe16345f8816518f6018c60288f701961f646aa82650f7a26d435081e113a60b2c04d81af0386050461f800713fe16345f88165180a0a440318c7b0be627c43d5814306d206d462982e500aa098a025c00701d627c44c58060802b05040038c0513fe03ac4fe858d00c623dc63d8d5513e21eac35f85e30be60ca40008015090e016c61f8073019626d45f88291122a1f640b286a1026a05044f7800713fe03ac4fe858d18f6018c60288f713e2000402d8c3f01961f644da86bf002a01cc5f881650d42121c6aa87ab0bc60ca413085bd066e375c232863100fe0bcc4fc8d0303420d7c0fb8d1b02860c940de8009068e209419982a101aa14b40e081010caa012c06885fb01da198c5498087029904d66b584650c620bcc11c8d0303420b844f3835f1a360c941b48009024a118c6298a8d13a6015438582cb02b2098c36c86df101a084c0e8893080b71eac139822f0caa016a075c9ff0a7e27bc075878d13de00144ee89fe81d700144f786bf13e21eac4ff80eb13e21eac17140eb811a080451e816713b901f610b89ee800f27fc4f7809b000e27cc2c6807d144227da03ec9ef000a239c06089dc800f001c4ff403180fa27ba003c9ef000e051c4fe83290656255c03e89ef065205ec0a389fd0062143406b832b02c203aa03ec07d14e6098404a813482c30fdc123848705d1051e00380ae825304a44f7414384e20e9209ac20708ba150208cc9ff006230140be811b01aa051c4f88b7d00e600544f789ff16da1afc63d8c3f08ee30146298a7f01aa166c286800d00ea1d7c3ba85d30e1e09142e640139aaa02446028c3f04d6248c0be8c7b0fb204d410c8063032a1a84009835f027617cc4ff811903a603540a3850d001a01cc2e9818100b104660a086bf0bc635540be89ff06521ac405d89d3059604640d08d1b004a1c3c232809c80b319d460282910d7e16045b689ff13de12240c081430eea16c45be402582821ac42d284290a6202f433189e5004e098c19b8d6a802735540488c05187e09ac491817d18f61f6409a821900c6065435089ff0652340c4f8802513de1afc4ff807303c60054244820105ce14b4009402581aa190c2da813b004a35540be811900b20c3208cc141004a05f44ff83290176274c1658465013a04640848008804b050435f85e3085217046aa817d13fe0ca44c58d1b02f2119404e80bb13a60b2c08c82e50049020e1948dd70d1e065c2e4881d0c3a020a0a3c09b13dd047e2c689fe82331c3c2988715105a1c4435f85e3085227f408c8005028227f405e84291aaa0cdc3138d6b0f7a274c08f89fd0426074418b87cf0db219bc32a8259063e08540fc82250afe160a08fcd050b4a008c43280268233) (ReplayFast.packedGroup 6 0x27b40f988770b5d00de00a80070f5617bc0a188c3008a06d2019c9ef0006004c00a80371bae37940208d5513fa163463d809b1a0a048c02989ef002a004c0a08003008200dc04d81231a0a142c13c8dd71bca35542c68c7b063a112418c86a50ebe038c2e3820f043a010c2cb86f9006627343d280cb05620654074403393de00343528151063200fc14d850b063a112437c8979006601d2029cbf1045a057c10e80cb05621f64029819506d227c2029c0030012001c0a08d6b04ca01ec412813b08c637c46f9834713a625d427b885d02b1010e00689ef053629cc0438201056900de00a89ef04f2000c23b8013000e0054029804113fa0c4c62982c10b1a066c63d87d90da209244c58de513e217bc02c89ef13e2014c04d8037002a001c4f8804113fa09241a9804305ca05c2021c007002a000c4f7804113fa084c0e889f106a6015401f8515053617bc02982491316026c0a280ff0d52211c0da8ad70386208c0d7815105f624f410d84ff0af900de09189ef002a1a9402089fd007e1454124858d01360c741728043040e016c000875f006d016e00389ef0bde262c18881b50dc2070c38686af0662213a02cc9f317e20b9408a815f16da065402b8d0506a6211c2fd40578012000c23b801313de05044fe8d5504ca04ec5f8858d18f635ac412895d13a60b2c0ac842114fe2df430c8b9517261f7409986870a622bc43d9403793de00fc14d84490bb2171c01b4055802a001c4f783b30486070c4618145048d014e00a87ab13e1010e00a8043053221c2025c9ef001a0c740294041802a001c00189ef001a010435f8449073227c42c687ab0bde0c744c5804b00aa1f9402b82a102ce1934442820706ca014a02bc00d13de023404d82b5040228f202ac01513de003402589f10f56010435f858d011a026c18882a1056a080451e4053803606a2025c015000e27c43d580410d7e16342f7800105a20c441508045002a001c4f7800d0b1a11244f88143011a27b40da80b11186014c0d44045800e00544c586bf0d5206dc14a4041801a02bc4f9403180262a6410e80f701961f642c68c7a805b27bc1cc808d0892174c24a83d50af900ae00a800713e217bc3d280910d5a05a40734023800e000c3f187ff077900564fb858d13fd004e61f800d800600aa004c0031a31001e4fd800393fe000c2c689f6800727bc00389ff001227cc00680030136174a001c9ef028200244f98013015e27f401183371bae047c63d8007180a30fc13580150512248c3ec800b056e2df441381950d42314c1038a7313fe00346aa847717e600c468d800304ca165c016813b1bca0d1c3648197103a2db454382d70225008e4f78023002600244f9811f002a081c539800713fe003414d89f10f5600c4001804113de119405f89f305361614194807f05da042c3af884f02c6034c2e28241046e0fe42c3840d02d5010654981bf01a601d40558163000207cc0c28909012d008e4f7811f002a081c00389ff001227cc009800d02a20a6c2c283290b0e008c232809b0062000c02089ef0282004c61f811f002a0a24629800713fe00244f980af13fa081c5398023008a03845be40458f5e31ec0ca809b1ad63014005826b12461f6415b800d1aaa346c3d88003005a379459a8265024a011425c82390dae01d40a28117157a095c68189d3104a03ea022c02d1bca165c68d8dd7028202bc6aa89fd04ca04ec1a386c9032e207454389d304ae118c03a86311a05010625a822700fe0bb40858a1b0dae1d7c427840d018e08d41fc403193de004c04d800913e6081c53981eb04e2001c4ff80af13fa00340a8829b023a27c43d583530bde211c3b082fd01720a9c0c085c9008206ac067855d160d00b64f7809b008a123c0df8247019d008e0a089ef000e27fc2c3811f18f6004c6028c3f04d6005414489230fb2314c00489f3040e29cc13880af1aaa27f42c2847717e627c413085bd066e375c01185690ab6029c06485b71a360ce40ca826502762db41a380030b2e2df40a0800513de375c0038c0505ae29fc0bc80bb01a2274c0418b3b1a061ccc3318381163d008e4f7800913e6004c05789fd066e27fc2c3811f002a081c53981510536161428682270772060c0b787ed0b7e02241bf875f09fa024c0518a5b04190056011800513de050400389f10012004c00a855518f627fc4f980af13fa00346aa8c05187e002c135815105362fcc3d583290ad2226c1ae83b304c2076407c8259051635ac3b08c531246071c53586a908f200c4232809b1676169c3ec81af033e05b42cb8d030b6e05d415b87b10472379425c8dd70695008e4f789f10012004c00a855513e602bc4fe815105361eac4ff81e7004627bc009800913e602a4040829b02a2079c05789fd13e227fc016800513de1194009800913e602a4040829b02a2079c00389ff001a27c43d58329038e29ac36586a9035e091c105819f05e60ba4072870b037e07cc055402d84b227b415e800102e61b5a011c76b027e05bc12c82bc802b27bc2aa89f3015e27f40a8829b0f5627fc062876b027e058c12c80d311362812009c9ef13fe00244f9850d0b0a0a6c0a88013039a268c4f8855506820cbc32687530529004e4fe807d088a02342b280130f1a12241008181045615dc2e6825b09d2161c21a851d00cd004e4f7800513ba))) (q (q (ReplayFast.packedGroup 6 0x2bc6aa8df11be613dc4ba8155003616cc5f9822d043a16e400e8d0307761aac0f0834712e613d4602871d121e032c3ec80250b4e00a200bc9ef13e605442c28587093a05fc12f80950252103c036812b002d00ae4f8801b004500960138003028200246aa800f1be237cc27b897502aa00746818d6b04d235cc4dd8a1f04c5008e003802702fa0d4c00a8037005500764ff800f003d006e4ff800f13f2007a007c17d13fe27c40098003000e27bc0138141001a0054004800f13160d543f48dd70036355463d8c0504d6008c03182b1003a032c3ec826502760d1c2de8261122e17bc3d589550f5a0f3c31d809113f2341452a89df089220943988a83007e034406a86628047004c006814113de000c0038009002a009c0078c0504d6007400d8d5518f616f46eb81c9004604b44f88b7d0bba245c2f787ab14d2314c0cd82b10fb209945b6813b0f2a0d1c577839d00d2274c06883950fd2262c3d682790c76341451d81210049008e0138007000627bc00a802307c2019412f81c9001e27c448b85ef0f56262c04880c914d61eb402489f904ba09e410387868047097c04a8017847627ba007c9f10046003c6f280d7002e27e41e48191025d003e011800f13e2005e0018015000e009c1a9809f012e245c1aa87e904c20d9c07a81ed113204e2007c01300060024013800702820074682882513f200cc5f8822d043a008c1aa87e90036355463d85bd04c2375c00b815f01960ac43ec826503ee0d1c4f883cf14aa28bc541800e802f009c0048141001a000c23b8015002e0074682882510a200cc5f88023003635542de82611bae27c45be81bd0062314c350826503ee0d1c0218ae7162a036c4e980b70175010e0138141001211dc0098c5316fa26c400d8d5518f616f46eb8a8301a2198c53f8b6d0c3100ce013800d13de0d54130829b02a214340bf8033004e0054003817f0a1a010c16689f08087000c00a8027001a27bc01180a9011e0d9c4f8403393f2112418e85d9007e03f415f4023800e00344f78027002a27cc37d850d02fe27e4175813700ba02a200ec9ef002a001c013809b0046035c0218013000e009c001801518f600cc0ca804113e22df448b85ef0f5600740a18b6d024e1fa41aa898b013e2e545c9863b022a0a2c0ce8680808727cc09186d70a1a05fc4f88487059a04da020c01318f606545f8815e8067009c00a8261037a27c2011c013001a009c4f78015000e026c63d8261180a00cc03185f30d7e0654014804502960c2414480ad059e01dc3d28041071e01c4086815101fa063c0ad87910fda16fc14689f113f227b41c680228067009c00689ef002600546028c7b04c227cc5f9829b02a2018c0ca830905120cb407e815b091616fc1c185a7005100762928a68803727fc4f88007003a006c2f7402b8d7e0c9200ec00301421eb44fc401b801a000c4f78015004e001c48b80af13e611140158043063a142c019801b0c26203c0298085003a07f2029c9f10d7e1eac2f7810e808700ac4fc8033801a000c00a8007004e1fa41ac8981015e27cc01987a1016627ec46181b904ea2a844c38307137e245c17886f5055e04e2019c00d000e005401380af13e6230c1a980970ed100ae0068007002a009c05789f30066003400a89ef151202bc4f98445063a142c16f802b002a001c01380030d7e245c13087e906aa262c1e785d0806709b44fc402b802a27bc01382df063a19543288565011a111400e802b00361782015c015004e03d40034027800a004c0018477001a00240a089ef0056314c160803313fa023422289ff1aae0e6435d846716fa2a6410e892300a631ec3ec86d10b0a01f42b280af099a0f7c4d683d900862fc40138d0315fe101c1ff846301de274c2b882cb00aa011c0f4808b09d2055c0a78177095a098a02ac9ef001a000c00a800713fa11141cc808d099a27e44ff803313e202bc4f988c300a622143d585ef0d7e050c1a240538b1a27fa022cbf10b4d010e00289ef006627f4046844513fe0e6419086ba805700144f789fd13fe00cc35d82c90055010600a8289135100ae00a8289005500ce00a80330d7e00344fe80af13e500ce00a89f10f5627bc006801502ce27f4046807d0185003e364800e804f004c5f880f7032a163463d401f8006003400a800713de002423b8013028209e404d80330902007c3af89f30b1a27c43d58b6d008227f46aa8c7b031630141358063056217cc14887fb06762fc40b2826502760f5c6b58b7d131602641b4823f0692314c06a815507121dd40cc867301be274c1658026803f27c44f78015000e007c02089fd0b1a00cc240809b02ba1b5c1e4831d0f1a04bc56985f1038609e43d5814305fd007e4f7800d002a007c18e8033090205743c6812f15a617c401a809b0dae161c191850b04f216142c68449051e0cfc29089f1097a088c3d58207126a18241a485ce803f00544f7831d006612040ae878d025e2b4c2f8803501361b5c2c383230b0a15cc224801f13e21eac02189ef002a001c2c680330902026c0ae86d707920c743c6812f15a617c40e18279008227f43d5814305fd010e49a80f1115e0d2457487ef081201bc027851a8067001c02089fd00660d4c4f88007002a27bc00682790b1a026c18e87ab062200dc4f981450df600fc36b8099105202ac243807f03f6) (ReplayFast.packedGroup 5 0x344f7851300320bd46f2801d0612028c1ea802b08b60fbc0128249085e27c462982c10b1a066c63d87d90da2074419b84870022000404d84cb12ca00c439f802f0c9a27e4682831906620a8409e802d008203645b68057039603ca01bc57d0c8e27e425c8031118600a4121810504b100d612489f1006a00a44fc801e806b009c00789ef0032001419b83ad090e161c2c289f3093a268409480950a3e168a014c015000e003c0e8873f005e230c4978028806735cc4e989bb05960d0a018c00d13de27cc140849c805f00540038027002e003c461844d0f9d00ae001801308ee27bc0a08009002a001c0138017001e00641248b7d13e200741848c53058216340cd8c7b0fb21b4410a81f9066e35ac0e8800102a6053c0a887c313e62fc4020873f01ba19343c8879716da1f6c14181cf15de03341a686631a0a230c3e78029927e09ba012c00f002e00344f780050b0e161425b850309621294027853905660a5c052824d03ce06fa00ec027001e074423c4005804e003c0e8857508f2005400389ef001a006400080d7040e025c00d89f1118627e419880050076034c0178a92800b27bc00283ad090e1124169831b07da299a00dc9ef001a27cc539849c803327bc0078017004e00541fb81c30032298400d82a8803327bc0078027002a0fdc4f8804701ae1e3404d818b0dae1bb42c682490626006400a8007004e00344f7800f0386081c04b807906a606fc4fc869f006a148200cc2990031006e0f5825880331cfc00a8027002e003c4f7800700060b140e8824903860a6418580b50c9a06d410a83b30f221e5c1338695129a24fc4a887cf13f2112456988af110a0e9a00bc00f0426009a007c00f003627c4011400f93de27fc04d89f302a21434536800f01ae05fc36b83bf090e01fc0ed81370ab6005a007c013005631ec5f98c0500620064019800d0012004c0a08003000e00540138dd7003616cc0158c7b003a340c5f9822d043a16e41dd86ab001e27fc602803107fe0d1c00c89f3015e355457f802506120a243d282ab005230145f985a680531b1401487430e6a095c4e981ad01b602441818de50392226c1da403380c60652018c013045a087463d87d90196169c36240198026001c0068003001205044f7800f1ad600744f980af1aaa09a46b989ff14da161c00d85b3005631ec6818bf3045a08742dc83bb0d5614340a8829b004a161404d8dd715fe0ffc03d8463068e37944e9847f091e098c36b89bb00fe1ff40f8829f0032124a015c58d13fd00964ff8df11be613b427984f50056005c01289a318f50096004800d0282004c00380271bae003c6b5802b13e6)) (q (ReplayFast.packedGroup 4 0x1bb436b848700fd000600189ef002a001c4f8801313e614340a8829b0002014401c81850aba0262001c9f1002627cc0a88017000a00040078027000e005400189ef0bde27cc4c5824914d61d8442389ed036a026451d85d5054e14640d581f30b29004e002800b804627c2004c477002600240018141004e001c00a8c0504d6032c62987af050a2bfc2d9800b1a061a7435583ff1ad61734296858d18f6065413484631ae6274c1658351137627c451d8154802f001c0138353000900464f789f3091e1b5a002c027001e27e419b801e8003003c0138015000e11dc009800313de026c2c680d718f61bb400c80010022121c1d68337000a005c1038289012e01e400d89f118a6066c46182c10fb227e468283190da21124285812f05a6012c020827d1bca072c5b68056802f003c00a80270032000419b801d006a27bc0078007002a005c0138019003a026c00081d1075a121c06b86ed13e200dc0078027002a27bc00c82f51bca0fbc1ea851313e2116c00e83090002161c2c28249004a00ac01685650ab63554017802913e605fc53a402f8006004c013800f13de11dc006800902820cdc6b58c53058216340cd8c7b0fb21b440f08b7d0b0e026c2c28d0502460c6452e8bf1008216d40778825007a00ca016c003002611dc013800f002a) (ReplayFast.packedGroup 2 0x27fc000800f004e0cdc00f89f90015000600689ef0002008404d89f3024602bc2868d55000627bc4f98001013611fc008844f00fd000e6f28003038e035c0a281810912003c0138007002a0cdc1a98249062606d402686cd0011000e4f780010136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480000000000000800010000000080000200880000000a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480000000000000800010000000080000200880000000a0000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480000000000000800010000000080000200880000000a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 87, 91, 101, 123, 156, 175, 231, 234, 250] 0x4000480000000000000800010000000080000200880000000a0000040000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)

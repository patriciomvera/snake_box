import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4294)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xf21642b819) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43683d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1101f7)) (.fork (leaf 0x10f1a5) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfa1b43284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c8e8)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b616c2984b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2bd)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1776e75cc)) (leaf 0x17a2d459895)) (.fork (leaf 0xbe16c2b81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16629451883) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x160eba296)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61742d853) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1101d9)) (.fork (leaf 0x2022043f861) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18bf102ae)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xd619431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a815) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1e62d459893)) (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x5a034)) (.fork (leaf 0x17a2c45682d) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1686c929a)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45a839)) (.fork (leaf 0xda1a432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1181df)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb6294)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1887092ac)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xce19431823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc31853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x16f6d729e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1656c3584)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b616c2581b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1722dc5a839)) (.fork (leaf 0xda19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021c437869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc558a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc576)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x2022043c841) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2b84f) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde19c31827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e42c839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x6704e)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1696cb594)) (leaf 0x1121b1)) (.fork (leaf 0xba16c2a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x10e1e9)) (.fork (leaf 0x1722844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x202384688a1)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3746688d)) (.fork (leaf 0x1e61d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 52 7 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5294)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a432849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15687c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe619c32863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1181f7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f86e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10f1c5)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x164ec2582)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b616c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x63e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1528f4)) (leaf 0x1722d452895)) (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2402803004003004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(finish h)⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb574)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043e841) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239462865)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c234466851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e43a839) (leaf 0x12a824))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x5d03a)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x168eca592)) (leaf 0x1e22c456831)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d239454869)) (.fork (leaf 0x1722644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3346284d)) (.fork (leaf 0xf61d439853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b866)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x104131) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x2022043f87d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15787e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x4f01e)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x165ec4586)) (leaf 0x1e22c457831)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1be17c2b84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10d1df)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c434831) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17a2d45683d)) (.fork (leaf 0xd219c32849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5388f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd578)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ec35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2b9)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234448851)) (.fork (leaf 0xf21d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc217c2781f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x72064)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14e8ec)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1021842c851) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61d439833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15deb4566)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f42e83d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2744681d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xd619c32863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d639471863)) (.fork (leaf 0x16a2744a893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16ced229c)) (leaf 0x16e2d459833)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238460881)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2298)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4781f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2bf)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x152874)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb296)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b61742d84b) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043f841) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x18c7112ae)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe619431843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0xe618c29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742681d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xee1a433847) (leaf 0x11a804))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x168eca29a)) (leaf 0x1622b448831)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1be17c2781f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1a228448889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15eeb656a)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61b435863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c619c32863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1762d459833)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744888d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1a433863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 49 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x165ec4298)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc54839)) (.fork (leaf 0xea19431825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe15c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c437851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd296)) (leaf 0x1622bc56891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x20220430841) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b7)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c31823) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc217c2b81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc33827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e86c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23746d89d)) (.fork (leaf 0x1962ac45883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa33462845)) (.fork (leaf 0xe21b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1101e9)) (.fork (leaf 0x1b22844c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1021842e821) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15e6b5568)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc21642a819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a432829) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1568fc)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xce19431843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x12681c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1762d459893)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3298)) (leaf 0x1822c457891)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1b432863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc296)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1b61742d81b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x118a2f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2844f897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2b3)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc217c2d81f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xde19c31847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e434839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1696cb29a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfa1742d855) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d44c839)) (.fork (leaf 0xea1a432825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b22644a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762b45582b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1021842e859) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21c434867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45788f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 52 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14b8e6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf61742d853) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x10e1d9)) (.fork (leaf 0x2022043f879) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1111a7) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x16a2cc51833)) (.fork (leaf 0xfa1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5602c)) (.fork (leaf 0x1622b45282d) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14d86a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742d855) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e45a899)) (.fork (leaf 0xea1b434865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1101df)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c32829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1622bc56831)) (.fork (leaf 0xf616c2984b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19631461883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1be2844f81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16bed029c)) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b42682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x184f022aa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x10218428821) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d6394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3344684d)) (.fork (leaf 0xf61dc39863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10d1f7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d86d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ed225ecb5b16be0f0a25dcb45197e2d0225bcbd50be2086c0d38276896b12142cd44b394ba29845f5447b93ea11ea257ca3f146e2faa23fc3a70752093223ec1fb139a11ee4fc825888f30c841264477824e04a41294475874a0e8c126423b97a608ec616823688e705c4447809d0b9a08c20fdcbdb139207ec4e64471872a0e44126445d87320e5c126445b933e28ba22ac36d06e6094a226d09521490cce1998eec88830ccc775443b86663ba2218c3331dcd0aee15d8dfe88570aec6fe441d857637ea20bc2bb1bf1105615d8df6858b0b146f8440f858a37ba204c2c51bd9101e1628dea87ef0b146f442c98592374a1edc2c91ba10f661648dce87af0b246e643d38592372a1e6c00b1b850ece1818d6c875b0c0c6b543ab860635a21aac3031acd0d460a88d4a859b0b3469d434f859a34e2171c2e31a590c161718d2a8587347418282c31a1d0d361828d0a80c72f24031434b979a028c1a1c46b02310d061cf824c867f2f642aa833d85fa0d7a19dc8170ee21f8a19cc2630d0e26ac33e4337823a2f3217fceff1e020bfc5ec43339dc2000477143259baa1de46eb4313979a0464018811e86230234043430f95122a2c127430d979e1f943f1897e86172e7c5744309979e1f8c63787e085cb350c6a282cb8d222f42164cdc704ce3722162cde51bce05c63c58bd302e22f7a15fcdd51852375a15ece011c0606660cc87ad179d0aee6f982a31be9038636a80e117a90ae66d98db11846361a005c00b1b5a3672005c309057a0c0c6b782c71ac20b946a882cd1a820b2c15d82bf058a0b2415c800b21464284668400b8016337a15cc2b919d90b261648cf6858b0b1468242bf857e345215dc2bb1a490b2e1658d32857b0c0c1638151059a0b8c6c18d851ae235cc6b68d5d1abe354c6a68d3b1a5a0c2c16182bd1a1a343c6848cfd02a633ea185cd1d1a2e041c5e6430986060b1c0a88d971b32361c1838d7f1ada357c6a58d43181a3512183cd871ae2306c6b94305860a33e412e8cfa860b0af467e43039ac609d46b242c782a20b946a7415186060c1416382c3057a347c6908d191a1a343c6848cfd02a233ea182c2e31a5d0c0e1668d3c85cb0b9417182cb1a610b961668d3e85c7349c0018d28859b34d41318d3685970aec1638d2285770afc15d8d12857f0b1415f8d02858b0b241628cf485930b2416590a1213e333a165c00b19b90b2615c8cea858f0aec1618d1085770afc15d8d00857f0b1415f8cf2858b0b14163909f213a3332163c00b19b50b1615c8ce885870aec15e8cfe85770afc15d8cf0857f0afc161909d2136332a161c00b19b10afe15c8ce6857b0aec67782bd057e426484b8cc6857f002c66a42bd8572338a15dc2bb057a426c84c8cc8857b002c66b42bb99ca0ae65e48ce080172f146694009801231b400542b7801231ac00542b5801231a400542b38012319c00542af8012318400540078012310c0054005800a2fec00342a3800a2fe40034275800a2fdc0034003800a2fd4003400180022fcc001426780022fc4001426380022fbc001425d80022fb4001425997962f1c5f3425397922f145f2424f978e2f2c5f1424d978a2f245f04247971a002a121cb870015090653c800a845f29dc005422d94ea002a115ca73001508864a98006842f25440034205929e001a0fdc94d000d07b64a5800683d3248c00141e79242000a0f2c9190015078e3d0800683c31e7c00341df8f3a001a0ecc79b000d075e3cc800683a71e5c00341d18f2a001a0e1c793000d07063c88006837f1d7c00141bd8d7a001a0ddc6bb000d06e635c8006836b1adc00341b38d6a001a0d8c6b3000d06ae3588006834b1abc00341938d5a001a0c2c6ab000d060e33c8002830319d4003417f8ce6001a0bec671000d05ee337800682f319b400341778cd6001a0bac669000d05ce333800682c71994003415d8cc6001a0a9c6370005054631a8002829f001c3198004829b001c31880048297001c31780048293001c3168004828f001c3158004828b001c31480048267000c3138000822f000c3128000822b000c31180008227000c31080008223000c30f8000821f000c30e8000821b002430b800a82130024309800a820b0024308800a82070024307800a81ff0024306800a81ef181c00440f58ba20022079c569001103c623f800881df11f400440ed88ee0022075c3130009032e188800481830c3c00240bf8616001205ec309000902ee182800481730c0c00240b78592000205ac2bd001102ce15b80088163061400240af83060012056c17f000902ae0bd8004815305e400240a782ee001204ac175000902160b980048107053c0004081829a000203fc149000101f605f800480f302f400240778176001203ac0b9000901ce05a800480e302cc002406f81620012036c0af000901ae056800480d3020c000406780f2001202cc0770009013e03a8004809701cc002404980e2001201bc06f000900d60368004806701ac002403180d20012016c067000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x932398c8db0d1e1c32397ce35103e38da2b5c56b17b91246248824c8e5b00242f5860a823f047c5e6472b95e232c457446d58daa346a1d5c3ab1b4916d62da90688e5316d483342e585ca351a35dc6bb1aad1c9e5e980a3055a08c2392cbd10d1a1c8e5e888a510e51c8682290470ac22f7a38fc55d0aa22fa21bacf5306ea3d5238ece8911523a2a38dcfa313f63e9238cca470c4e28ac4af824e8e2f19544c447159056082412c8713800a094a388cec705563b12382ce971d323a247458e7d187e39d2381c89317a51c0656a8ad7167d1bfe17e84e68df30b845ed46f797b6135c37acbdb070e10d41e546f381be17cc14146eb82da24045e946e596aa2d3c5f546e397ba2d6c5af8bdb05c21302370cbd90632119434946df93ee27cc5f546dd97ba0b7427684c48db72f7417085a509811b665e980a30b9208c22adc55b031e149a348c9610c92260a31ec7b10f72093a155c90917aa0aac5e644e197aa0a2430f427997aa0a2413c83cd843a086c126436586ca2f621d6c7c90f96093a1a8cbdd091a14c4260430789c22f7a181c55f0d210b2612e863c858f1f143de824e858b26ac4d3824e82472f3419b8c1102450afe57f8a830d2d0aee1f883ed17d105467a983851ea903f65168cb71451002e15f86d905760b141668de305920eb41a8800b02a20b1c1818dc31b8a0c1c07e8d731b661bac6a240fd9a96357c1e68d711b62354c07e8bcc879b35b46ad8d6b1b02364c6ce8da886a30d446bd83cd0572363a1d6c3cd05720eb46c98dab0016371236cc2bd1c190afe7108e1f0db2383c15f8e108db30b346ef840f08560f6e15e8e0a859b0f6c36c83ab1b560b341d68d948db337041d58da51b390eae1668d911b1e0c1c171c2c31aed0b3616183511af90b0e1d586d90db60b3417186d505851b6e1728d488db31aec6ac46d5979a345c0308d188d933b4c0038ed48d8f3c340028f0e8d8b3c6c4b38f1c8d873f5c2368fd88d8340ec584903c8b6b16d4832867720c516d62da8bdc8d7f421415b908687674234004908e875b0d446c083b30d760b1c6ae4351875a1afc17283508d7f1aec6ad42bd9c020af45ea87cd1c0508c61188bd28d7b2f445ac877710dd1aee6a980a51aa91ae66d88db30d6f1d643ab82588d6b257c523864713051ace5ac884116891ac617b832b059d0c7e000831f05aa0b3a357cbd10eee2f445ac88ed10e91ab634488788d5721d45e841d193621a1433e41c197a207440e088708387203c0e1818104b11a964e38bda8d4721b45e841c39016070c407469f8136094a34ece891d1622e45e84699967a32e45a2434187360d0234bcaeb19322bca349cbd908aa094c02a856281770f7c05d83e48d230bf426e468194fe2a04127467f8fbe2f3a33dcbd908d619e602d835e833306643db8bd48cef2da45e8467582da08c229bc4ed09de094a252c0cd019e0932251c4a509460932296c52d0a6e2fa2339c99113360962338cbdb127228f44d4866f96ae199a336cbdb139a32b44e7466b97be029c05884e28cd309e41418c4111a1199e4e48bda8ccb1694246859a8cc72a7c5ee466188f60f8432fca0514160962245cae90cbe2f7c245830a8cbf2a0c5ee465d904e2faa32cc15f0ad9194e5ee84ef02be1312320cbdd09de057c263463b97aa0a940c584f68c730bf45ec463797be0bd427684e718561382119cbd302d20914119406180c22f6231ac2f507fe0f82319c75b0eba2faa318c6850e1118be04a82528acb26fc2b2462d92b2093a313c9bd12b228aa311c6cd137e28aa2dad06320ca16d45ae8bda80531554313402792b62a245754025806e009401380290c460482315c95b13050d8e1b18bd88c5338ec728462785fa0daa090c121179918964e88bda8c472f342358bd88b272dbc2c946218cfe15a230fc27917a918763d7876d0ec9186e5e787f70ff61f7a30cd04f0566414230bcc3b04f118567d183f51f49184e0918bcc8c2309642eac93313a10476487833680972f34607811c805300a42ea804b004a158c5ef460f8f562bba052c0a5179918367bb8f8a8c133f8c1578fe48c0341bc3004607979a0a9408e4603913a2f4a2d6c5ad20f118062d690768ba317445ed446d88da2f622ffc95d1305087e5e9821f0c022f42173c2e70bfd1806451889c8bff24f45ee41d3979e1f7c0e987dc8bb31ed45d08af08baf2f642aa83648bab30445e645d38da62e9451745d1878e31241e445cd95de331457645c7903220745f545b7a03e13c481045b5a0c616ac83245ada0e60ad483a459590ba216c127457f937615fa2c9cb7517d5162e42c8857049d162636687088b0b2f5410982768b071eac57a457f9372093a2bdcbd3113a329444a41b98372075c12c4579837609622bacbcf0fba324c3ed457396da2dcc5f5456d898a3124263456b92722d5c54f427b84f62f5223ec47d17b509de13b8bd48ad326fc42c86cd0cf9159e2718c4f09c915964de824e8ac72f641b38c4d06c5152e5d5895d15d90d9e1b38bd885030a045ea453f979e237c3da853e8a8f24b44c1453f979e194458387dc8a770c7418b824c8a6b2f7426084c9015a13b41294479864e11e2295cbd316ee224a288c267109a1dac3b2450f909a142e5ad8b3e89fb099c3b587b10ec913de1408c3d04f5135e1f983ef04a5132e5c98b551632) (ReplayFast.packedGroup 6 0x2f72441cb5714fa2cfa43bca85150e093a43acfb11f6618547cb8f791f050b6616b82d910e72f6c51e866689972f7c27585b30eb90ade52282b711d6132a438cbdf0b9205b426e486d97be094c29b816509c521ae7ff9014883b3fcc7e7841c90d33ea47dd48679efe3e4a42dcf591edd1f8e7978f42880f3cbc7a4434f869e101a38ace8f1d49105620a8e788d8f398c73c46c59cc639fa1fbc3f71ca10af615e8e2c8d83385471646bf857a389a354ce151c4d105620a86c71cc910561fb86c51ca50fde1e984151c790f4e15e83f71c510c46131801308ba0c4215ec3d3057a385a017c00f001a097402d853b005d03362368a6a810f098c066808d0422021a34ac82504021c52310c2630d2a188230ec267150e216c30e4619922e1aa22fecbb1141d08362fe820c80cb17f403242c385861f8a182c2c31b420c143608db887a70b0c1e986bf1b4516d630c85b48d931b242da47298c321ca2431c6c90e51218680d902c90bf4074815485da03640aa42bcff92015213e7fc900890733f1c21d48379f423eda41acf9f1f6d20c67d08fb4905b3e7c7da48299eee3e32413cf4f1ec920367a88f6690030bfc79d43339d620cca3feceb306651fee7438e9a8fef3a1474d47f39d0e3a723f6ce591cdd1fae72d8e708017002c72447e58016391a3f1cda107a50b0e3f182c31af11f8e6ba8d8c876741f41d9442ba0f60eca207d07d21010f6e83d9080859b0b34718434d859a38ba005c2cd001638ca171c34d1c310b363f183db0856103c17182cd1bc11f8e1a68e1c8fc30d3470d43b3a0fe0eca2d6d0710b5916d683085b48e53417c2da4711a0ba1ca236ad05b0e51186681c86188d9340dc30c46bba06a1aea361d0330d751106818844088773f5421d44319fa610c2304cfd10c121b0c7ee46098c123fa217fcefd05fd105e77d841688133be420444079dea101a199cec306650f5e76083d686ab3afc1aa434f9d760d3a363ce4f0d8b38e420ace2507ef0af470943d39b6e0c1215ec6c1057a10541fb8dd91b6a0f4a15ec2bd1c091b066cf86bf9aea3622172cd0905c9113668382e4876711341d986bf21150ece1d99092889b113436086bf21111b061d990908c33186482686c12085186630c90568d771aec82586c120811aee30c90548883110482486c1207d110630c9052887710ec3618fe0887718247f6443188621b0c7ef44318c123faa20ec41d0d863f6a20ec6091fcd0bfe20e843105fe3c2a218c6c71e3110763628f26882f105c20e82ff1e1110763638f16882f1b1479244098812105c17f8f06882f1b1c78a44098d8a3c8a203c40708120bfc78244098d8e3c4a203c6c51e410cce19984070e223b42203c6c91dbd0f5e22083d70e223b3a1ebc6c91db90d5621d83550e223b321aac6c91db50d3e218834f0e223b2a1a7c6c91db10d361a6841d05c63774204434d857a3822182c305082e101c1eb8dda860b0af470342e586aa1aec172834f060a0d3436a477d8efa2f4224ec49d17bd1f7e543876f109a1d6a32ec9f713e6197423d46f997aa065c270445388962f6c229899f139913265ac8bdd16be2d6c37c84c88fbb2f7c2de86fe8fb72bc42b08bd88d630004358415584ce12240ad81548fa7098c061809d010d1dee5e78b010ef61f8a371cb590dc5074613181d08c732ddc5e98b790cea2f7a273cbdf163e18e427347d184c60284043465997ba13bc32c42cf80020b5424382ce8f9b016c5ec46318d9618c22b4c2630ad1087e109821e86770cec5e747cb96b22a1459f47c387ca313c1f347b78dce211c19c44c587d230441f140cb97ba02f406584c4830f0a8c277816703e2057c0c3404b809604822b6c56d17b9137626e8bde8f63226c5e947af912e2f4a3d6c87317a11e8e4388bd08f4321dc5e8479f91322f4a3cec89517a51e6e003891a8f331f945e743c387862f6a3cbc00112491e565508bdc856b0ad45c74793800a255a302c2b70c091e464658bd48f1f231c5ea478d939e2f6a3c5c9cb17b51e1600082ce8d4f02945e586a68f0327345ed42af855e29ea260c4c117b91dfe133815487830f045ed43c5878a2f6a1e3c3c717b50f2e1e58bda89030abc24043c987922f6a3b4c2a30f451d9613180868ec709740174315800a0c523b0c4c917b912fe25f8bdc8ebf13145ee44c389862f72263c4c717b9137e26f8bde8ebb139c5ef44e589ca2f7a271c4e317bd15be151818685670acc2b741cd839a2f3a0e3c1c7179d01ee001807a839307245e741cb83962f3a3adc2670ec908d611a8bd2846f08dc5e942c1800e0b0211cc23917a50d861b08bd88ea72a945ee47518fc22f3a3a7c7db179d1d363f18bce8e971f745e74749954e2f723a3c2b717690da61b48bd886bf0d7c5ec400980122efa3a2c8cd17a91d0e4378bd08237046c5e6411982322f3213ec27d17a909fe13f8bd489ef13dc5ea467d84c619f23a0c8cf17a91cfe4648bd48c1723145ea44f98012182a279c4f309f22fa232bcbd3114615ea1eccbcf0f562c1c3f043ab84ce213c10987650f122f4a023c0470cae2f3a171c3d9075636ec15c8dbd179a36746d08d8b05c635c40708d7287570eac6ce473d853e0a0a39dcbd5118e325c465473997a21a3c5ad877910dd07160e28bce8e6f0cac198824c8e6b2f7c2e48bdf02de0c0a399c0dd01b2))) (q (q (ReplayFast.packedGroup 6 0x18544ff4ae391d21d2a56ecbd5053e031c13e4adb85ca0c941e9872f0c512b6652086d114552b5e53e8b9f168d0dc65ea8289032e0a021b7c36f06e22fa256ac45505e60da2568ca3d14552b3e420884917a6085414e8280959b3cfc5ec8f611ec62b2e1ba8f4715873ca47994ac19eba3d7c1ba8f290fc51e763ce8c9d0e05210e4218bd0957f2c1c4a546998bf617cc34c4abb8bf62e845ea45018a022f7a55cc45f070e0f7a559caff15e5263646c8bd08fcb24c4331400b864a1f944c68e230e422acc005498d869a002a390c1f91c1d19567f78a8d1fe10c966ea86551baa375c390832517a11c860b08bce8cab2f743be8dd6889b1c845ec42e585ca19542264987930e2f6c4c64ab79f9a296c7e54ab5a1060eca559c2e30599243e4878bda93272f5406382a513251a460638195150507b6324869103da2612558c197155f15542934aad8e5e3842555cbdf05fa2aa62aa84dc954f20944094aa5851e25cc3a14935832a24d2551cbdb0d1a282c352405180a200943b1430386062f7a550cf3f1e8d2a7e55a8ab304b11116222844f17d1068e0d081a315d518ee5ea80c70c752a764fa88cd04a52a6e17a83ef09892a6621c842c952f24bc3314a9585fa117c1f4497797b625da1eccbcf10361eac1ec499b947a266a48fc91f17a52a0e02d893494f72e7c53e8b4894f326d453b493580721d8a110cbdd04b222e449a8221131529de5bb897894eb2ddc2e583e894e731dc3854a7197b624ec537c68f0ccd29ae63c862494cf299c63b88b294d3155c29348b397a2228c4594a6797a2228c3ba86aa94cb2c1c2c14a63979e2c4c3bb857494bf0b5c5274a57930a07b44c149698caa19443b18195179d1e0e12782c70f0625a2529cbd511e223a413d818b179d075e3a181d70f5924865e888e91241293e17c8784949b14dc2b34a458b5e28e62ce859a946f2f54144819704f5289e5ab8bda944b02bc129437b86f6094a510c5bf0b35287e04e8086943b024c0444a1b811a1f4a50bc81704b1285681390290b6e40348094a11a026408a507cbdf02ce13bc2b348ab9d1222ac7454a0797a2229434682c2940316a430249ff9f060c167cb8fac85872f443d18c8b0f590ae616182b9060925ce144897317a127f67998f46905f38d44178e3693eb2f6c04783f30ba107e671a81f91c6d27ce7d184051f4927c64a6867e8cbb197440749ed8b920bf41ef8c5f07d50abe32e82af17d5276612e824c92d30c3c4b449d197be0c1c62684e4939f400480949cd861e2cfa174cbdb12762f1417449cb92921d424e4ce35105638da4e3c5cb0b7a25e24e2ce5f1ccd270e17e85bd07d127065988b2d15d1195e32b8bd283bf2f4c3c387b103be204a4ddc039039926e609080bb08ed197e0c28602837b2a244dc41ab9f46197c7d24185835606143c041b3837a06cc3c041b58c4a06d433346578f0e195a4dcc92d0f2d268614b82a9128526765ef85b309d60c1a4cdc93b02f5266619783290499265e10782110499265614b827a93272f54144818b04f525c65e888a312e1263e71a88251c6d25165ef900f0b6e217480b90271289263677782e71de1261e777893b1de1250e275894292ff2f7453e8aff0eea15aa143c28d050e2fa24bccb43198a2d02453c8a1114d25de499898b042e18924b9c777179d25c65e8828f05121aac3b88bce92db1d6c127496b83b21aaa4abc957179925a612787670eb5255e1528118914f229c5f549559f363ec24a9c18102ea2052044c0890ec9070e0a4814502ea070a4a8cbd5054a068413b40d180ba03423a7cbcf12922f3c3a78bd48b0b0a7c2c240f381e62fa24a7c74b02f21d324a6cafb160a2faa4a5c63d15d50f661ec8949991619fa4a2c8630d8616b436a83db0c0210aa31dc63b17a9250e2748be88c770a2431d494184262f4c4898c7f043d24fe4528258854f0a9c5f4493d853e2f3249bc32f06520f32494c7a50f52093a493ce671cf91d3e3a78751051e066427b4925960e248e4c28ca9130d24863b88742923f229434d879e82ff19344c288f902fe31dc387491d8d0619f23a4c66303b21d2248dcbd504ee30c413e49198c9e26140c0867e922f024409049158c860b22489cbd30f0e228c3d8491195fe24e40bdc98302f6262a308cbdb08fa11ec3468610921f11ec12c89330f19087e109821f17a5242e5ed893916ce199a484c54f0a4d241e5288651120b1a3c474870892071eac3e384e1179d0a4e5ea8287052609f210fc787043d23fe46f88ce8e4f2f4c2e4816f0e4d23f65e680df053e04622d5cb6b0b562f6a47cc17f02f61c2a47ac74303661aaa476c5bd0b962cf2471c4dd07be05c446ec0a50af50c0618089ef07bd234e46c88cf8f4e234244bc5a5112d07365e781c7184e0732466cbdb05be0fbc1e548cb834e06a41a048c98c8e0b22463c7bf0f76093a462c6490591230e2448487049922f65ed868716ce2f6c49c887291732f743a48753126a1dd412c42058ea6081433148b38eea1e8a457c92f0f2d22b646c87b511a122765ed868d0f5a06f43c0489b8b5616945a1449d893a120c24b8bdd11332d6459f48978b562cfa248c48f09210636169878481a300e4068818d0ec5225617d878491270b5c3c248918942127c126488d83e207d4129488581be118421646778b4a166a2d5c6770b56) (ReplayFast.packedGroup 6 0x2f52587cb0f17b524d6067893499bb0844071839f0fa10c7e243839b05f60c7a360c3250d81336e34286a10ad133665cf8b3e99af2f3404b811e99ab0e1c54a4c8397ba2c246414c6798ce2f4a669c2ab053e1e763ce8bd299a321444268ccf92ca258c127411b979a048460e811a999b2c1c52b4ccb92722bfc4c14cc98c460c3a663c21d18f22f4265fcb5b168532e65bb8b42995f126424d824c995b212459f4ca9918e2342651c68f193b24e45b389d299331dac3a148ff8da6240442a88fe992f125c5ef4c939f8610c2287ca8b0a1d067e0cf8c8f80ba1d8a644c0df1911323612782c70f1220f46344c8b996625941878b3c9913038422d4c879122293a642cbdd0a7a320e274876099032c1c328898298fb29f45ab8b4698f3268c5ad8c77908229da630c9a318c131d64618a5f049931ce072824c98df295c12c4c6d81a603ea635cbcf0c8a2d02634c76f0eb5319e14f823a96cb2d943a34c6582fa058c40a4c61861e313262fc4c30ec20584584874a989f084c5104c4d96b6312e4208bc2988b17d42f98c029887124c24a824c8d472f443518742988324dc619c465085930c6071876488b7290422d4c2f81ae036c1264c05979a047c602812098531a0434b46558caa213a612c2fd17bd0dfe1bf886917d10fde1e983f70c5207e47114613979a047c6038612966b3eb4304cb351f7e1822303cbcd00be181a50bc81b142d308e0f08258826b36cc6d88135179921a67a988691ea90dfe7aa8f5306fe2f621c1c37f07062fa2434c38317b11076434841c984326b41c58bda975f2f5439f878f0556328c11b462d92be18b22fac5f5175e2f5260fca411469306e5ea860b19061d1260cc79f19221eba2d5c5ab17a1305e5ef84ef02d22742609cbcd053e047a5ffc6cd0d0620fc5ff4c118322065412646a3993a1a8a09fc943027e050c29b4c0f8182094a606cbd31ce61c74605ce7d1d252b8e5e7865115c525663be888c8daf1b5c4ac4c09807e07d40e74c0394663214514440196b61002600c40117b526de18789630f2d1dce5ee87730cc526ce4d989b7049d2ffe4db86a10cf92fee1cb82d3062e293a193c1a9001a0c9c01d8bf089e704ac09684f308ed1c1674c87051ce639f24a9c98514ae254c12c4bf9871617043324bf784fe306413b489385ee0e244494bf581b61d8a568c9a915a12fce169834497e30934252876297df1ea432282c897db26a45f3ca41145519d65e985c90ce92f9606b8be097c73a2445a8e8a8ef32f3c14481c6840f080c1038be882c305843bc8bce97c3027c3b24bd794b240125e5c2fd09892f263138a2b12be16521e3cc45078d1ba60b689d089cb2f7c2ab84e489ff13fc5ef46e78dd21b9c1274bc797b60b7c5df4bc58232305c08d4bc396ee2d221f1c3e518960f8a5e0c2f104a52efe5ed83cb18160f125dec2df04a52eee05183e4977301540254bb79732094a5dac8db0d1e1c225d8cbcf0a722ec25d9c00307fe094a5d8c04503892eb6129847700aa04825d5cb5b0e852e8e3bf84d1098d2e660018258950b2f7c0b2877f015a0c1a457ca85115d08d65e98239181e08d25cbc6d312b3291c51548af92b222ba5c9c203040e0aea5c7c95d14c92e3657f8220971701545e64a9797ba093c43b8a9697130aac3d84b8782560b025c1cbd110921af23bec33700da04620b0c1610efa2f725c0c909062602ec1294a998b7e173c5a2498b979a047c025809700aa14da10bc98b02f6085a421c93915fe262c4888217842e096210ac843042a2f4a484cbcd024e026408f45298a522422104c38701a6117c54c42019c6a38dc100820904a52dfe2358b7981460f7a5b8cb59097a2dae1708bdc96d3071405581c696c7291c5164b6182e20c1a5afc12b025a2fa25aec1650efd2d4e1c482fb03192d460758252962f2f3c2988bdd0eee2c5c3a54b41979e1ddc580874a956b17e42f88b3e889b403c42e88630b5a113480b90270d861b543008ba315692cde0ca81c4956f17cc4414a6b97b60f0462b83c2881b2924236840d14652516151825890732f6c5ad8a7090032f6c535878a8fc32f543698ba50e75113622689448d9311343644655956e20e220ec655156e1072220c44d0881182655b8608864b0c943f0434f930e0d3a204c9870811105e4c38416869b261c40042e5864a0d32171c32505c50af6172832505790b3619282cc882b0c9417284148d7f0b9419286be87ef0c9417283f687a70c9417283d285730c9417282b88fdb002c3f647eb80161faa431c44d10c516d622685b48e53113439446bb889a1aea361c44d0d85215e32a8856909f19544274431956e10c221dcab71f9210ea59ac6551fe9296632a8ff692771b2c367824e8bd329643a342e792760b9c5ed42b18b8a154c23382b10bd213e2599c6cb0d9e0c3a596c16d0efd2c9e1268341164b0bec1ef4b23838a01240e5419d833a067c1264b2197ba094c29b82dd09852c7e5ea827f18420a0258ccbdb049e2c344968666962b069c0d4824c916f1c1472e8e66916b22dc45a825896232f34235811f066e027c02d824c961f1e2c6548780961b26bc4d8824e96172f34064811e94df2f6c1c384d70ba110065208a6e87f30fe42008be88fb71f6c5ef4afd90aa2ddc59e4af790aa2f4a573cbd503221382572cbdb087217424ffcbdb1ef6)) (q (ReplayFast.packedGroup 6 0x6e26dbc74303721eb26dacbdb133e29043c04daf9c9607dc7264dad97a639d474088b693233d4c4c88f549b57013c1294da997ae405a257c4af0c49183e583860e9b43112c6d0435197ba0b841a84da79482274a6d2c715069d368e5ee82e11b45021e050838d010d368e2d287609b4301041a2441d90ce107260ac3e7182a0fa26cfc2e1097d35ce74482451d1535c64248bd501a6062c1448ace9817092472e8e8b1cce302a692cbd5053e037c48d4cb7853e065c14480c70be20a0a4d9c29f018e0dc23cbc24f13661e5a353c6a701c335c46b980e1179908567348e7d1a6d07de10a81f717a92e160518d2496fb31cc7a546a597b6294434786a490ff256c4b0824e908b093405083de8f932114423824e8f172f6c3528cb70f151a9e15c8d9c8c332f6c51e8624848f1f243ad41a5834a21fc12386a716fa18645c24d9b85ce0b842004cc995b2332259bcbcf00722cda6cccb5b1082271a4a2c3ff140a25126cbc5c9138e162c5e94d95814a028c2b48bd29ac72f3414f8d629b1b2f7412982df0a692de62e48b7891931b444644bbd977a135c6c682529b270bf42e48b7e9b230fcc04c87c29b1f2f5446d873a9b1b14dc18a4d8b97aa212439d4d898146315a6c2c3551d263aa26bdcd471af5360e2cc858f0c3d36061c4824c9aff0e2c6ba4c5798ae0f7a6bec6591ae9315e62b83e09af714dc5b04d599ab22cf26bcc68f0f0135de4ff86088db72f7424286da9aeb135c54d83e50132094a6b3ca411acd35be02c811a9adb2f740af84ef097d10062008bda99db1c8c6764d6b82b613026b4c3c300ea0f2a6b3c68f13a535965ed868f1ab5261e0b6815486ab261c1aa434f930e0d3a1ebc98707ad1ff64c387fc8667261c1994d63979a11841c380a30f86358618984d69abf2f742d284850ec12fc64cc8bf09abb2ddc4208b3c9ab72f6c5ad86668837106c21183de9ab332845a34d5797b6094c26b82db0791355633a820f17a5354e5ee824d02b6354a4a2c94504a5354e5ee88c30a6e15b2097cbcd018e04bc08f4c9997a21a3c64c4d5197be0bf43ee80a909b9353e6628a470c46345c51545a38b4618126a6cbcd1a97028c60947df8f121f7a1c7c38f135a2f6a6a4c795040a078c12c4bc3936a2f0a6a3c3e900e20f7a6a2c5bd0b962d126a1c435070e10b26a0c05d12d134fe2b2826719bd34f652886510e11142e4d4850a9a772f3402f89569a732e944da8b3c98d32a0463449c59d2e1c1438e89c497372f3402f8122971309ec30b8b888a0321545cd8b75168513fe27f850104a52a465848a91151a130245ac8b517a120ce71a88331c6d34de74a8e5d0d8d308e4a78c230e9905467a98f5502a20dea69ac8f104fd05860b08bd09a6705240a6890e81d3206440e84b280cb01940744d3195ba2f32697cbd3053e08dc05382309a5b2f7c55485551a5702a43ae4d29818e2f32693cbdd06a214c4056c0ad0ec1349614f823095532aa45ef4d2380ee08da690c0970c2513f60b884fc8fb715543ed4c0797b20da460383649a3f2be458d8af49a3b2134428824e902f3d4c3398f548ed31dc445188170ed1346e5ec855f00be0d7a68cca7b17b9345e368830e9a2b2e7c4ae8ad0927b24f448d4d1398de2cf2688c5ab0b4a2d12687cbd51742306a686c0a308c20f7a685ca7d173e30724c3ceb711e23ad2166c987059a30e471542cd859a390a61cce351c6e30e47114d099ed63da41c789ad17b525b643b896c9a0f2f444248b5b0d1e058446d874286731b3419c4cfb920233ec5ea4d058b5615c45a24d0397aa2e84680c7c1183533fe216843f08662fa2517ccb3145d0bbe17787849097257c48a419b83362a0a3cacbdd0f2a32ac3a941f790962f420f9c1f703e62fa267ec6850cf933ee06f8bcc992b2bcc64a8ae899f32f445ad8841058533de5e68461062533d65ef83030abe0bf4679cc6309bd32665e88b5b11d2213464c4cf19c221b045e78e3f1c8207e471186a899df2f5406982890c2f2f5430b827a97cf0b145f34c21871630845f38bda8b0b16145ea4ced83ae096238dcfad1f5e1c6c7c7886680c301845e64c6f871e26a45ed4c3f836231ba60ec9a9129509fe5ea861f183a09fa4a5cb57109d1fee580894a8fe71fec3f98e891d163a0473a8c3f1ce533ae5ee8b590cc533a651e89a9146932964b28aea8e172f445ac88f483631c2c0d8870894b3084c56e48578022005c1a082f708be0f7a427cb3f194a2d1a024cbdd0ebe072c0e280490a6d19a6334878e887710ec42b44098876213a1aac35508110b961728e42930f0b34722485794b2215a20bca59200d0bfe20b898705fe3cf2673c4171e7131ce20b8f3688633f1421840e381c631ca672c56117bd338e0708bcc8ac315845ec4ce181c22f32478c8f117a1329e0708bcc988330f462040d58dce2f5406a827b054a2f32646c6811919321e00a8c869793329c5e44cdf8e6e09342488892928308544a0489d913a2f4252fc46b17990e46194839114bd328e5288ca2989b268c6264ab78bf62ada58bc539162d2a0e0628a8292e72f7c5ec82fd0ac21372147c289051e25cc3a54a6794ce2f425fdc48714bd294e46d8a52837b256c0de49038f82240a180c5cb06010c46006831096a7127c5fd4321864212645a948af937a22ba247c48f07120b5c3584bf797ee) (ReplayFast.packedGroup 6 0x18041d94e7988d639e2765c96512c63232764c933140a1862613cc2717b92f9e08a8be6984f1d8461384c29d8f31745e5403d81b600f2505c68d14162c3a148c5430b420a4264dc2a505050a4621f82910c0903ce5ee812b025a03cc23b4791814a11dc08f47418e821e424a2c8db128a1d0664d87409d8b2e8465645fb8bf617cc5ad8b3e9d870a8c0a84e599cb22f3275cc71d1ce9386e70d8bcc9d6f304430f47138322065475c8c10849339d47498d371d6e2f8a122ce891d162f8c12482450e253b067448e8b0492091422a435b979a028c52f861306960c4c03b835b04a6315c1f083ff0f013afe20b90169c3b117c18c8e1c9d7b0a141414ebb843a086c1e68c431d71145636686d10a293ae623a8e209d6f2724314483f97a220fc3668ced02ef05dc38440f382be03ca0e2cbcf0512071275acbd501a61382759c5c917b2305c71ccbcd014611842e48bd905fa215c422873300b60cbc71c804a8ccf2944342866713a6317466a4eb18dce34526fbcdf717993aae5d08ce514fa1f043954ea7947a25745154e4f88c2393a1fdc3fb08062fa2752c38705761f0a455cf8f205e263c45586291d261b1c754871506aa0d3c79987e3080e216c7ae8ddf1f121c6c7cd883710ea102474cc4311d3107165e7804503893a8e0a0813e8d230cbc3484e9f861e3a76163872a9d3707f45f44e9997ae1132748c4cf099a3a3e2778b509d1b0a5c1404e879d5a0f5a742c3f907c1251641d88db0f2110162028944964b16f41268475164938fe71f8dda99832bb46608ae89cff06444c34845868221124a5ca7d129539ee29d8e629cf30e947274e77813210141f04e7185fa0d0452788449cdf1a5471b4e6587f61c7a731c475190e0932730cf5d1bbd396e5ad8851167d1de602287789cb30ab41a54e5799c2345272ac6a90c51394e037807d07c52f9e3668be69ca33e0c7cb431586da0c52727c09f07bd2bbe5778c9b15e506ee0dd89d28a0b14148104d0f90aa343a726c73317c1392e3148e689c931cac548ca9115d9391e31486c68d3f135c34f4e458882390e38886009c7b3cd47a349459416251271dcf5d1bbe3e0a560cac11bbd20ae5ab882a9c730d9c60783e09c6738d471b820104ea173a680c9011a011a7e1f483e505e21a7a718cea906a938be1298455062938b63148e691cf92d461f48d4716a138a617b83de9c4f028c6974e259a3a142a031c06100c5388617b87848a0f351c22a45058a0a141c1294e1f8c9a2612684c93916ae06d238dcf851f2e1c6c6848fac980b026460246b18d620932017c03b005d38761ce843d01a610b270dc0a3178938663738a2a9c2f11dc309484b8cb6212a70aca3d12ba28d2709c3751e51197e452865e85871f8c42d41b397a21a340d982c29c1b27e45874e0b973e142a656cb5b19592bd64ae8af49c1325dc12c48659d1221947454e0782c2253a490cbd111d2248444ec89d04b127c65e785c713e138165cf8ccf17d9380e14f80df04ed2e165c28bd2969b2d344bc4e0197aa2e8439d4dff8f121d6a0e9cbcf0ca22c1c0e94dfd97d623dc6e94dfb8ec21d7c2d582989bdb2f543e48d8e90a7214c6f64df9975224044684c21873a30826fbcb5f024537d63bb86a29be72f3c40d864b0cfd146e0fb82130f1d14566468bd08a132f6428d85170a2a14642848aaf17bd37c6369858517992ece7118bb282ef05dc3864def8da23232634c7bd0f1231a26f6c6a119f92ece35f8bb292171a3c485477f82c21dfa6f5cbd51742363a4f9c9f304a63e8c1ff8fa4976718a455680e095833cfc5ec8f351e8e2b025a3cfa31f4a27cc5d981aa905724e4333480f8d8e080431445cf904a20ac12c417d8b9e16fc5a341799d123a4a0b1c1630e1e05740bc880e82c7058c0be880e8eb319343ac49cd973e1b344e64de984ea09626f3cb5b17a115a65cf8569139937965288b189bc721344288b189bc316c451c4763804a1d8a6ddc6d10c8e1c22487c8a51146243a6d7c9e31b690eae0b083aa980324c4600499597aa0a144ca4d098c2a3de2358c4750d611b5636a860087ef16742d08be881c336bc07083f6889b36ec2264adb9b5e038456d485b9a12216a414cd0910511836684860c857b038415e441581c236bc20a46bf81c21afa1e9c0e107a50ae607082b88c5336bc31447ed9b5e1fb2005cdaf0016396473845ad9b7616b2300cdbb0c01377e6848f729bbb36bc72b4ddb9b5e39526eccd091ee9242e528890a8ec701343b14db783f636da3acc7590e0d24fe451893e9baf29045d486d3145500f601e802e9bab056c3bf40dd807a0374017429982c21d0a098c2990262335a6e9cba90da6234207ac8db14821b4c0dc40f38ebe03cc26080f50ebd374658087b515d513fe27f84de9b9f26a44414ceb8ede33aa6e6c0c7179937265e780451b91372e5ac8cac9b932f3c0ad81c58a8a07121e4c38f13520f226e3caff14fa2baa075c0eb0162094a607c07900b2303a6e2c46909f1370e32782589b83257434b4dbf927218620abc16502ae1dfa6dec9a9197d36ee5ef906b0b9641b23f5cdaf1cae1faa382ce830e0918e65e68465053e23f402d824d132e18e2233cbcd0a6e1df422b8467128536e63398bd90aaa0cb417e845f06d125ae0b885cb13a1078e0f1896a90cb22a41248bd283732194398870902ee)))) (q (q (ReplayFast.packedGroup 6 0xc141cd8bcf073e304407a828919ca2f7c06681b917a23b147558bdd18b20e1c5e680c90f822a2c546884916b6271c5d0815b03821a1c43f8aed1612133a0e0cb0f1cee18d40e0853707fe094a330c3410d222f622bdcbd30146304c39e83e111fa049c09489971416018429b8039060e07340b886951021133e024875f1212134412b815487ff0594183417387360e7c5e680c9070e31644248b5b138e107c130826d07fe30445e687c1120215ec1268987179a2a140aa81711016204c030817302462f1423b80a5000a133a1ffcbd30db2028c609816907c211dc1ff868f161d15ee01c87cd17e9133e49f857a83832f3c001803f0cc207340e08aa6860b2f7c06681b91d562f447628a8d174233943e0895d15da2c2418284cf1a0e1d7a182cbdf019a06e47558bd11d8a2a345e78ce50f822e8407a895d15da2c243298a8b151221245ad89c706b62f342308d0d098a0f7c5e980a51202195c182866716b6282c3e08a8b15121b9c76487b704b2212c1874667851210e426b83bd007e04a4636430597a62404373860a83bf0c1421841b9819a2f444248bdf0372157c5ec41b986b62f345ef839d0372364c5ec41b997be199c066835b037233943e08ba117a22f343958b3117ba2f4c48081df0e220bf45ec471197a624045d087c10e562cc45ad8461073a16f426283df014a1e743cf8d7b114a000c12c87110b4a3b22388cba10f8225746838e48809b013412941c983962ff40e4470999e2376a36ecf5f1bbd199e0668ba919ca25743e08cc083733394546848517ba2bfc4ae8aee81eb0d6c0668bdf17a21a3c46d8a5103722f44066884906b62f7c07a8bcd073a364c5ec40f586b60e745ef85bd17a203347558bdd0806294446d868f179e2f4c5e6846116b61d0c3d686dd184e16940fd80f483733b145ad8849138e2ccc3a187ad0e1206e43238933061e199c5ec46dd899e3a44262800319da24cc50289d28bfb0aac3a245698be63872226c30f1d89109629b89d08823250c62e4403951a1214762435b819a2ea43698ea685f7304439e422d979e0a240c88dc881ef1f046fc40ed9d723a4a06ec43d068903365e880ed17be03345ea8bcf01ba0d6c108820f01ee065460882fb0b920d046868bcc81ef2f54066835b041e084461d81f717a22f7c07680dd045a294434785c916b62f3c6778bcd01be028c2308617023e2c9c478825d01ee1eb41198d630eb20d3a1adcbcf17be03b4066822d17a22f5406e8d2517990d3e5e881fb1bc6075c44e40dd96b622540fb80dc845b0d3c0fb80ed17a22d6c44a80cd17be08b45ec434f97a22f7c5ea80ed019a0d3a1aac5c905fa117c738832910890d3e06e8bd9045b108c6c98bcc81bb294434785c916b6395c44a8bcd108203745ec40f797a221044bc88810f5903be126899716590376051829f1a5e0d6c63340cd97b22f7c2af8e2305fa03b45e88a5116b62f4c4208895069e0e1c6b2892d07362f3c5ea839f18221a3c0fd8b0f12163de462c80ef0e22384417182cd0fd6377472e8e6b0fe63a84199871d1ce63a0474b8ead07ae0bfc4bc8b7516de366482c895d173e109436e84210822385407b8ddb179a367473389951cee0ae46068e7d0d523aa41aa8ce7019a2f742a280dd0ca61152066cf291e6608b45ee85b71ffa3e3c8178f3f019a3d2c536880d159a17f43068dd91f0e3e6c41b8f47089a339458485430b9a0b1c3108a0d08063992226c65302a222ac7ae8b471bbe3ec47c18712869f2f644e68f2917be33940768bd30e22342c5e88b5b108222546cc8ea11cba0bf42af845f152a0f7c6a38e23014a2f4c38e8e1105c60b346ee8e6b1ce63a0474b8ead07ae31cc5ee85b71ffa1a3c3f587f306660bfc4208b5b20b23e3c5e7902f12ba15a43e280f71e7e36742e68ddb1e960ae45848e67101a1aa43298c0d1cfa05447548f6106aa3764799882911563d1c5a38f5d105a377c7c48f9b10ea10242268bd708621c6c7d6885b1f2e1f8c7c1834f1ef21c541f7880e8bd32e4458188ef0bd127365ef80ed17a61c446858bd116b6210444a868f1b322f645e78bdd0a8a194c5e8884105fa117c283831907be02944ae86dd0ad2191c3e2856300c20b2244acd150dbb1b444e6433997ba151421e80450632194c22a834481df291421180ee81bb2f742a280dd068a194c126804302b61b7412940f799e20ae46ce40ef97a22f7c5ea80ed17a6291407b87111b3233945ec82fd08be2a541ef8d47014a2f347278bd908be0bf43478841156e2f742fd8a890bc62d6c5e7895d084e0ce42b48895058e097432386d11822152c164824d161201840ad83670ebe01240778285128529165e88bd301da21045ad8a3d12ba2e7c6648cd88e273e5c2048fad1d31141e17e85068e2303b45e98bd116b621045468b9f167d03b65e78bdf0e222f641ce85bd17a20bf422f8a951a8e2f3472780ed073a16f454a848518162f72076cbd501be15742a885f3073a302c5ee8a45126e310475d871301da01444ca853718b929166058bdd0d1e16f45ea859b16b6246c33b8a450b422c3c14b8e6498bb0fdc6134c0b9216317465146298c5200146058200827736cc09d8db08e232f7c5ec895d147a2f442de8ce50d1e2f345ad8d4f173e188c5748ad90f7a0b1c58c892d07163b1c6b346018b6a11042d68711081e) (q (ReplayFast.packedGroup 6 0x2aaa622c5b91b893106360872f1c7d02f605c80bd06d530365e681271a41302e5ef816709de27425fecbcd08d6386a5fac651160e21fc4c14be788be10b2076ce5d1cce03b45e84be1979a049c66b4b7b91b61b4c3c74af39d260f5a3baca8d15d115e60a387750af12ace3678ab295232e8463046a5996a1a92541cf61105110565e884150e3a36923bcc779179d28de5488ae8937724e44c149b786523882486c0c7146d15865ea821d01ae246a281c1fd0add13360a88275102d103e219894287ff0aac67d891a856b399c60640f393522f7c284895d17a6158420780f316122e7c66d841281e714245e983ff0a061584266840f01e60ad233bc9010f8220f2004ca6116f6243400441178652045a15acbdd17a22ffc347895d147a2ddc5cf8de718c20c1420986d11b762be470a88e514ba298425986df114e2c3c15a84f11abd140e5e9840f18f22f421ffc3ff1a1513362078bd317a22e7c66d8a41136d104e57985cd0f8a0c3a207c50900910ece04f87c2875329446b2435d881e0eca086c95d17522bb2079cbe717aa034c5e7828907fe14245ef80490a2e2f642ae8551021a15442ae8bd501a60a245ee829117a2314c1a389370842104c5ad827d099a2f742428bd1179a0a5c34780f30822140c587410d821a2f74242811717aa0ea46088be115062f32086c10d04fa2f345ee8291090a2ee42198297082104365ee8485022e15442ae8bd501a62f3c148821d079a304449a89bb06ba10440868cfe899b2f742428d5f099a19da4ddcbd501a62f3c144827b17c202cc4dd4be797a62f443e0883b120220f646d8dd28f470264090476797a2228c41e87670f452c9e5938bd08fa72f4c480883b156d086610c82cb0fa505760ae898897c32f541e68eb4978b0f5c17f40dd808a0372346c68d1c1906d60da82170c4910c67d68430950b031c542476f8ede2f325ddc71b08610ffe28483fe977303246194bb599ce3d2a5d6cec3102d2e4610c87d2964f1a3c46d81d6956f2f4c3c388a3156d1ac623a8be08947128c358460398fe180a585c00717d52086410825895df36cc3198db0959b1a2c4fc89d28edf17045dd46c58ede198a076c6c501d928c65e680c3146115e641d893f10f110ae3ba857887b70f6c215424997aa212446d87e082f309240bc4ab78c0631fc4894823981a38c2410c82110462faa559ca510c8e2ed2553c31918652a8601e8b5307992a16144818b193529b615c86a894b33d844a243a797aa0e9c1d480e31d6d295604e876487ff2e7c1ff478d927e1e8a1ffc049179e3aac672878d14fa2f4462683ff17a51e36753895d0d9a1b443408ab28a2f145c3c64a459e522832518c09f024103ce0798bdc9417015403d441188222f723fecf9d1f611e365e8878d14161ff2517caa11cc1283620386dd1e7e1f8a300d0230c01282e2fa8ce50f821cac2f989ff90922ccc6f5478d8ffa17d43698ea68c5320ec6804619947a186463d878c849339d45e982490c5234da429c6d312ca258c6f646cb8d96214a458ce6f1c691ff60248bd117aa33942f985f51d4e1b4436687fd125a3a7a34ece891d161a7445884b28ffb17cc2fa8ea70da21b344ae8b5b1d3e1ff408949d5982213da4e6cb7714f5173e71a85cf1c6d26de6268c6112ca23ba3fecc450d1e27546d34117874e293a089c113022e26da193c10f17cd003e008800f064d0bfe3fe82fe86670ccc17f434d8ffa0d322d6c3330699103e2d6840e87b716b41ed48299bb220a24c0cdd91f1125166ec8f8685cb0b946ee42cd859a37721ebceaf07ad24867208dda8b97172c5ef465f8cbe2f4a48ac1fb1241242e7598bde91df331466448c9984e317a455cca11bc506ce0d98bda8f0734743c1489d94162f6a44acec917b520ae4158bda8ccf199c5ea48379a122f6a407cce11be11fae1098cb68f9b29645ea479f87e617241c3845f01360bf41f547858022321a379c8ef0de50a462ed8290818b20f4634402f818a00ba3acc90b17b51d0e4af88c88723121c1c845678ace2f7a0dec9af03791c6e38d89fe81d701f4075403d832a00f217dc21305f5140e4fd848081e704ac0968b5f01e60fdc2818c268e832f345af8b0a8e2b24043a04713979a04a45dc47118cb6245235bc7071a661ada176c2ed0f091416282901e8de729545b24239920220ec468406f846201bc11c413182622f32076c0ed04291a56109829f0de5199e41d89448cc3262465889808af71b34368824e86af0d5c1ac8118860b29445818304899f11ec65143ff82e62f321adcbd5053e084c48d430591de2d920e0cb9f037328f44ae8a3282e72f542f982131a4903d64ed8db4819b28bc518404997be01242af8bd880932f7c02482fd17b101265ef80cd01ea06e45e88ec51d560d6c1828c59070e01244248b5b15162a244e381730f822e8442489010dce182a0b9cbd317b22f3405180c917ba2a345ad8c1702e62f3473b8635175905ce3478b0e80932f7c02482fd17b101261ad830507362f3c1cf8c1101ea0a246728bdf019a06e45e88ec51d562f7462c8387179a03243e08a8d10922d6c4e381730af633945e88bdf019a0d6c07a81b91d8a2a347558305179a07041cd839f174202645ec8bcf18220a243e08bdd0d2209340ad80491612257457641c1819a24041ad8305179e03d45e6866106b6) (ReplayFast.packedGroup 6 0xea61d48bda8cef20ec33b49ff93fe2f52314c62917a930666df8bda97232d1465e8b3e8f6330645e942cf87322e42061c317059d022606180888c072f4c30187b08bd30aac6a840d1865e03420cdc3310335127e5aa85e8822f127c08b46cb934a1b2a089c9bd0225310662087089ba3007400c82009b3f008c00f82009a0717241f04cf7937e2472371c5ab16b61b8c5ed8c631b3d1f4617380488c3322340e4426784ce0cb45ec460b89ae3052245c61917b50d5e3728b4284cf259c1ab826717aa2e7c1ac8bdd0916259c5cf826717aa0d645ee835717be182c5ef8a8d12ce10645ec8ce505fa21c44cc460b979e10845ec448b8d2e2c1c5e78bd917be1086194832f132e0ca44cc8c11130d106658387ab0b990d6653e8c8684cf1f045d4835708522f7c5ec82fd133210641338ce506b21cac54486e7179a0d2c155829f0c162f4220cc999065a1f041978d7b17ba21c44618bde86af2f646818ba908520d5c67b884917a10d5e210841908521f042458d7b17be0bf45ef8bcd014237742e48bdd12ce1f44672835706160aac14f8a8915161b9c3058bd08fa3305c00a801310d6137403a80790fa208945884d03814210645ea8e6517b2340c5e6805511f9340e5ea8cdd01421064213842108522e7c6818bdf0b92377403a8dd11af62f7460b886b06b223f2732c4270852259c5468015001a2e7c34b8b07179e34845e64dd1802a00345ea87c71ba22f32681c2fd17bd122e3e08ba9083210842148967151a0afc2458bdd19ca2f645ef832f1186121463185c905fa028426f83df07d605a44da8d0319ee21245e84d0389ae2f6c6568bd099ef02845e68cf705560a7c6814e5586d200d41af4e53979a028c67b4e498ca621aa6dbca7d1b9519be0bb8db685a70b9c169866f17b539065ec850705fa0da25d9cce515e123ce5d988f48e8f23cc3a34deb97aa21246f54c75861e29f45ef825d18ea2f726ecc4651bb130b65ef875d185a138a533cbcf0c7a2c1c720476185be309a391cbd116b2299a1dcc72317a10ed61da83b90ec104fe09f8ea3027a14da721cbcf17a21ddc42088f10d5e253c49f4b41979e23a45a04d0f9a1e2f52720c76b15c5387e5e6846500be1df270ecbdd0906250c2b64d09890617dc1968d088e471a243914dd1853e265c13b4d8d968a1acc2d58d8c993f0b5c261473f84b219cc70f460b8e7e327c3054be5811a2f922ffcbd90abe017c2ff8d1a8ef32f3c29c8778996f29f46e84afd974a26d465b8cc315f934ee5ab8d3a8e172f444248bd10eee23643854b91811a2e425c1c2cb170538363bb8b590ea50b3e17c82ce9bf32a340f04d2b802e004423a85c107bd05160a281470ce533fe2368461145932665e88bdb16b6241c3478c990da21b3458c4c8795fe1a5a47ace23179e383c3978e5483c334ac26e41d983c2076418446e997be16fc374486b97be33fc129453597ba094c16e8534809b02ec02688f4842f2f6c51e8bdd16ae2c4c6df8837042d11067218bdf10d6321c22044e597be094c29b84e49beb3ebc3044d2797ba0b846934bab97562f4236fc6df17a134f64d48bdb05be34f26f3cde717a137c64ae8b968c5f019c3174ded84a611541798c068e9b1cdc3a6440197b626a42004de78be20922044c091011135ae5ee8533137335ac5ee48f593722f323d1cbcd024e1e8a36fc84911b21af2106c1610eee072a105c20d041512be36f84ae83c723d40f182588bff31441b043e592722bfc2ff406b80ea01ac1f2406d80f201b41f243c7833a323a1e2cbdb078e0f126f1ce671b5a3a0c4e24b6392ba2d8a4eacbd505122752039c01f0032026426b83e480e301c408d807900e60f12038c06b00e20f126efcbd111d237d2386c68f14821c326eec5c907d5376e1a08b789bb32f34126873300b61df26e4cb09160e072a6e2cbd905fa117c68d809f1331369e22f8d9985fa351a6bdc9671b8d358e6a28e4e9a772e944d48b3e908f10e45dc467d908e19f2585cb0115d52b365e6846501be34ea504ca5115991a2e50183fb14122c2a0ddc68b03761c32602cbcd024e30120e4c1c9179d18c6528863098ab2f641b08c5506cd22f65ed89ab11790ace1c082b29abf15945cf8b3e840308043978bce9aa3029408c4af783ee212427045fd979a017c2fe804b15ed34f663783ef177d34de26b8bbe9403150c5004d338bc617b45f44d2197aa0a7c4cb891a85372f3429b894300a60a6c09b83369a1b14e45584d098a662ac2680c019003600743704cff8a6e0bcc3ae4cfb88be015c02e834116a10cfe235833e99e31a1469e4ced8ca219fa303c13912850dee1c2837a815b02b426045fd979a017c30385fd066d16ee23185bb0e59335e04f82309377165459f49b7873626da1b6c36d13753326306882c997f063c44681ee8e9b066c12642a791b21ddc3a64295852a0a9a4ddc2f106d11dce40d8750842f24e45ab89bb042e192443b87728ad72c4c3bb856a997321245d2850a8edb2f74589876d150e15aa65bc855197132d65ee8663960229f43314cb188da11942e94ca1909232fa64dce5304a5321e2db902298ff094c22a805706d528465ef900f0b6e284263dc62d042d2ff65ef85bd1aa10ab65e6805f055a2ff2634c12d090113960b384e498bf059c0f74c5d9752333c51a45b98b722fa262ccbdf0b7a))) (q (q (ReplayFast.packedGroup 6 0x2d741958a7d19550c2e0158bdd0b922f4c2de85cb0d662f42135c9671612144c34b406580562f74682883319ca155453e87c10616258c4b28a190b2a019459f8bd101ee3414236826b0cee0f145e6483390662f34617887117a619dc5e840e781be2f32032cb5917a1018e031806501cd3b4e5a8875c99d733ac5ee4ed197be0bcc2768c2c8b4726d46378d928a930a2c2ee85490b4520364068f3f1e951cc64cc87309aff16f46bf4ca9948e1b4c5d286270c4632a2714c24d08ea38a2695c46b01460bdc69546a98d4e1aa2302c60505723672302c7090c0a3b4c5e989011da13b4e384860503ee084c5e887c116f72ea45bd44b9896212e40e44ed18f8207dc41e8bd09d9f049c04c812499572ea448c4c1f8046007469b8bda8e2f32ac38b417982f238c2302cbd51d4218147184959933e307a0edc1db12b102e605c80bf07d13b367158e3e977f2f6c15d8bbe9c4f389c5e9406b871601aa74bc0a50d422f342358c5682b312240ac48cf9202233a3b2c08d0ec9352e2e48bde85b7008c00e82da9a371214627440f887e103a1fec3fd1bb933365e684611a9518965ed899f0c49251e3288ccc83a725745e78b0703a524ae18d86d88f2f251c4958796878b036c06b8bd3078a028c0b68b2499db3a0474b4cbb9caa2d4261fcb0719d92d8e67186d719762d8a513c95d0a7d24664ae8c868ed31e1c3b441d3948e19440e98919187d20ce5ef802b17ba2f3406d80d7195e20ca4ddcba112ce258c4b2835f1376042c5134833974a1f046ff436797b20d9c1b08ce51a35116622c83ed182920be419882e8c170e1c3054cb7974232da764c45f06d92e164b28d5e8bb3259c6ec410b820e042c62b40fd81fa29044b282c501990f165e985c117090c5658085d880d72f6c26b825300d60f1216dc4d705b60c52761c9a91d852bd657f8af49d8729040664a3b9476033268dc96706363302682cbcd194e037c5d48b6298472f745e88b59179e2c046df88d91845063617b818c96f3015c0fa81ee81ef2f3406f80f696bb2f6417c8d1a945b3b0c5e7489380aa0d823bfcbd110921aaa07bc95d01ed1bae43f83588a8f2f6479f8151104d14fe5168cbb145513ee3bb87e68853172c682402b80562f3406d80d711862f7a1d6cbd117b626a45ad866e871f2d3c5b6897884e329442a3425f96261ddc57140f7948e329c5d486d7197628b2015cbcd005621245e8402b80562f4205bc5a5096900ae5ef825f08522ea436b8ca716c632ec1c7846d12ce291c3138623075a035c015827104d6236c41e80f7049a02dc5bc867717a503de07b86eb0efe14fa12fcbcd01ae036c27d8bdb17b2097c449824c929b253458d85d88db314c4557425f979a329c12f826b1d922ea45e88849115a2f7c37589010db105660ac8b5c9d932f3413582711d9a30bc7648bde9d9b2f6427d889317b51b5e4ae86d694d314c453440f7930e03dc5e94ec9979e261c5e9867717a1102e2d585a517210f065ed85a708160f0237ac2e10de93b1e16b89b6919b2f6c1c388cc8a1314c428485269d8719443a542ed85a20bb275dc647199513ee27d8bcc9d7316ac4e344fb81be395a164c965059113d65e788d914c513ce27984f509f62d7a5c6cb8d17b93ade17e8bde995732ac4c24dff92ba371a5b5c9291bfd21965ed85ab16b22dac53545bb9b4a21942dd4c25984a315a2a6cbdf0a9a13a46164eb397be155424b87dc9d5f0e2c26b83ea9887310c12684751d5b0b5471044b58b7a12d26e1c02100462f6418d845505e61554603494397ba12144a184c69ae705ac2b34be3979e194453145bb8e3a2f8c5e980031ae6094a2acc2a10ab216ea6d5cbcf1b86272a067c0af1b5500ee067803b078d20be4178de9040131164b189651c49042608481050e3e3112302c213056b2f4472e82b4851b0a343024ea997aa0654677475f97ba056c244875e9c6f29f471b49cb979e1eac50b89ca8f5b2f445ad868f0f593a8e5ed843914dd386e14f8e1a9d3f267c0dc4e998556240413d4e8384363752738c8771b9539be2de838b153539961c58b3e9c6f2d645c84091811602443b24e358cb21d82272cbdf0906155c50784e51799383657c88a689cb18dc272847700a7014c091446f88de1cb20c7c53908f2063a4c4ccab1311156e39b855a9bb32f6423582fd1a3529365ef8483149936fe5ee8777160208126bdcbdf0b7e121460b4ad595aa094a270cbd518221382611c70b0eee308c6bd4d1987720962462c1f70b2e2cf23d9c7b311891ace53e86b2992b0bf423583ea8ec32f7412985370ec1211e2d585a51a3121162e488448e630e4c423466f97b61b4c52088db0d1e19bc39845b997ba14cc32c45af8b5e16e256dcb0d195921c65ef82fd10e1063e0c78a6891e71a9c47940e195b603845e7485585fa340a07bc85501ed316e6728555192930de6178b7a8c3f23c446d861e85cb0b9471a82cd05c638447078c371c6d039e67180e6895f12bc5ed404d809a2f32533cdd917990f1e00883c6846b2f7c5e98169046a02c44e8491992322f3a2bcc14f0af10e9e62d83a690a732cc42949cd936a2732099c13314cd2e0e2428bde931b26345c14d7b9c1a2f72039c9b518de26a40398bda95a32e945684d5191b62f4265ec32d1af50db61b68bd8867f0cfc5ec4b7b96f62f52346c68d17b5) (ReplayFast.packedGroup 6 0x2f12017c0dd015a01345898b590eee031c2fc8c350be203b463789a9137a26fc5ed8929089609845a285cb005e2364128826d131a011c07d8127025223fc7138d56805f3a8413980dd015a17e40268b590be230d407689bd137e24a41308b4513522f6c063829f005e0ad44408bdf0d5e0c844cb8280856b03740568c35005e01345ac80ed014626a45ed8087053e2f7c1908ee1049909ce6ce82b9064a0b3477683331d0e33b472e8e6a84c32c4c06381f71082212468e8bd30c920a7c147828081db17c461a85f9018e2ad44278dcb03ee2f4c14f8371050223c45f140cb9d0e0cca026cb9f018e037472e804d015a032c0fb88490df225447508ed51c1e39ac77782e304c1032e3f68bdd0196367415c8325059a39ac3f9807301da0c9428986d311a6201c5c740ed9bc62f1405681970512011446c85311cba031c73382b50fd61cf465c820f04222f6c23c844b05c21b4c1a288cf1cea39f47498ec117b1032e3f68ea11daa39ac3f983331d0e33b46f1829f121a383c62086a680e739743f68d9d05720c941668e6b0fe6383c6208de305fe0f5c07688f50da6234c4038b8e809b397406e80c7009a3a84056807303ee21045e98e75053e0dc470782e3059a3bb473583331d023a1c45b8c4105723672039c0dd1cba01340568c350bee00bc2f88ba700e62574655407397b22f742858bdb05c2112c2358073011a027c5358429184901ce5ec8bdd1d42124466f827308d62f74247831b05c2112c29880450512327c0ad8345112e10a42b680cb039e0dcc0398a2484e7383c17182cd1dda39ac1998e871bc63104353402f805e2f62130c51302b30f1419940ad8f560b72026c0dd17ba0e2438487a705ba17c465c8bdb05c2112c2fb853117420984136827311b221245f289f517be0c844ae804d17ba02b40ac8897085209344de89bf1c4e09745b5404d809a17241858bd3137a335c3738238809b2f7c72e87ed1b3a0ae419282cd1cd61fcc06384e50a26378c17f83d7056a03b405188f50da6261c72c8a4719fe0132384c7a705ba17c465c8bdb04da09cc5f28491005e2f621c4c7a705ba17dc5d08c6f12ba2e5a16ecb07038b2e7c4ae8aea81bb037438482b91b39037606e8ea11c220b8c16689c51cda0ccc7438e5d1bc5037606e8e1105c60b340f98e7317a63be4384838905fe0ad41eb40dd90922f3c1448045018e2f64606803d174a03740e282dd032e14e43f5831b1d9a1cf45b48bdb132e11542258bf2838b2f745ef85a3045a2f3c01e80c7038a10f41a08aa6838b25745d28b9681bb2f6460680dd17be09cc5d288490b4607145ee8b5905ba29f455a46e188d6024a16ec7c11bfd07165e78289008a15140e28b6908aa341c5cb8d9b17b6259c225834481bb09cc5d28bcf051217dc3e08dff17be2f745ec8319179e01142a28b690dc2115416e80dc9df70ae41924ef98572367277bce6d1cd21c1277ac16f19e933b65e98e730e3a33b2779c127011e03ea778cba511b220ec36988ce9ddf002c3f98e5d1cd527160058e6d0fe50e267368e81138906361c4818c9ddb002c5d587f29dd70ae46ce4ee9861e2daa5d5ce5d1cd507ce7398bd300161fdc3f9871d1cbe39aa0e4c1f3039105560b5815490b72f443478baa8fc7216c20a87e28a33339428c85cc9cb3291c369853e9a1f24046874c9f9ad61d3250ac1711ba911065ee8ffd2002285436185b508820d72618cbdb07de2f1a5c0cc9f17b917565e6805f1cb117165ed82a30036096420285d481272f4c5e680a3053e389c5c0408b8116024c1ca8211186113e62e284f8981b2f34063829f18193b9e5708c449a6f2f3406387128e972f6c1c58d36808f011c022874a9dcb0c3c7054bf99bce2fe2771c749036900d601a805900953b8610786749dbf2f34051846b0c2601e442a4b6b849e1dac5b546dd8dba3cfc3f14bb9887a2ee276ec55d09f13b6e109824917a13b662af833c9daf2f6c4d188389477297451d4ae5811a2b9276ac2cd064a1a9a766cba51b9d393600a80131c99325e0b88c59992e3162183cbdf02d213bc1834987932e261c1264ebd97be32bc555458b96ee162c59e4eab8bee0822539ca730e1d386647888d904f9373623280df072610b26e3c3db0bf20d726b7c455180d34866728061067934165458a8915c2386208fcbcd08c2047a66bc7890a2122d60a788b4995726d46018d4f13d22cf252ac99714a92d764d18ca086132f3c5808308969b3cfc5ec880d104e384c6394a1b93323952252c12900aa04921e3c4a5049a1cdc01c83c6867b2f6422f833c937704a401f80fa91e70b9c4c148e19d52348246bc5cb16ee335a419c0c9053e20cc0ca82809067032414f8281032230442388a1a8c572dbc5a642d385aa0b4c5ee40bf87de02fc0248bda8b2b065c30b43e787ce131405285cb0e05144e711872f1d990f166f18e8686bf2bfc497862a8617172c2c08b3c838f0a5c75e410b97ba120c3294107948e188a016c02d0066071a073c8f30d8d00460088bde80cb235c4708bea80c735bc1b5402b981e0daa008cba9002200ac5ee85551d5500461e2830b01ee01946e682fd00562f74682846d0f82039c00889670656371a008ca7d002e004400a8ca71caa0d7c031810b020e2f6c71489a913762fb2031c011002a018a1e2c06500562f74682846d179a)) (q (ReplayFast.packedGroup 6 0x645ef8555090621c42e482fd060e2f6c24784d7179a11ac3efc3eb071a19e23ddc46d08be28ca393c46b0d250d460fb82131c162f4213bc1610eee2f742d28350833f2f3c5898a2c833b1eec3ef4053979a04a4029402597be0e1c5ed839d0742067c0128bdd14fa2d5c0ce81f7173e220a0cec39b073e2f540ce80df054a0e841ce872704ee2aec4274025833e1fd467a816700491fd63fa839b073e067c5ea819d01be0a941c38bdb073a0e842e58805157635645e8480584ee07dc5e88b5b138d1fd60cf855f151a283c0128cf500be067c5ea846b01be0f544ab40258abe0bf41cf805f08d605ac012899906d5067e0cf838717b60e741d087f5073a2e841c38bdb07422a3418185cb19422f423facec517a1067e1cf805f067900965cf816b06820e6c399899917aa067c01282a504ba0e741d0816f17a6157c17e805f08d61fd41c38bdb16b62f423fac84f151a0c3c54488591b2e21ac53b809907c2303c092447988f238fc4908c390d511fb632085348e4338fc39082b88fcf2f6418c8ec88f672f6c1c38a9c8933126417c8aa88ef32f7c2aa8c2c81571de40558bb08f4b017c40547978b7a0bf473c477f85fa11ac33c42a7854e2f3a33ccbd90e6e19e4126474791d22f8a39ec6a91c8d0d0e02f83428e171b3467e470997a21a3c5b38dde8dc7194452389848dbf155c65f44c7898e311c26146d99cfa2bca363cef517bd1b064d481b88d5f37945ed42b9857238fc4908c3914d91a9e77d8e2b1242144c7088a6c8d4b2f6c49c8b670d4a1d62026c7ed0099032e26484e50fe633b4065406b80d62f6a15ecefb057919fe7b189448cdf3d8c4c046699ec620a22fccce7101916566738f4c8a9331cc406451998e63d3227ace951c610b961728e6c80170b9400542cd859a39aa272c2cd1cd91326166800a81c30384363449181c239a223cc6a70d810c96353832485730ae436040938296024a237cd1d1dd10f9e60a83e688931e5c12743d795aa2f6219ecc2b17b20cf40b58998878b30444c341dd801a29520edc5f31b9904260ee81da81ff03fc08443898cde2f421b8c53b18850ce63718bdc866b1e9c47b88d511a10cce3e08d0e864332cc77343158f4a335a185c32d1d550bc65e980a318cd0b6e18c8bb8856b2dec5ea428396b62192139c3171d5902de1c580b684c329f418a4251855211ba10ac4951d0507ce6598c44835b386c5e6403b863a00ea0d2c38d17c906864298bd48313172c0d24155831205520c7c9670a3105661cf8e4c828f11242a4413385e20b6a08acb05172a292c3a340ed951a231206ec115026503560a388b48127285c3b887e680e72e846db402f849200bc5e6404d8fe60562023c2890b2900be017809317be0374026807301aa29f45ee8bd9160e2a245458cc50f562a34063854b0846011c75080ed031e00f45ee85450512030c063829f0b46265c58f8833035a30445ed86e3143a1a3c43982e70671063e7078e5d05c60b340058e6b0fe60ccc7438de318823baa076cea117be376471182e503e60ccc7438ced1cba39aa026c0d5005e024c53e8bdd17be03745ec8b0715122a2c66287ab00e62a34063854b008e3a84026895d005e2f7c5ec85a31a9d01366ec8e2305ca07cc1998e8719da3974735404799ca212402686e71b3a15144698807008d03560178a7d17ba03745ec8b0715122a2c66287ab151a031c4b38319066a14640268ea117b23b5406a81f306663a1c6768e5d1cd503565ef85a31a9d024e06e80730bee17e406a826d0125035607680d5064a0b347508eed06663a1c0c78ced1cba39aa0c7c2ad17b103b606e80d5064a388c17280ed00e617dc2fc80dd04da024a076cea11dda0ccc74385131cda39746f140d585723672049c8ff012626d406a409381aa31bc049846b17b1024e5e980c7012617245ef40d592ba2e5a023ce2305ca0ae41928513138a011a039c02f01ba03b406a8e0f00e6037401780ed01aa2a344ae87a7109223645d28a8b14fa2a245838bdf17ba1b9c46988050fea201c3d9867f021a15944be81a114d20c8c682407380e6310415c8d9c81ab031c144818b13262a145678ba511b21e9c0c58289151a2a2c5448b0717be035446988cf100e2f4c086820f0422063a076c02f151a037406380ed042a00bc54680dd018e0a240cb8af704a21e9c46c8ba50da623fc3348bd3041e084423c8a7d17be2f7436c8bd884a303740398513064a0ae46ce4215998a2a2c53e8a8912ba2f645ee84190a8a339402680730a260c9415c8d9c81db388c1728e0f05c6144c4e28073174a367415c8046809b2f7c42488d90dce234c467846b05562f4c5f087130b463b4412985371af6305c26485cb1685011e47a8ef705fe0f5c10a88ff1ce900be06e804d015a00bc023807301da031c0d082a5132609ec4788be281db144c06e802f008e3b5475080ad018e0b8c7078289032e3bb430b83331d0e2eac67640739daa3a844e28e6d06663a1c72e8de2808f037477880dd1b3a0ae419282cd015a2f4c73a8eef008e065c0d0851301d9011e14f8ba501ba2364424802f015a01345ac8777018e1b7c385877f0596011c5d28849051201ca023c283042634ec6e58bdb18de112c3bb8b130f4e2364023865101f613d427d8b17024e04a440f881b1aae073c0af8d4881db23d47368dad042a) (ReplayFast.packedGroup 6 0x218629b88c887b721841ed485f9b52217a340c95514a919fe52c867f121a1a0252ac85d1926292e4318da906ba217e813885e948721746d483db90c6409c1ed885f8d861b5220bc41710bd28b620b901891ff2f5c42f48359f3a3eca3fbcf9b1069132626487f68017002c3fb47f389921fca45cc00b0fe5218e82c88628e53416439446d5a0b21b52115ca29045628aa417c8ff17b51cb64178bde8d6322e45ee44ff8b9613fa263cbdd09de131c04289d0829f0034358407998e201e2049c14f0125154e2a9872c8deb1bd45ed47958f2a2f6a477c84111dd28963668cf69257380c5ea41dd81ae0772081c483125503fe08180fe86732d6419c444f8bc2113a098c33102611c2e4d5870a943f131c5ee449989322f7a199c33317a9063618b818c842b064410a403b801a00ea46ac8d517b1124623c849091eb30fc5e748d7872a287a3a4c3dd0e9114d6001853516422c24703474997be157c47a44a985be12a215ec2bd1c7d08863a4822090e7151443943c188aa0dbc04783c08db3121c461899711ad125624a8bdc8cd72f4c739871d0db10ace29e82b2858319ac1604a1797b626a43ac452f81220932227c52f0b52113c146472d8b861cb23dac6d30f6a074a4f6c46b00be3b3a1a1c09f0685274e4808ca8939b0f3405b487586ee094a417c25305ea3b4a3c7c16b06051a06417882289470b9c251466f97ba22f45ed893916ce28f457f8681058a3b8a30cc34317990ac67c782b0895312b425486188b63117c18c8d42856321d41588f9a882b3e3c41a882d1f3618547bc832085630ac4337414b9ce62f4c5608e610f1e10540a585b0938b12840ab49918a7a2d7a1f1c09b07e60f8a2eacbd9132221243e082b500221752441c39d0742220a490c5f3124126965ef84891ae5264e3e08238932319dc5e947dd97be12143ee498d98de39924c3ce4f118526061c384611ae9255e5ed82df15363ae460f40d59d1603547444023804600840a8490d829a053c40b46798032006c0a84175909224320aec17502b9182633c8608883b2f6c7bd8615083916c609a8bac8b3716c42cd48a191421e6a4a8c6e719d122e654f88b88f2b1a1c4d28b0e83c71e5410281e2899f267c26749459db22f62490c485124124a65ad89a313a51b7636e8f828e4338ac390490d974238da25fc5a7097d1ab65d4890c823324fc35640d9979a11944cc80d9023124861c985a5189d1ab6356825891a73984337411980d204623c7ce611582264446940f7994e03dc3c7490d92ba396247fcd691c6923d6605886a91df2d644e643c397b6112c04683c291ab2ed433f43219e660c82417c82f1c951b1e5ef85c90d8d0a6e5e6853702720a6a469c6b9082923462498ec686431654190488595ca09320cfc19f179d1b1619184351109067e3bb819e858b2f745b389ab058a1a043624495892a26e21e5cbdb05c216941e545ff97b20bf423585fe87872f6c17085a50785233e10e821b0e6d091609d82448a432a343e3852115d1201e58485330d2d1afe711832b0d7e201a462c9a9169122de1c98435154d19fe52c8acb0cfd22d632783d88c23267c3084853979a2f4c04b8852910311b4389487385c20d12432c4231b25216e26b838707d5155e5ef855714991dfe5ec85550efd21666768e5f1bc5146679985188f4b01843d248539a46184a419cbcd054a2e6a414c64104a5064e38381930f6120363ab86890e0d201634d87b08feb087458a47e197a2212442d44079e6a101a3efc38d1b011c6e0708e47026a22c2353cbd5050230d413e42ef849a11c417740cf819e00cc09046799f1e1c6a334c5bd1b3105460a88bd88bbf0ac4334452797be13bc293454d88f2144c708452782d2137a1fcc2fd0b9211ac6c442f385e638ba195ce230d4d0c8633f82b19e7e3d1a138c36518a60d82112cbcd08ca1c4a0accbcd01460c4a050cbcd00b60d2a03ccbd117b61a3c5ad864d0c8e0d3a03ac62d04e2093a031cbdf05fa155405084830ef201d429b8079179a11ac02a80a300c504c60d48050814301e45ef848305fa01d42aa87790a6e21c4195873701422f34235829f185e0c4a07ac05506d501e65ea8bdf05fa120c3bc80750a6e15545e6846b1caa2f344b3832d174a168c5cb40758a4e01f45ef85c906422f543e08ba9013601d46708d51175e07dc3f0407581ea2f7c5e682b10a4e01e403a85c908be099c3ef87f50136120c555855505fa21c42a68131023e04841fc822500b6177c4d48159068209345f389b714860b9c6b28bd08a4f03d422f809b17be17242aa848310e20bf41f5839b073e19e45e6432181ea117c04d8bdf05fa0c8466e839f00ea3772190c0f517be1554241887105fa1de42fb82670642149c25889b7179a0a7c53343218fea03d45ef89a908be1f7c04d8555090621c417e88cb035237744f6807519ba09344db82e709162f4207ac80d0fea0c844cf8a41100a2e7c5e6846b0fbe026c5ef835110522f3404d807717a2304c5ad868f01ea3222414cc67189a2f42406c24917a1201657088ee86431fd404d8bdf0aaa0bf424188710b922f34235885500f220145cf880d182633845f6832117a120361248bd0900f392c5568490900b2f342aa8d2b1cf219e23efcbdf0906172417e8307091e026c2aa8871179a006426b855505fa11ac3ef47f58136))))) (q (q (q (ReplayFast.packedGroup 6 0x353a02bc3250a99014e17a8252807726f43e54039936a3572010cb770071006e01d82ad173e014c5ee801b1b9e35c42ea8bd50512062c5678e56803717545ea801b17b6021c5ec803b17be1cd40b785c900ae1264010405780a62f7453e8b9f12ba321a029cbd90d8e006a01cc9a31685006e1568bd30036014c5ec8bdf055a2f4c00d88410baa2f5401c8cf502ce382c54686370605014e6858bdc80732e7c1568bd3003621042e58dbc8043126c1e3401b8baa2f545ec801b003e0084181401b855a00e45ee8a7d17a621045cf8bdf17b638dc5ac8d45131a006c54d8bcc803717545ea8bd906060ab45e9884100722f7453e8b9f16b22f7c6a286b317b20bf42af85d517aa00ec144818b003607c40b381e109fe2bfc3a9820d0a1a246201cc05712ba014c01c8b2f1a9d00e65ec8053007625745cf805d17be172c67a816702d62f6c17e8bd3108217545ea82890316007431b8bbd09060ddc01c848307de0bf463789bf137a34f453a8abf0b4e16a425384ab08d2072201cc89718621f7c01c80ad03aa073202ecbdf17b2014c2e58cf502ce17545ea830280a72f4c1568b9f0d6607bc5ec803b17b62f7c2af88410baa2f5402e8a8d141e034400e8761113631bc02940d197b22f7c2af805d151a283c2ea8bd5060501765ec803b17b625745cf82ad17a621042ea8bd50512062c6ac8d111a7a22341818bdf0036059c2ab829480af2f6401d8bdb173e2f7c1568bd3108217545ea82890316034c21c80d11a120e1c4ae805d070e117c5ef839101a210e417e855f0b9629d467a83ef02d6059c1268253011a00fc02b82bf01f50176359805d151a230c5a28d5904c6023425e89bd157e12a215fc05904e101765ef855f141e017214ac15f1b921a5a0f7cbd9057e2a344da833c80bb2f7c17e8bdb00ba07bc1a48057177907d65e682a51c3d07be5ed8bdd17be0e4406884390abe17545ea8289031609c41f181f5007e0df41c0805918da0234126816b02b6138c0f78c0909d6150c14a43e397ba2f6c5ef853704a61d8427180c1113605ac6378884857f0ab41d08bd2853b3e3c30a868083cf2ddc2bf8d58834726e4238403b80762a3415681e703e617545ea846317ba2e7c0f382ad179e26a44a58bd3053a2d6401d8a8d167e2c043bb85d9034613e20f3c95d08c60ab45ee8b59179e1ddc65a892f17be079c0b785d517aa0a745ed803b151a2c043a98bd90abe2e7c0d184f9172222645a28a9918de0bf41f184ff00ae07bc15f80670a3e175a27cca8d03ee21445fb851d0ff5079e5cf82ad08c62f745ac803b151a2f4c5e78777196a213c0f38b01137e18f4571446380762f7c2418a8d179e02b2102c4630bda13e208cc25d19ba230a01dc03b17a61cd45ec403b979e00ec5ee877716b22c0453e8753040a32d430c81e7137e18f442081188c332e7c01d82ad17ba2d645e7877714fa2c0444c8851109a333c3d585830ff21d443248a96870b0dcc6d0403b8baa2f545ef8bd90e6a157c5e98a0f108200ec5ad89a9138e18dc181403b97b217545ea803b070a26d4637805287ab29f4585405397be157c5e682a500a50e164ae8d4f17be157c507873517a617544208b9f17aa23b431b8302867b2f7c2af8a0f0baa2f545e68303018e0a9431b874907aa1862181cbcd018e11dc41942efa002409c50887290d761b546e3403b855a0bbc5ec873517a631e44208bdf0abe283c17e845f16b62f3c01d8b07135225744e383030eba05ac67d833d06c2098c1cf8ee516a219241c2892287b740bc1ed42ef97b617545ea8bd9061625745e787ab08321fe416fc7fd179d01765ef855f141e0bf422f8bdb0872290c72a89450a6e094c751805d134a0b7c04682ee8ffb23a447a478f9062398432a87fc87432ddc4ab403b8baa2f541568a67198a2f7c42f8b5b17b2117c01d83190e6a0bf42af8bd3141e210463c83a1055a1cd45e988410c6e172c6de43a198fe0e846d389a9138d0e865ef83a10682271c3c7485f887a2f6c5218bd908be0c6452a47fd90ba3e0c43187fd10bd0bd617a8bbc94cf0ab45ec8a6714d61cd45e94a6b9082382a533c31908be10f45ed8a4314ab2f7c17e855f141e31fc276813294872f6c1c389f4947f1b444ac49ed960e21fc34b4957973e26d46ac466385ce0b845ee877716b2198a1bcca7d1c6e3344585405397b62f7c17e84cb141e2f34063846b13da017c0298b9b06c21cb41298a5506f2170c2d48b5e8e931cd45e9884117be17545ea8bcd018e27b402986190e922f34029895704a51a064168680929f10c42048a4290bf0d74649885e91d71b541ae460195fe0b122d0c22d06e10a362d0828c882f36a481386c310622cd432a9001082e404c30041d9972a07623f2d02f0d8518ee45387b08bb32f7453f87e489ef192414741d9947e23ac5b24119979e23a40ec894f02310ab62ea8bcd0c762f3c5338bdd16b229f46df82ad0baa2f3431d8bcf16022f5415280c70bb213dc3d58e42855b2f4c1568bd88bb329f45cf8b01034617645ef43c197b60b8422583c094cf17545e68bd5054a031c0298a6717b11fb658389ca8d031954340422597ba15143f640c9979a032411244a989522f3a534c88d18be094a533cbdf0abe2f343ee846b180a14da1abc57306ad292e42e8a4a94ab2f7c29b836109c6059c1298c0f178d) (q (ReplayFast.packedGroup 6 0x53601a8bd1029a2f3c4748a510d1e129c6dd8074829b2f545e98bd1108200d4528868f029a31345bb8a8900ba17cc1ff8ab7123e336c63082c70da2212c23d8259126624a20a6cbd517a200d44d48a510d1e297c0a68de7085e2f744ae853317be342405b8e57064e043c5e68c99074d053601a89a914be2f545e88b5b17a629443478bdf0b7a0bf44ae8393090a126c5e8803516b62f4c5ef868f14a2297c17e83930b6e12144ae900f060a40bc7398d87064a1c742648f291d4216b45ea884119c61b4436681c7179a36741878ffd118a2dd45b783c7015a1a5c79f8e1115f211e457784e510b212441e98e87104615245be8f33067a3d1c20a83a70aee163c2f986410cd23ee40a886551cc221741588c931b52409c36185b506ba391450890010c120b0c6d28e5d0299126e68a8907184217cc6d380b703f620e407981e110d6000c49f83ff11c510be4d4882b193a0e2c5ef83f513850e9e5ef848505fa16f45e9884116b626a4528868f016e246c0fd8839161e1abc15580f30ca639dc3c4876710d6197c5cc439390822d6c4d48bdd1056327453d838b07ea29d20a5ce61121a361c0a58e61004638ca03acbcf01ba19445838074800b04ec35c800514d10d7e0c883a684d7361c02b86bf1c9636cc6d881350eae22c20e3c93912ba2bfc35a86cd185100d65ed803504d610bc01a8de704d6071c5ed8bd10492059c0cb880f06be0e4a217cbf917b90e4e5ef83f917990d7e523895d0a7d0cb65e78651128e1fb2135cbdf065a2f741358bd517b600d42f880b6865b25740e3810717a22f4c5ed826b17aa00d42f88167065a065c5ac8841148e29f457f8bcd04fe1c8c47883b9171a19340bf835f1bdd0cb605b8bde83a72f3c31e81d284d72f4c33b8bd0838f00d45ed8bd10bde09ac5e684b5006a2f6c1358529006a17bc5ed86d317a2236c5e6826b065a0e4c0b38d8b0ab200440cb842f038e126c5ef452997f22f7225acd2502ce2fe45ee449b892e2ac4296859f0b3509ae01a8bdb17a209ac5e6419397a61a24452819287b319340bf88f9131109ae2f78bd30c52126c5e985ef065a0e4c2328a4701be257433b83d9192e076c21b842f1082065c0e383ff1236187c154826b065a0e4c2f78665091a14a42d7426b97ba2d6457f87231d6e0ee41f3826b057605242a7873f06d1126e0b38bdd016e2f7a1eccbd310822ddc4778bdd07b22f4c24d8bde87b32f3c3288b07128e0f644e5893f10090afe3d581d284d72f4c1358bdd09362f7a135c5ef14fa2d6457f8bdf1d6602dc35841678e8e2f3a01ac167179e09ac01a8bd517b617cc15f8bd102ce2f3c32888e914c50afe5ee80b717bd09ae02e80ac833f2f3c32888e9033e0d7c31e425f8d0616220b3c16704be2f6c5ef83f91799097e192825f00ba02b4708847909ca21640b38f3f057e2f741e380351d423ca45e88bd30e3a39cc26485ad17b616947fe8fb90c2a0e2c7c7902f1ef62f7c80784850b6e2f342358d910c8212d40a885470cd6208c135405d92ba017225ac4791cba399a15fc95d06b1097e5ed803517aa17cc12f8bdd016e2f7a12fca7d1231059e12f8a4712ba14fc36886cd061e12d45ef825f12ba0afc523853f0d9a1b44187816717ba0f1c5b18bcd006a0d6c5ea85810b1a0a7c2358bdb0b4a190418944b5815a2f3a189cbcd05fa028c0ac8eae857f097c4ae89b51806298452e8a470a7e1b34368830f17a2127c5e9884116ee1a5c57c88a713d61ec2135cf330642255430682be84bf00d45ea85f317b60e4c0b38bdd0b4a12d45ef416794fa2462025c25f179d00d65ed8bd10b8e2f4446d8bdb0d5a0e4c42487c101ee2f7c5e684650b162f742d2848502ce17546bd85bf124228843a2833313fe17942ed82ab0e56214c672876100aa0c4c01a804b013a09ac09c81370b5226622eacbdb17a21ab42c58bdf17ba2f4c31485f3016d171e1c58bdf179a364c33b8bd28b53056c4a1458b8f8237fa2c1ca5114fe2a04127847190fe3aea22bc35f049d10b6238843508590afe7a38c931cc20afa01bc037039910be22b842e8aaf1944492454d97b22f346e28acc86cb2f6417c831706c913d64ae8b070dc50ae66f68bd882cf2f3c46f87b481ab0ae47338d871cfa361427a80d502cd0d0e5e682a501ae0d0a088c53b0221147e06d80a08a3b2a2c18786d11c09143616687f289ff018440a44f98da63a9a1f1c37307c513ae6728cf312e5138e1318412897b348440a43639352353a088c05b0ac500d65e68055006a0d8a087c111021e1b4438c44ab891e2732217c42f085912a64d48cc515c20c9c56c830e894f1b3467842ad9f1e3e0c15882ac89373424199449981be22da234c7ab11ce206447a446385561e92212c7550b8d0bbe71182ee882f388c5e78e110d5205321f1c04310e50f1e5848dc086f70bf46c8837b11262ef21a4cdb31b6204d43ab8bac821b1f0457c8b1b02190cf654185df06ea2b0a181c16d08490bd61e28013108905367238aad02990bbe5e78e0f0e5e1cf215fce51082d07565e980a30cea0752156cf97129d0a565e6829f01be394a106c31f078907c65ee8ffd0b6e0bba0f7c30f0b1505366c3814d1c8d07563998e5283930e1c2fb86c4829b263c070871b029a1ae20b7cb010b0505ae58087ab15e1059e35c80e081a31a843d8405d9672) (ReplayFast.packedGroup 6 0xe3420dcbd316ee21045ea8bff136a291c5cf895d093e0e846a78a89055a11ac51a80df058e191c5308a5d0592212c030841b156e228c212441b83762f4c12c8a5715f2106a212c5e90f61106e45389eb0f610e3601a802917a62ffc36882ad861e0e82014cbd9009600a41568bcf0707018c0d8434988d6389c4298bc118ad0ab6014803517be2e7c4ae82ad17be00a45e688651a490ab65e685a307f2353c08781b797b610044968e24805300a40aacbcf056e19444748bd31082291c4ae832d0f561a240c982df0e0e2dbc5ba84248057291c5ed8839005503c67bc8a171ffa0ab2015cc9901e500a65ec803517aa05fc4ae802b17a62104523804b17be0bf424185551a12132c5e68d9d08d608bc5ed8349091e2f3423584830a662f540cb8155054a017c1a1855b185e0a045cd85530e6e337c2f0828500523504647838301e206dc38b8e1c869316e40a5838d1c22353c1a484f4871b2f7c2418bd310822f54684822f17b605fc2dc848f0aaa2f342358d9d12ba2e7c523814b1c2213d4640837b05ce31bc1c688971ad61dfa1a4cc6f06f5052e5ed86151f1e3dec7508f291ce60c945e9871d099216b402b84e519da3a1c2a4860d105a2f545ef8d091f723ff432a8e23201e1aa413588231e660c840a589551aee324c2a3417f97a621045ac80c514fa05fc3688d5e845f12a4705402b97b22f347508f291ce60c945e9871d099216b401a81b11c2211e42728ced1d0e15244ae8b9f06b23ff48178f8f00962f7c807822f179a2f7c01a895d173e0d647fe902f17a6012c7508bd502aa0d2402f81550abe11ac17e895d173e21045ea89a916b636f470589c71a9e37e41a1802501be266453a802b10650d266ce854d1f721564708847a845f16dc1178e2317b63dec35486150c1a20b46ce826b10463ccc190895508122174431835d0daa1b0c8138da9029a3e0c72e83488363257452388e90ca21eac58389470a9e024c36881b087773ca4739832517a61c7426485ad00ae13946768e870a9218347c78615105a388c354826b10463ccc190814b12aa3e0c204814d149508be17e849f12ba2e7c4208a470d1e26a45ad8dbd1c16271c6a7822f17aa037c4208263144a365474b8857083607ec608861f107d08be77286470da236ec3878e1511ca08bc2c98af91636104a158cf291e6638445468bd310822f7c5ad89c70b6e403c7fe8e731f1e361c79f814b0562102442e886306ba1b5436190271b522eec2c18cd507e60fbc1dd83b70402309c277853702a215fa2c1ce11151a2f4c4208bdf16b6271c347846b05fa39cc6c388390f0203cc73b8df910d605446e8857f82761f8a23dcf3f08f515664ae87ab0832153c404874288f73dec5ed8f291ce6361c1928bd30e3a13242d6847909ca33b4743854916fa18341a5847b0969153e52388e90ca202b412f830e8a8f3afc24d434b97b63dec52c84b482973cfc0a541d597be17245e6829f10a62f7c1c881d5052a0d2c713852d86a6014a1d3cf47074d14a649689dd1251052e7a3814a852b2f3423282fd0b920a54051852710b50d266c38a451b4a039c1a48a2e89770c544f644b597be403c2db829c89372f7c80785b710ba07c2238cb5917222134375443787220f12025cbdd14fa00d421b8bdd17aa129c25a8bdd02ce00d424d8437136a291c5ac847109762f7424d804b179912ee5cf8b91021e189c68e44b5936a2d642fb8b9f19b2043c6ac884d10a2347431688af13ca300a253cb9f1231126e21b8bdd11de2f4a248c84112be18b42b28a251686172c74b447b86420d242488822886f2f6421b8bdd142e2f7c1fc8bcc88e32f54671893c886f2f745ea803508e205fe5e98a47173e257424f8aff14fa1acc0bf843716de2dd432387c514ae29cc5e68af50592347c49f863308d6018440187ff11ba046a238cbd317ba00d436886cd10ee10de4208b59018a357a1ecc4bb131a29d21d9c38d07650e9e52c878e83331ef42bf404b9a4a24ac5e7819900950cf62388b0c860b291c326830507b10c4e52b81b0860b097c31641b1836205fc12c4035973e00d2110c5bd013e32520bdc17b04410b165ee8aff148e332c49c864705890a2e4cf830483bf10dc1458a00806b00d45ec41bf95661b2c54841bb97a61a6c45287b080eb2f3c4748651148e097c3478dbb00e905ce5238bdd17b619bc32383e4829b3e3c30a81de806b05cc5e88035135205340dd84f911b60cf41898bdf10922d6c4d48ab311b62944347801112420ea449687c1179a32c43f0834f164e01e40bb86b70e0e22fc49d85fd037d0cf63698d8a83772f4401a89a917ba05cc5ad8a510d1e327449c88db0da606ec19e41bf837e3192189c39d179a364c5ef41c797ba24e430084f882e700d45288bd10d1e05cc5e788e9094e36ec03a417397a200d43478a5113522d6c0e38173021e2f541d386c100ba11ec0a68bcd1cae0d6c2c0829f08da2f7c6bd831288f72c3c45589d7169105ce0a6817317990e9e0e3803517a22d6c4d48a510d1e2f7449c8c9d14120cf65ee897f12ba210a0e3c03517aa05345e8833d17ba071c0a681731799071e0e38bde867b26a452f8a510d1e20ac64e838b07ea305417e8bde860b29445ee8b6712722bfc4888583141208820e3cbcd1a560a7c6c9879718de0f1436b80a0829b2f440a6867717a5))) (q (q (ReplayFast.packedGroup 6 0x3b7422c8537044e088c1f8815f0ade07fc74d415582aa2f340bfcbd317a20e845ff8d17083505565e881551d422f440548071205e05fc7dc8b9f00f206c47fe8e111b3a11ea0cfc651160e1eac4a3827101261cfa0bfcbcd17b602a47508bd100e240bc7bd8029173e01e40d88ffd17be403c70885b71b3a0eec0b3cbdf17aa037c0ef818b054a017c2a6855f132a020c4d28b7908cd04264ae810881532f74038807880ff2f7403c407197a201c40148bd503ee1f0415a4071815201c4014807f04262f4c10e8bdb17a22f345ff819f00022c540148bd104262f4c5ff8a4701ba2f3c5fa82e702ce2f7c5e78bd111d200a44ae8a4717ba169424686510436087439b817f049a30bc3b1832d0f5609d4430419f97a203745e788e90af6074a0bfc39717f5059e5e8802904262f4c5238bff033d02a603f80290436087439b8c3d0152052c5ef40a980fe02a424b8bde815301fc01482130436087439b807117ba2f345e88bd317fe2f6c57f80a8828b029466940a9948e0314054825d00b6036c4b484568153117412680011c42323417386b480e301fc014821b043a1cdc5ed8bd1148e0e2c054848d0b4a123c66f8b15028a2f3c32888e9160e097c0b3857502c21dc43b5862d13060c4c1738ce309862f343b1846b00b601c429b8bde828b00a410e821b187a1cdc0a58bde81532f6c03f8bdd071600a410d821d0e6e084c5e98bd10b0e257457f8145148e2f7c62c8eb30aaa0bf40548b9f018a15943dd8cba828b097425186b480ff075403f89b5039605140bf807e83972f545d28df082ff2f3c3288a4717a223a412f8b070aea1dc43b5862d06261b44120414580520514107821118760c045ed817f04d20d220bfc1450052083c108873706022f7c0a5c53309062ac20a2c1d500fe2f445e9895d021326d46a783a080ff0c045ed8bd1179a01fc124848f005230ec1078211185e0d2203fcbd102aa00a45e88249060a09a412a8bdb06022f345ef848308d605fc2dc8357005207dc5ed81d5179a2f4c5ef830109062f441248197060a2e7c12a82690aaa14cc4ae8a470c4605fc29185b900fe0bf4235825d0ec6016c18784d70efa0cc41ec407f84da092c6ce846b091e01fc17e846b148e19444748b0709ea251c3d58e5506d219ec0a280931bd2354a03fce1119be01fc2b681cb09da04240a5406980d2315a1abc0691ac20eca198c5ab0ec10c165ed81d506022f346ce8bd10492065c5ef8555090614cc4ae900f1ce6361c1928bd30e3a132430a8f8f1f723dec0148f29155e19dc0bf8ea11ffa16e472e85ad059a33b474385490c1a20b432a8305002601fc04182450ada172c27684f10662291c5cf862308d62f4401481f70ca223a458384f50ed20c4c1bd86d1061e344a198ce1108f2399c4118f33064208e46498da9093635dc5068da5082e038402f82a5026a1b7a182cbdb17be0c042418bd1049205fc2dc81970aaa14cc5e98677155e0cc45e68d9d08d61cdc3ef834306f6052c27a8e1086032f4401481f717ba06745e68bd117ba09245ed817f07f22f7a122c331048a1cda11ccf8f0c2a25520eac1d517ba2f6c5e8830104920c145e888db174a1b4c5e987c104710c060ea8bdd17b62f5418283008693028466f430597a200a461d8a4712ba2f345ef846501be34241c88bcf065a265c32888e900b6203419b430197aa07545ee8bd102aa34245ef42bf85560a5c15d83e683ab2f6c5ef8bd1049207545e8817f07f22f32122c0831d7907565e8802903ee06765cf8e36831307844c0407994fa129a01dcf8f083900d60ea8b3c805300d4014803b17a2043433b8078821b25743698a47093e212446d8ba1136a28d45308a5d021a1f046e988f706ad01e65ef8bd917a62f3446d83f91b262f6c6378ab3089a01e4318417990922e845ed8b5b0d1e2acc5ae89a317222c3c1878b3313be247201dc02917a219dc5e98bd90076018c5ee403b805200d45d28bcd007605e45e888db10922d640c48245033a274c5ef8bd905fa1242122c6d3174a21246c78bd31a962f645e980a3053e11ac0088159069106265ac8849174a291c4da810f1ce2174c5a189e7144905e63698a4717b619c456881790d0a2a1c316403b979a00a43698035174a2f4446d884916b2285c01d824515fa067411c8bdf060a1efc4638461070e159451286210d06372c5a18501014a06242bc83010f8621e412c8db907ea2a4c15f4245942e2f4c5ec824517bd0afe5478792848b05d41fc417993522f2469d4149862a079a06ace751b0e384423c8e671cfa2f4c5e78d8502f203541e98149048900a60148bd083ab330c5a141b787ea3352014cbd90a5200a45e788e900970afc5e740298a520e3401a8029136a291c0258bd517be39fc5cf895d145628d45e684651a4a108c21382b7036e098c4288a25014a279c47e8dbd00b610dc5ed41b7806a2f540258a47005214a45cf895d071a2f344da8a2b01be0ab418781d5036d0ade5238bcd136a2e7c4ae8a2b08ca097432387c50592018447e809d086e09344618ed7149d09065e782b70ca223a45238b9f12ba0c3c532846909ea0cb44ab8b1b0d1215cc12087068a53012c01486cd0da200d44da838d173e338c4ae82ad061e06dc4ab81d513d2300a0eac1d517a910964ab8a470d1e389429481bc871b2f645e680350052) (ReplayFast.packedGroup 6 0x27c657404f97ba3ff42db82e10a62195442e8e5d1cce208c46a8239192636a40f88d771582369407382ef026a042c1eb404b9036192c27d403b8f7231aa002c00517b100a646d8dd2800b001401d807517a100165e88005005207dc02587c10569012e002804b17a200a4109867717a5012e027804b17a200140ba8bdc809f00ec02589a317a22d6c0028ab311b61a3c01481f7037e1ab40bc8ec512f211345e98bdf1666098c33e8391014a18e4700404b80962f4400288db005207dc3698ba90e75012e002804b0052095c5e8803b03ee19dc5e9802b04260d444cb80a9075a2a34763404b97a200ec0028029156607dc5ee8ba90cee017c0e38dcf1106297c3b78bd28057147c5e6400597aa00a4002803b17a200ac1098b5b03ee268c4bc8bdf01520844347835112ba2e7c0ce8a8915162f742bd8ce913ae279c6da870b086e0974772402b80522f540028211041e07dc5e8803b042602a44cc8b5b187629441a889a9151a29f44bc8bdd17be018c2e58383182e00ac41c835500920654072805110d63b7a015cbdf009e038a002c03b17a22f4c0258029000a07dc4ae8bff173e00ac5458c61151215ec3e2871080ff0264435404b800a00ec5e88bd5005207dc5e98c7912ba03740258cc717be2f3410d8c3d133e2f4c3478a5103ee024c0e58b5b121e36d46d789e10f6100ae5ad8b9f16ee2312002cbdf17aa00a40028bd1007600ac03f8bd281271cdc0a5407f93522d6c4ae85970b3215f42de82fd0d1e29440fb8d1500ba2e7c5e686d10d9a297c21784c5072619a4403807f0d1e0edc1fa8e350982359c001816112661e3203fca71163213043de83aa80bf25745ee8173058a0fd4651402b97aa00a40fb8bd100762f4c002805f17ba34244d48b5b0b2e117c2de82fd073a0f7c0528669126e086c10e8a510e162f3406f813b14e200ac08b8e6317fa1cb4012cc1100a1001601481f717a200ec0548bd3000a00ec03f8bcd17aa34246ce802480e319444748b070f56024a02fcb5b018a01c44e38759036e328a012cea11e5239cc1928bd117a61c7426485ad00ae139442c8e870a92388c817802903ee00ec03f8a5100f206c47058b9f13523844354826b10463ccc2ca85df082a0ac2002cbd5179a037c01481f717a200ec5e9807f08be2d6c17e818b0abe0d0c152805f004a07d441980050bc617b414d89a501b20dac02c8a69017a030453a89790d3226c4546830f149e2762002cbd5179a037c0fa805f054a157c0c581f91b3a00a40fb8bd100762f4c03f8d090b6e2d6c17e8f8f1d423ca47398d87064a1c7426485ad0d1e2944529895d1cba1eb40eb8725059a22a4002819f19da061c15e8e111d0e2d1c73380e10a92208c6d28f33148a16542ef882d179a403c817816701e103763478a5116ce22cc48884ce8153382c4ae836280ff342c5ee407194a226c419e404b92ba2ffc145403b97a200ec014804b04da07dc3e082b4809701c45e880a9007600a45ea8c3d009601fc0e940a983622f3a03fc02900762f54134807f187a2e7c5e881f7009638dc5ee8bdf04222f6c21b8255014101fe01d802917aa30f4025817f1799012e0388bd1009606c45e7404b80962f6c5ef83f91799013e5ef82fd0b920844107826504d2178c1c3845f0f3e10dc4cc8cd51572116402883f1044e088c305853709be057c281871e80972f7c5ed8071007600a45ea8c3d173e01fc2db8d9d009e3ff4807804b1d4240bc7bd8bd1036238441dd404f80e201e2025c04b0d8e02a2025c03b00522f5461e804b02fe2f32025cea11e5239cc1928bd117a61c7426485ad007600a45ea8c3d173e01c48178f7b17b6012c5ef803b179a017c213894480973ee403c81b100fe3ff4708847909ca216474385490c1a12d419088231cba399a01bc04f006d00ee01d87c117a200a40fb804b01ba084c15a40dd80762f4433b8bd280972f3401d807117a22f6c5ef804b021a0fe2025c03b17a219dc5e9403b80e200a45ea8155042600ec5e78bd10f560b7c40e88e90ca211a406e8bd3005207dc523895d0096097c1968c810af61a240c983b903d21c1c121860f13da1d5458e8b9517d507565ee8e350a6e2c244798c2680772f6c0388bd502aa00ec5e68bd1005207540aa8bd100522f5410988ef17a507565ef81cb84262f4c5bb8bff12ba07dc24f89b5173e04ec02e8c030d2e298452e89eb15f218ea09dcb9f17ba121417e85bd0b4a11ac1c5821b043a24dc06f88d118ea0f3460883c70ec6190471a80991d5d00ee0148bd100e205545ea8213179a072c01d807100f100ee7508e5d1ce62f4c38e8325059a33b4743846b1b3a2f7c7dc8f7b1e52361c192850d0b5a15243068f8f17b618544168ffd0caa2f741c5902f17a200a42de84850b6e2e7c02e81b1078e38443028d7d1e7e3ccc190867902763d1c11c80e11cc2324c6d28d7711fe0b0c800803b145a11020e5cbdb17aa00a40aa821d179a24dc06f81db03962f7446883cd18221d8c5ef8bdd0b4a0e2c2de8cd51b4e121429b83af184d072e038807882ab01c45e88155179a06c40e581d3179e2f54014815517b608445e680a917be30ec06f80a1086d074e5e889b5173e25746018d4f13d2255a0e5cbdb07f22f7a071c1df08be0e1c1078211133230ec1c884370b921e7c17e80e31822014462b8a950d3e)) (q (ReplayFast.packedGroup 6 0x1b3c599814881bb1a0c437404d973e0132025c8e90095017e5ed868f067637cc23e404f962a040a026cbd10052013c02689a300be0c9c56c851d0849035601e83c480bf268c2878b5b12c62594667857b1a3a289422d89e712f1013e0278bd080432d6c4208020809f2f64026802900be2f7c5ea804f179a2f3c5ad868f13462944583865101aa2f3c06f846517ba001403680d881ab1a340fd89ca80bf2f64026802918f22f4c5ef804f17ba2f540028bcd007a017c131820c80bf017c187800517be00a45ea8bcd009e013463c8bd301162a2418c8bdd1346143c5ad868f199e15ec51f8db513ae36f40fb8e7f1a4a108c15b40c190a228944ef8db480bf01340148c7917a62f7c5e68bd5000a013c5ee89a30a1e396c0458d09199e1a5c072403b979e23a401d404f97b200a402689a3006a2f4c5ea8bcd14822d6c3478bdf0a1e29f463e8351009e05f4060800517be340402f8bd4818310043c0893113ae15ec4ac404f94fa07ca026c0c1179a03c45e88ffd009e03745ef85b71ef63a8472e8d87064a0b34817800500522f641ba8f3f136a3ee4807849f021e25740848d4f0a9e367460186971cea356470880d514c2275c57c8b6d08f23e9434e8aef1bc601340708e87104e36945da860d1e6a0e9a060cbd901ba018c06040f197a229f4014804f136a356471b8851109a333c4f48c0281bb2f44014804f136a2f745ac8e3715ae21444268ccf13d2300a060c029009e2f4c5e88108809f00145ea804f17be00a45ed8bcd17a203040458bcf01b9022e5ec831908ca26d45ee83911a020a7c01e8437132e02741ca81dd011603c45468d590742172c36c8d2f09b20ae2078cbdd0a6e15145ec82e10cb20ed4179869281bb00145ef8bd517b62f3406f804f17ba2f64232806d005203045e880d9000a0c64684803d0a9e10dc3688013072a0ada06ccb0712ba1eac06c406d89060c642fb8531155e06a403640d98ca223a42a784190c361d0a060cbdf00522f340278bd316ee2f444208005136a35645448a8d17b62f7444d8d0105c210d45ff81ef058e0974060800517be2f6c5ee8bd105c234044748645119213bc37b40c1979e15140d1882e80db0c642fb8103034e10b2027cbd10052013c53e8e3710a211c202fc46517a60bf40518e2710b500d65bb88410069013e5e6800517b607245ea4029809e2f4402f884901522f4402f8bcd1742013c5ef8bd905fa01b442487c1120200a2036cbd300da01d614f802b01b9017e0278bd10d1e2f7c00280c1173e2f6422f800506322f7c17e8bd517a2017c5e788e9009e2f3406f80d9000a2f7c5e68d0117b2117c02f8bd9179e2f7c5e8884105fa013c5ad89a9109e143c4e38a8900e903665e980dd0b92028c14f805b10aa158c0928c0f1c4e08cc0fb87ac818326a45208b9f17b22f342ff80c113522e7c52f82fd0a1e29045ad868f1082213c6de862b138e2a2428e8b750af60c9c51286211b2a2b4c5628adf110e222c74b83e10de6058c40981fb0f02280c41040c197a60fe4054810f115501d642088e916b61a3c520857b02ee2414322846f144a365474b83e1080a1e0202fcb9f17be017c5e980d917a22f740278075179a028c036829f13523554201890a80db2f4c5e680a308c2236c42487c10b922d6c6f589ff1836338c59f82ab18de394c08f80bb00da094c11987ac80eb017c5ef800517aa2f6417e8bcd007a037202fcb9f00be2f7c02780d9179a03040788bd116b621044e3884f151a00145ec831908c22f742a28bd116b61a3c5208d9b0ca6012403a87e701ce1e02078c9a9009d03060028bd906322f7c5e685ff17a221040278b5b0d1e1eac47480c11352013a060cb4319f21a8c43d887d0f9e0302073c2fd1cee115407a825281cb00144ba83a881c726c472d40dd88c22f4c051829f1aaa376a06cc05f00f1030625e881280bf017c1248bd0817b0bf422f884480bf2f340278bdf017a2f645e68bdf00be2f4c6c980a3053e0e7c1cd8d550efd02f625480bd17a617241a882f11c4e2f640518bdf000a0bf423585550636215403e8455180d02f65cf89a9109e2d6c5e8405f809e2f345ef8bd105fa001419185f713522d6c42089c71a162f74241831f0a12232c7278b1480af0c6c686404f97b22e7c5ef8bdb179a013c05e8bd0809f2f44027902f1b3a3a845ea8bdf17b62f341fc8bd308d60bf400283751ef60c94420805f17ba3ff41708f3f0bfe388c02b84e510b2032c74388270c1a03047bd8f3f000a0dd47508bdf17b62f341fc83250bfe015c06588270c1a139442c8e8700be2f742db8ffd009e40bc80780d9009e1eac4748bdb000a2f7c5e6805f17ba11ac1c38d011b2214dc0998253015a2a345448a8b0af6024c4ae8651160e153c20c861b059103667dc829d11aa208c72e8e6681832f3c708803d0a8a1aa41358823176a0d2c7dc83871a020c7c03a8d910ca635b46a98a8d0852393a05ec3f90cee2f4a049cbdd0a8a196203ac2e108d60bf421a838706320f8c6c884d70a6e38ba02fc079009f2f440028bcd17b62f540e48fb906362f7c2aa8d9d1d420fe47398bd308d60bf41ba86151ef63e3c8078d87064a1c7479f85ff0cf6395402b84e510b2032c74388270c1a20b40278bdf17b62f341fc8bd310822d6453e8bdf07f22f4c23582fd07b2351426b8c571a5a) (ReplayFast.packedGroup 6 0x199426980911add010e5ef85550636125c2de838b08d60bf4072400d805200145ec8057000e0ccc24c8bdf16a62f444208043136a2ddc477884717ba0b84006807b179e01ba03dcbdd007a151424a824c801b2f7c002802900ae001c5ec8bd1008623bc5ee833316a600344e6406f80ba02b2021cbd1108200140148057000e2f645cf833317be2d4c2de838b08d60bf462b80a5144a0134037838b0b7a2e7c53e8ecb0d2e2c045e78aa1028e010a037cbdd0b4a121405b89cd098e2574550825d063a016c2838bcf061e316c1b5404d855203fa003c05700522f7c00285f50aee163c2c685810b222f645a980df0be617742f38bd1000e2f3c474807b17ba131c0458bd307f20a7c3d580b517a60a7c03780db009902d607e8a8b16562cec0848ccf0d06289406e80f7014a058411d8613143e2c8405a860682132a2c544857b0a7e291a07ec95d17b2001401485770b0216345ef807b098e11540038bcf17ba17d42358c5b10d6015417e836081ef09bc61b82991659022e0148bd101be17cc2fa808b17fe03dc5448a8b0af6333c29f8a4681ef001c5e780291bce1eac06f85f317a2022c5ff89b5108201ec4748057000a17d45ef8bc3062a2d545a78ccf18061a5c0748b090db60584186408b97be01ec00280290aee2f642c0858d098e001c5e78de70b1e015c7378bcb08d60bf41f984d70a0e1a4c02a896706c2339420c407b97a2001c5e788e90052379c2fa8a7d16b200ec58087770f5605ac34b830912c61fbc68e80dd12d9001e01480df0bce177402b8bdf000a2f645a985910b0216342bb8007046a01ec5ee82e1011501be5e9829f00de05b4617852e80f700a46f38a7d094d001e4ae80291bce037c2f98bd1000a2f7c02b858f0b0216442ee85e700862ffc2fa89b5012e1b44187869718062be40028bdf0052015c2c785810b22037c2ee85e7008617cc5308a5d17a217d44208bff11de2f7417085450aee163404b86d1061e2f0c5aa86db02c2321437288a7000e23943d084110596110c5b8404397b200f45a98e6f0f2e2f2c23582fd182209341f983ed07e2271422a8253040e0154021807b06c204dc38f40f596962db45a44009963a002206fc24917a103565ee82e10b4a151424a803d08b902c65ef85bf08d60bf405183eb1d5e0fb41f88169047a08fc058871f09bd02861428e8c812f291c513406d97b6037c7658ad91919015e5ed8bd10d1e2f7c0028bd900da00a404b8057090a12845ee870916ce2f3c01e889108ea1e5c11089fb1b69015e5e8806d00ae2ffc5ed868f16b636d44ed8b9f18c2259451f409797aa2404369866680af2e7c02b40778c7e196c164405780da2f445ef80050052025c5ed8a4117b21a3c17e846b0b7a03540368bd117be001401480a1012e19dc5ed8a4117b21e5c3478709018a037c5b38bcf0af600f402b807717be16f44d689ab1d960b1c07a40d597ba03545e787ab11d226a45ad8d9b10821e0448a8e77000637cc29b8b091bf503565ee8bdb000a00a45208bd10d1e2f645ef82fd08d616f40608545043606446ea8b5b1352271453887810ebe39dc29b84d108aa224a03bc66d03f6042c03b821b032234d2050cbd117be00145ec806d17b600a42fa86290be602842428bdd0e12044407b8bce814301b45e880290bea18a45ed85f30142267c5ff80d481ef1e5c01e889081ab2d6c08f40a197be00140368bd1005217d43148bdb14821a3c5ec846b0b7a028407b87ab11d203f45e8800500da00a42fa8629014203dc5ee8bdb1482151406a40fd935215dc2c78b5b19f2131c33481fb0a6a24fa07bcbdd17be00140148bd117b22f6c5e780c10a8a26a42bb8d9b092902860368bd117be001401485f50c522f6c52085f30be21a3c5ec82fd08d616f438480c501be2d9c2bd80fd014226ac16380f6814302843368a7112ce042208fc51d189504465ed868f018a037c5b38db50af6276c22d410b849a0b4c73d41098a2e07841b680e681ef2f7c2de89ad143203d666080f197be2f6417e846b19ca139c07281e118a22d4402a836681cb2f7c0f08e4081c3125c02b40df97b62d9c4d38c0081b3236c599899281ab2f444748bdb0e1226a4420857710721ce426040a197b62f445b38a41014228aa060c797007a0dc2050cc010a29025e5ea883b11b61b4c38a407794822f4434786a30e1a05dc215406d80522f7c0028bd30b7e01dc5ea829f042601b405182f11c4e35540518bd9012e11ac03e8854812f2f646c9879708d61154088847480db01b45e8405f91d2290402f408b97ba2f4c109829f0b7e309c6428e7f01aa13b4617809d10a6184c6338253027202d4208406d97b629044cf8bd90d1e00a403b8bd517be2d6c3c089fb17a60a7c2df80a3192a00ac036407780ee2f6c5ec8bd100522f7c5e98d93135a0e746eb846b0f2e028c2df81a100220a7c6aa80a11c5101de5ed8bd116b6268c424838880db355423a402980522f42032c7c100ca37f2026cbcd17a6025c3098077047500a602680291742022c036824881172f6c4d1850f16ba3b145998bdb16b61a3c4d18a411b6a03044eb8c5c80db00a4026817517be00140368bcf17422f3433b8bd301161ab2036c029009a1ab4002804d10922e8401480df17a605d45ee88db0f8203dc5e68bdf17b2022c232806d01b1037e5d088db1326)))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc06881970142064c5ee8aff034d03465cf800117b62f4c0688c4c82ab2f3c327881b12920562068cbcf17a62ddc4208bdb133e2d6c3468a3d12ba2a245648977033e272c6d5893f0c9203443c1415382f22f720a7cbdd17b628f44ae8ea70cde054c1f240a1828a05da000c0a100022e7c4ae8e5880030674000814f17be05540c5419d973e02844da895d1a9e300c4f48d588337339406e418b80f22f742d2848505122f34063829f059e1f344ea85e70bba0b5c613813f17b211ac4c54155973e0284000805d97a600245bb884112ba26d424f805d012e1bc460186ed0d2e2d2452e8af90dca229c47d879b0c061fbc3f4872a829f02844da895d179e353c05640dd982e21aa000c001032e0a240cd8bdf014226d45cf8bcd018e0a7c02382810bd617840fb8211041e127406e8bd9179a0a7c0638bdf029e1de409f846b131503760cd8bcd01420004144829f032e031c14081f70fd606745ee4001979e066c5e6829f018e2f7c0508b9f038e0a7c0638bcf0be2084c16784b70b0a38640d48b15031600045ee8b5914fa037468e8154838f06dc0318bd8836f2c1c3d58bdd16b238dc3bb81f7109a214435384f7152d068609481271c69066e0cd8bdf036e02845e9895d136a2f3406381a11a9e0e820dbc0a117a621045bb81bb030d06860a28bd883372f4c05088ef17b905660db8bce828b17c40a588cf0df102c65e6838b08d6056405841318af6025a06ecb130f5219245e6828f0f9902865ec80a117be0fe45e640c5979e0a245ef8c1702be2a3409888c281432f645e9867717be006c7948b9f1ce62f4c38e8ea1018a3ff44208bdd0b6e403c0508d9d1c4603fc19588591d0e037400585ad0a9218547c78fb901523dec664865501ea324c11c83211b0a39744934131900e2cda06ecf290036388c5e9871d1ce6002c75085ad179a11ac06282fd0142367407f832b10b23a1c2a4900f17ba16dc4208ffd018e18547c78b9f1f720e2c2de8e6f009a1e5c3348bcb040201bc5e78e11051229b47168d850a3203745ee85a5090a16f41c580c70cb213bc0af853d0a862d845c082bf13a903766bf847702a200fc06e865510ba3cfc4fe88d30472324c6d480fd01c20d7407b9023139e2cd47cb8e3b1ef60ec41de80fa81432f4c42080c517ba2f3423580c71d4225745cf801b089e04c46ce81450b9602840cb8a470c46066c6378d4f1a25066e5238bdd0a66066c24185b91082172c6de85c30aaa11ac4ae8d9103421f143238743019a1984030898505ce0cfc5648523085226546418bbe8343120c420846b061e35646c68d3f02520682050cffd1f7218547948e2317a61c74739800b0b5a03fc19588591d0e15247c788410b9636f47bd8cc90caa403c0bf8d85064208e46498da901422cd47cb817d026d068602a8a30828b120c17e85550996113c23580c700fe06fc128812900aa13a4091829713420aec22281a0826315542478483071616f433485f117fa21ac09889cc818b2f342358bd3173e2bfc0628079108229f45ac8eb7131a2f7c2aa8d4504a2315c1f4809f07e20fb40a28d5f04ba01a40df8d2d16a232ec02a85230a4a091462a827f07020a1a0a2cbdf1536155423580c717a617c4759849717fa2d4423b800300aa04c408e88e3114a12ac3584069951a32bc6a28069034901fe5ef848308d60bf42aa8d2d00fe315a08dc11b028a048a0d3cbdb147a20dc49c8b67034e2a1c675419397a61e1c0c98d28837f2f7c2aa86fe82f322f40bc41b78c9e1dca0d8ca3d0c21069e5ed88bd183228f449c8c7a83471e8c231890883430df4634419f916a2f3a0c9c8a312e22e2208fce3b023e04da0c5c5a508ba346a0c3c95d148e0cb20bfc32b1c462f3c707872f14da38b20bece231c1e29b45e7872f17a61c747398da51cba391a0bccbdb13521db4316821682ef031c5e641678896023c1f9828307922d0a0b1c97d12de28ca0aacbdd0eee298c589864f03c5053e17c874c8293369409b414785ca22e207fc0ff05c904ee47d84ae82732f541af8d8280570a7c0154137880e1b7209ac493074609ca07acda911fe03d2092c21b043a0dc207ac0f501fa23aa075c0eb0479047e011890d0b7504564388474800b00145e64111927e09643c3889e821713ac5ef41098aba0a8410240ff86563bec39040fda04e1f9207bd02f1c8903d6817886281c340bc36440df8c1a1fda06eca831059036e725870481af0aac0f584fe819f08940ea40cd86f62f6205ac29517bd028624d8bdc809b179c026408b81422f5202bc5f101c1012e48083fe8027004c0a7401d803a00640674009973a002201dc5e303bd00a61078e7e802b2c140ec400d90a22892003c01503b900160148bdf001a2f4c2df808b092e2f6402b80051db608d418d85a307f22d4c00380b5093203845e78dc317a209dc06b8bcf17a223a43d58b9f14fa2c045ac803b16820cec02581150612033453e8005109a2144667844908d6096413a8692819b1af407a86fd0dde03a406640d797ba013c1cc8664816b09245e8408b80522f7c0068bd3000e015c03c8bdd1db602da021cbcf0f562fbc32288030fe21e640b08a36801b001c02b802917be00145ec8b530666003424b831b0aaa022c002802900ae2f64006804311de2f42045cbdd0b4a040c298804f1a4e1fd46d1839901ae) (ReplayFast.packedGroup 6 0x2c542c2403597b62d4c2f8804f07320f0a017c02f006a2f7403c403580fa00bc5ee8b5914fa2e7c01a89a901ea2f3201ac07d032e0004022828917be00bc5ee803517b6112c5e680c700d23bcc0558bd91b860c6c393407d805e2f7403c8bcf0f5600bc5ee8b0117be2e7c53e8bd90fb600d417e800106362f342358c0700d22f6c4d48e0b183a35640fb8bd30b96389c17880a308aa01f4681406980022f64007846b17be0bf43d58b5914fa2e7c1fc8bd310820c545c28d45131a01a4078816e805f01fc0008bd9179a367401a8ea1003600bc4d480af12ba353a089cbdf179a11ac69b80a3181a21542e48c170a6e037412980f7017d02be00d80011d4200d45e68d9d17b201fc01789a916b62f7c23580c7173e213c59f81f31ab22f4c0fb86970b96028c6a683f91c4e11dc31a880112e900be5ef8e2301fe0cac7c78b9f005e3ee45ed8f7b0c2a0fe472e807917a639cc67689271ffa1c747438d850bf2332432a805b192608e479f88d480ff00045ec8035179a018c03f8bd317b6210411740a180b602bc53e8ffc810b0c6c3d58bcd08d62f7c031848305fa2f4c42089c70e022aa40df8d2d02e213b4050869280ff0c6c29882e1070a2e7c5ef806300fe120c2aa8bd30b96210435981670a6e29342b68133010a094a07ace0b109e07dc4d98bd281d305c408540af973e02bc4b189651a3a2f7c80785b705fa03d47fe8b5902d62e146a284fd021502be3d58b0b1ffa016e5ef900f0b6e03d201ac9b5173e00d45ed850f00b62a2428e857b10a2074476189e71b79023e5cf851d1482188a02dcb9f006a2f6c4da895703e627a4601404397be120c2aa80dd0e2611b40e04035936a2e7c0218bdd1c6e29f401a81f7109a21445e98ccf00b6023c4d98bcc811f1a5c57f405b973e010c5ee89b5006a2f4c5e787ab015e2f34063829f036d010e5cf804317a600e45448a8b0261010e0008bd9089626d4021804512ba303402d808f136a2f64021895d0002016c14481f7179a031c14f82810f8e353c5cf895d136a255c0e2897b13d228ca047cd4f179a0a7c01e8b9f12ba0d642a28bdf00520b844da895708162e4434b8d6d067225ec4ba845502c228cc1a289e5062e14ec089899704c611cc163875b0261016e000844b05120114606854505c22f7c4da831b0aaa113c0a58483032e0e142f5805b01ba2d642e58ad68087000417089b5173e2f3c3d5808f008600045ec8bdf179a07dc420884d10a2333c0748a8d061e09740a740e9936a2e7c4ab89e91805010e1c7813d151a2a245458159001229dc5bb85ab16aa23a45ff857b19160ab429f8a290456010c32286fb01d222844f8415980022f645e68bdf02a706340158997029f0a7c043818d014619d4126413d979e02b2057cb9f06f1023e0318bd8803f01142258bdd00b621cc00f808f078204f407d405b97ba0b84439845502be073c0fe80af097e0dba007c05b001d049e5ee8b0116ce1ddc2ec88d912ca333c3e487b7030621ba075cbcd01460a7c2df82130f2e0bf4015846b1122340c5928d370dd205b407540d188a215042ee828c80832f3414f8bcf0f5600044ae8b0717b2303406881290e260104236881f02c61d3a080c08d0622040407d41258126115208fc03d0249043e583819f020d017e5e985c104260a7c0518e2708d6043c11b84a5074a017a070cbcd17a61704109802b08ea0382036cbdb064e01b2087c0c7053e34ac4ea410783622f6a07ec95d1d3e220406840df8252010205dc56113a9017e05d8c9a808301041b98a0a80bb2f6c4cf805e800301740008bdb13522e7c27c40a98b920372037cbcd053e11ac23b898a80bb2e7c0008bdb00ba26a40a7405d80022f6c05489a916b601bc02e8f8f1d423de45cf8f291f72006c71180df00de018c5ec40df80f225740dc8e571ffa11b45e68d9d1a9a0a7c051832b01fe04a409381470a0a16b45ec8bdf201e172429b8855112a22742e78bad01ee384453680db1d0e152479f8b7d14b2037c32a80f5192625544f980c5182e05a41088a8d109e08c207bc95d015a106454684e681530004054895d02e502a6037805d0b8200045ed8b9f0152257472b86c108da2f346a6829f0252049c5ec8d2b01a22f3c4ea879717bd03865e680c70dc22f32068c7ab160e2e0c0cd8aec815301bc0318bd880df00045ed8bd300de210405440a183462f32037c05d00022e7c00d80d117b626a4750814f1e523cfc5ef85b7014201bc70840a197b62f4c4d4900f00f23ff47dc8f791f1e388c38e8e73001616b46ce80ff0656216474385491cba249c6c2832101be195442e89fd1a2a21045ad895d14da02846d2811f1f2e20d46498da901fa03841ae80f72046273c6fa88670752043c08386f107720b0c4968783102d03465e9800117b628f45cf8b5b135221044ae8e57029e2f7c5ec8eb3028a13c45e78769160e25dc0d98daa814339745ed89a916b628f472389c9021e1a3c378834e80bb2e7c0008bdb133e01744ae86c113d2353c4ab405d97be2e7c0008bdb17b2267c51e805d17be2e7c0008bdb17b2267c06880a1029d0346068800117b22f3c031815280bb257472b86c1029e11b45e6848500ba16fc6068d7b1a6e0a7c435825319ca10645e7835b0b1e145c17382d11ab608644ea40d197be17c40008bdb16b62f644cf8bd31082)) (q (ReplayFast.packedGroup 6 0x25745838bdf0002117c3d580d3061608242d8838701ee063c2778bcd019a155a021c01b1c462f3c70782e30a260b940208ced1ce62e7c00e8841160e1c745ec8001028e1eac0698bdb1ef60c2c2d88615015a01e40138f291e7e2a2c7fe8015069a3a84743854900862f640008bdb01a616c4020801d10822ddc0dd818680873e3c6648d9d02fe361419089fd04721024009814d02fa1b72020c01d17b22f3c000803517b626a45ad8b9f109e2a346858bdd108225e45ef89c718f222244478c1717be000422f87ab179a38e40d6887119ca1e9200ecbd917be000400e802e807b2a5444e88951b5500d61338208803b2f4c5ec800104ce082400e402f97a60bf403a8bcc803f305c2938a8d176500765e78bdb16b6043a009d00f17be2f747fe85b70025005648086e71159004e6d483da80230554704400f97b62d6c42088a5113a061453a87b0800f21dc675824e8003001c4248ba517be003c1448bd90022004c5ad89a9179a007417e89c700022f746e78797002a19dc5e9401596fe34ac2c782fa8003001c33b800f00022f7c00380131352100c00e8bd9002a2f4c089401d800e2e943698096802b2f7c4248057045d004e009800117b6001c5ec800f17be01e45e6807b0cee04341fc8bd2802700045ed800717b2003c022828917be21245d28539032e015c2aa831b002600045ec831b001e2f7c02b81970a722f6c225800700221f041448849174a0f8c2418103089e17ac00f8a7d16b201cc57a8d4518de139c4fa853680272f7453e8b5900e605d46a28c6f0026001c000800f17b22f7c02b817500d22f32009cb691c8211ac5e6400f800e19dc0038bcf0f4e0054007801d17b22f4c0038bcf181a004c007801517be03ac2df8ba5179a031c07e401d97ba098465b8b01024e0a9c3f7861c801f2f7c5e7801317a6001c5ec8bcd0b4630342df8213053e031c46c87a710922e94000849d0636155400785f11b8608d415c847708aa015406f861306ca207c04e804f162a03bc3bd8bdc802b001c5e787a7002a00040098bcd17b22f6c5e98213053e031c06880b0802b2f7453e8c228027001c5e68bd317be2e945ec85a30026143c7628a891d61004e0008007174a21245e78bcd018e2f4c5ec8c0d17be168c039801317b60fe41c78015151a34e45c88b7316aa1b4c51d8065066a253200acbcd00022f645ef8bd302a62f6a009cbdd179a2f7c2d1801317b61724021401397be155418d8bdd090614c433183850151001e017800117be2f645e680c7003a1144223805d000e013400a802f179a031c02e800117b200f4003801317be1e5c448846b05fa16f402f801d08962f6c4d48a49006a2e7c53e804112ce3b2c072868719ca356c0b587d0808300045ec8007179a031c02e802f00be00742258bdb13522e7c036401597ba03042a2811f0322056c573808b0aee250a009c58f0b322b9c23a4007979a00045ec805d007a00742258bdb018e2f7c0178b9f00d601fc5ee801312ce2b1403e8c4d17a6001c1ad401380fe2f74017800117b20074524844b17b601744d48b5b179a2e7c5198013000200742258bdb173e00bc5ef8bd9179a01744d4807f17ba1214206804117a621045248a3314c229740358b5b0fae1f6400a8afb114e1aaa03fc03500f1001e1e2858f01f2001a035c95d000200d45cf8697003a112c0478bda802700f406389db023e168422982cb00250106063835b1a6e3034020405d979e2c1c5e68bd9005e2f7c02685bd179e000400e87ab006a01745ee8485026a25742358bdf05fa111c22880c70b9a339427384cb09da13a427989a11bee2c44484805510d901765e787ab173e00d45e68bd900ba11ac5ef82fd005e16f43cb8001003a112c5ed8b5b14fa0f546528bb312ce258c33d8d1d112201ac03f86871d962f4a02ecbcf160e2f3c000801d08962f6c3d58b5b00b900765e680c717b22f7c0178001003a2c2404087970b7a0bf423580ab051200f444880af003a2bfa057cbdd018204d408f85a1042a06440ad8ae7138a27543d587d502e2360c2bb80d70a0e2e8c1b040ab803a2f3c583408192ba00040408bcd17b22f7c0178b9f0156007457f40ab81562f7424280c704260a7c1ad858f0aee030c4ea8a1d013a089423584a481572f4c03d808f189901ee5ee8bdb16a6169403d4081803a2f3c583401d803a2572035c7ab17be16f40638a7d02d62a945d9867b112203c44b98d83010211d200ec01d006a2e7c0478696808315dc112401d92ba01045e98841000200bc5ec8bdf17b62d4c5e680c7006a2e7c34b8a8d167229f4598884700f62f3c3d585cd19ca01ac5e9884116722f6c598884714fa2f745468bfd17b60b8423587dd07161d2c1e580df07a20072035ce6f0b7a0bf4235838b17fa01ac283889280f72f6c5ee82e100f603541e1404197b600040178bcd053e031c5ec8bdf16a60b3c4ea80ab17ba00bc5ef85bf17b22f342d180c7006a2e7c02040ab806a01e203fcbdf05fa0454072403597be00bc0008bd900ae2f3c01a807f17ba29f42b5407f97be2f64000831b005e17c403e804f00fe00d42548bd9006a2e7c626806317a501fe3cb8bcc80fb0e8c16a8784806b00045ef802f17b2155418d8497173e2f6c5a9803517ba29f45ac8bcd00fa2f4c42088ef1a8a0e2c17e846b01c901f606385f1059e) (ReplayFast.packedGroup 6 0x22463085370c86196c021817113a215c461382e7001a266a023cc33086601341e6811705ce266c2458ac715f22c0c4fb813b008d013600080d300160044144804117b200ec5ad89b510822ddc4778bdf173e31345468bcd006a041c0018bdd12ba006c0048291120609f402582a9052e26840238117184e104427085710aa214f40448e48808f28f4173899b0916057457c8b03157a1972021c80b157a254a01ac69117ba034c14480410872211c1c8803480772f6400082db179900d605d8279079a30440808091007e06bc71a401788660a4410980d317be16fc242840f14721c7c06e875d143a0be41e2400b806a005c5e98ba117b2002c5ef82fd0fa6210448089130b96000432b80a515722f6c22f83df18de036476240178016010c4bf803517a631e400d8787108200045ec845f00220a240698b9f135225747058dbd151a172c5ef82fd1a12005c5ef895d179a011c01d401780ae005c0c88ae702b6020c13d8e99009a042c26e89d10cae1064052822d009d015e5ec8b9f008600d45e9884117be0bf46de85cb1c162a344d4800100222f34348800b12fe31e45ad83411c9e09344cc8e210d1e0b62027c3e10546012405f84b109720ba459188250166082c1754043801600d45e98787108200045ec82a300220a240698bdb08720c2c03c8bdd179a010c0008bd917b60c2c03c8bdd087200d45e9800b136a31dc00e85ab1199010e01d808d137629ba01dcbdf05fa00ec1048329065e0e1c22f828901a626644618c1109c2020c021827b009a041415f403580022f6422f800b002200d45ed897f17be0bf4014804f179a1a446ed404f80022f6401a8bdb009e2e844248b5b136a2d745c8850f13d22784544879510fe2542027c00100222f6400582a3006a2f6c4bf8ea901a60a2430b8191068200d45ed8bcd181a03244708add04a60ca41688e21151a0d42005c00b12b9010e5ef82fd0512138413d899501060aa4022400b8086002c33b8bd2808b26740268be880272f6c5ee8aff12722a8c0bd400d957a070c330400b9d420114637800117b2117c008828901a62e7c4d489bd137e2f6c163843904120cbc1948cbd17be2f7417e89f50076013c0228c6f001a00044d48bdb08722f644de801b137e0b1c5cf8209197a2f744fa8ffd1c46010c5e9871d1ce6002c06985b11e5216b418586151ef6288c5098f8f108202342e883ef0402367419580ff1cba33b44938e871b0a15241908cc90472102400981371b4a391c5368e1105ba2c1c474846f03da2ca43888d18809f26644618c1109c209ec041899d009a2f344ca82a9009d01160218bd30cee2e7c006804317a621045ec80110002034c02b8bdb1a1628f47058dbd17ba2f7c54685cb1a120bf40228ae70106042c26e841910720122022c00117b20044021800d00ae2f4c4208bdb1c162e7c6de8bdf179a1a4417e8b750b962a346858bdd08be034c1a0804514ea369c02e8e4f00062664126853717ce26dc3ae843f05ce266c2ae855109162be4581868a80bb2f6c51e8b5b17a6003c53a889504b1015e5cf800117b2003422f804317a62104008828901a610e41c3820906160cbc194835917ba2f7c01d82fd179a36440238c1109c22664461827b132a020c154899d009a013e15d8be918d20df41bb834710d9011e5e682fd173e0c2c1ac8bdd00760e1c22f828901a6098c0d283b31c9e0fc42e585c311da226c0768a89061e0b1c0238991034101365ef855109d2159a006c04317a631e45ed8001070e010c0008bd9136a2f4c1d08a89179a0b6c02682c70d420032026cbd307422a2c5448009173e21045bb81bb14ee2d545238bff0af628d4156807713d6297432382590f62383452b4047811a2f34232843901f6291c3a18647007e018448b80ce808701345ed89a9008e010c0268bd917b62e846568a8d00e62f740318112808f01345ed89a90002010c0088cef03223aa40698047009a2f641a0845f17b62d6c03c826717ba2f7c17e85c9017a351c1f48487112a227418382ed176d010e4da804d17b62d6c5cf81070a1e013c02186e70f82328470a871113ae1e542264043809a2f6c5ad810700062f7c0218bdd17b22e7c00080d3136a303429b8bcd053e11940088d09147a0a2400d8cef0f8e2b7447081f705f2121c1c78dbd0b922744616896b16e6089c67288fd025e173403087a515f22c0c40881e5030212cc157404f97b628f45ad81bd151224b44ab89dd0c4901365ec803500010116000843d01a62f6418c8be68087004400080d302ea011c03c40418b3204e2008cbcf002201c2009c14d0616004a01ec8410f0e228c6988602803b210445182a30002034c55b8b7705562f343d884650f2100465ec800117be00441ce85bd003a2f6c5e78b07033e2d6c4d4810700790076000830b041224dc05b807917b9004600e884100362f3c583819f0e3a2f7c0008bd908be388c70782e30a260b944ae8b9f008239cc676804318f2342c5ad81ab1b7a142c4d48a3d0a1e3e3c5ee8ffd0b962a2400a8ea101963a1c0228f79179a3674536817f009a2f3c00e8043173e21045ec8c791352342c5ee8dbd0b96011451e8b5b12ba2c1c00087ab01a602145038010809b361420c80f70bf23cfc67284ef09da33245da867f099a2554204801308623e5c71d89fd1e520c640738d78808b))) (q (q (ReplayFast.packedGroup 6 0x2f7405a8bd300222a3401c4011800200245ec8bdb173e17dc21c845f070e25741ac8bdd016a2f4c5bb800b179e2f3434889f517be0e4414482fd0bda178c06984cb00220f3c1ee85d1011a304412680170a7a2d7c3a0812104aa0a5c02a81571a6621d4029401797ba2f3c126815b1646354a007cbdf0722034c2e48029010e0f1406e89990049002e00080090bee1eac583800b19ca152a005c009173e00042f985f70016003c5e9804717be00ac5ec82fd151a117c3d58b0716b621040108423084e26a42a58e55138e3a3c2734015979a242404c82971d09003e0158001001217dc5cf87ab160e2f645ef82fd0b92007c2e485f701a603dc276806e8017006c0008009173e17dc2f98bd900562f6c01d8e231b3a03fc676832b1df62f3400e8f8f160e10e422f838712ba1a5c5468bdf05fa106467284cb15162f4c420835913ea18547bd800f05121eac0138f3f0bda178c21380151caa0da4750853701963a1c2b38b4d02e23324005801b00122e7c00085f7160e2f640158bdb00762f4c4ae86971b3a39cc72e80168017235411c800b029a049479489fd1c7621a4011815106fe2d7c15f862f05810076000800f17b200245cf85f700562f6c01d8bd310822ddc0dd8b070872117c1c3895d0d2e2a3420c8ce506b227d45ef82fd084e26d472a836911362334112801d0ce613d200bc32b124e1c746c280d91d4100465e6800117b2117c5ef82fd001217b42f180d303c213743ae886b02e204fc02a811a801f000400485f70be62e7c008803517a6011c5468035001200042f985f70022005c583819f17b2117c5ef82fd001e000400485f7006a2f340088bd310822d6c00b8bd908be2f7c17e895d08323394020400f97a621045ad8b070f562f7c5cf8a3d0846109c4d4854b1b7a003c4e38ce514ea1714021404781c612ea021ccbb0eb901065ef8427135239544e38188806b004400b802b000200242f985f717b22f7c17e8b9f0b9200d45468041000200245cf85f717b22f7c17e802b0022172401d8b5b002e2c1c0cf845f0032369c04d8c6f07c210143478b0e8083242c0648302806b1eac01a872b01d2144201dcb0717be1e7c4ae84190d2e3394546803a8023005c7c7801b1c46383c1718513028e0b940158001001217dc5cf87ab0be62c1c0138f3f17b22f6c7bd8439070e18544fa895d06b2106434b8ffd19ca2a34545803b17a639cc67688411b3a00440bf82ff00262d3446a8cc90472102402d814d00860054750817c8057000400485f700f22f7200bc00117b2117c5ef82fd001217cc2f185f7173e034c00b8bdd0082268c63c850f17a600d42e48a8d182e2f3460680c9199a00ac14f80a301ba094c096812b1aaa1c7c1a083fc808738f409b8e131c7501065ef8009173e00042f985f7002e2f745838bd908be0bf45ed8439070e27d44ae84190d2e3394546803b17a621045bb81bb084e26d472a889b0a6e139c1e786f5030d00ee22f8bdf05fa1724043887114360372006c391001900d607189ec801b1a44006401786b238dc4b0895b1a39004e38e8b9f1b0a036475040118036388c6ce80ff0656383c5368bcf0e5e036c5cf8e8701b23a82006c8d70789002e21d80a08013002400587c1109220f2005c00b00022f640088009179a24045e982890d2a06443e088bf0556230445d851b01c2003400b8291179a1a441448695032211fc23280c9181a034c5ef8d7b0b7e0424242886b04a637842a88741013a0bec21082ec801b0b3c3984009801a002c5ef85bd00020e745ec845f05fa00241ef80a5006a087c54a8669002612140698011028a24dc5f38a5b0412087410d82130ad225745e68691079a398c17682e7007500f638f82971bed00ee5ed81f70afa26a403c8b5b007606d40018b09105100ee5ed8bd313522d6c007805d112a044201ac00117be002c1ce8bd9002612140698011001a24dc5f38a5b0412087415589d5149e2f6c4d4883880132f7c006800b006a25040008bd908be24dc1048bdb01a6267c17e839d17ce296c1098bd3001e002201acbd900160004069800d04262f4c49b820917b6267c0098485073a08740fb8011055632444ea8a4f05ce122c4fc89e113c61ebc4518008801b00ec00680350002034c008828904fa0aac37c89030026002c5ec895d17be2f6c1ce845f05fa12142de866916b62a541ef89a9113a2254052865704b2000c29b84e716c227043ce403b8026002c05b8bde801b00040698011051209f475a81950016004c5ec829305420e740698267001a2f9a01ac00101a600440058013051209f4155803500762f6c4cf8bd316b61a3401e8008807702dc5ef40358002034c008800b06b62f32009c00100160e745ec856912ba117c0698bdd006a07dc109893704122f9c3378bdb14b609745b3893912220f3417b801317a6041c31288a313c2278c3d8401380262f7a01ac00117ba004406986f900f1004e5ee8bdb16ce16f41f48a7d0025005e3528bdc801b10cc1488bdf002e346c207859d07ee1c7c10382b280130004069800b00220a24020803b11de2d6c5bb884117b226d400d8b9f001225746268bdf151a2f343488035020e011c00080d300160044144804117b200ec5ad89b510822ddc4778bdf173e31345468bcd006a041c0018a3d17ba257400d89370652240c02584e104c6) (ReplayFast.packedGroup 6 0x2f4c42080110b962e7c6de4019802200245cf80010be6004c5e980210bee001c0018bd908be2f7c748800b01e60b9c2a8800d179e0a2417e85ed0bc602e46a38a9513a2094c0538095179a00641fd89a90915006614b8b86802b17cc2fb8b9f01c63a744d785fa802700245cf80010be617dc008800700162f3c5ec8bdf0052004c1a086911799004e00080090bc617b45ef8bd905fa117c0018551173e17cc2fb8011000e172418380d3179a3334051847707fa2d7a007c0e31d3a003c4f781bc801f1cac6ac87c50331000e0008bd908be2f7c17e800f0006004c4b38e54800700040048bd917be0bf40058bcf05122e7c2f985f70022001c007803f00062f3c22f841f07360e7c60881cd0066019c1b54003802a005c0088009173e00042f9801517a6008400780030bee001c0068bd908be2f7c17e85ed0bc6034c3ae8a95027e006400d8b8b0239006e1ef80a509ba05c45e9884116b6238c381893f165e24cc50288008033000400880090be600545e988411c15005e00080090be62f4c42080110b962e7c6de4015801e00045ec80c8801f003c4ae8013800200242f98011173e2a340718bdf0bee001c244800d16b6004c63783410a1e097434786ae80272a3400080090bee2e7c2f9800b179e00440038807002a2f7c0048b9f000217cc2fb8011000e12246318487151a00340058bcf05122f6422f82fd0b92137c0b88013017a0f7c12e8195166e089c1148161163e21241238ada802b2f4c4208e0a80272a345ad89a3172235644f089ef161e06f416581191a39003e0048b9f000217cc2fb8011000e2d6c5ec845f17be0bf42f685e301a6003c5e988410042004c00080090be600445cf80d317b217dc003800f17a600844208bdf002a369c2e58dbc802b000400485f300222e7c0698bd90bee001c0078bd310822f7c17e85370eba172c6de401398de271c0f0875d10d613a400a400f97be0bf42e48ed1185a0c1c037400797ba2bfc1ac8a7d127225844ad80e3000d0036008800b179e0a240008bd917be0bf400485f30bda178c2fb8b9f01a610e44ae835917ba0e44006803f001e33940118a8d002e2f4c0798021076e0efc66a80fb09b605040a18044801f002c5e7800d007e2f645ef800100122e7c2fb843908be25741ac8bdd05120bf4069800f091239544cc808d01f600c402c8360801f002c5e7800d007e006400080090be62e7c2fb843917b2117c1c3895d06b22f740088b5b05122f7c17e85ed0bc6034c0078bd31082004c5ef85cb14ea1d741de813f01f5004e4d48978801b000400485f3173e17dc5ec845f070e25741ac8bdd00222d6c0058bcf17be0bf40098ce5179a1a440068bd301e621040108c49076e36440158cd51c6a271c58489b10825005e5ef879f003d004e00080090be62e7c2fb8bd9070e25741ac8bdd00222d6c0058bcf17be0bf45e680b50d222f4c420802100262a346b188c28027000400485f3173e17dc5ec845f070e25741ac8bdd17be2f3400880b517a600846c8853710820bf43ae85cb1b7900460058bcf051200045ec845f17be0bf400485ed0bc617dc5cf80d317b610e41c3895d06b22f740088017179a1a440158013007e0154094802504b60cda009c0010012178c2f68bdf17b217cc5cf85f717b610e422f838712ba0d645ee8017005a004401789f500162f3c17e801d0036388c6ce832b028e03fc0088bd917b62f7c5e683f919da39cc000802f0e3a002c7088a6d179e005c6728f8f001217cc5cf85f712ba0d645ee8ffd0c2a3dec6cf80930cb238b47948b0915e6004c1a685cd0bf20c843e08cc904723a84204805b1cba009c0a6402d979a15445ed8387087227d4069825300a61ecc1bb83530b4e00f2015c4d5130d009e7238148804b2f3c22f8037039a2e4c101806719aa12042d9871e80472f3c01f84390512034c403872b0f8e00dc591802d01f6056c0468bf0803b2f74403801d0cb2135c53a401d90822f7440386591b19005e008800100122e7c2fb8bdb17b2117c1c3895d06b22f740058bcf17be034c00b8a8d0d2e2f3434888c30766027c0d283ef003a095470b401d82be0a242f685e301a61d941328dc903fa07fc7524017802200045ed8387087200245cf85f717b2117c4ae835917ba27d45ef839100162f3c14482fd0bda178c069800f17a621045e68691003a015409481231462096c12a824d002e375429e8171057d00765e6869117b62f741c3843913ea003c5e98bdf05fa132c1c8828908be034c29b856702e2007453784d7011a0f9c608824d055624040418280803b05c45e68bdd05fa19640b2853d16be0afc588401180022f6c1c38439001217cc5cf85f717b2117c4ae835917ba27d45ef839100162f3c2f685e301a600442a88023002233940008bdb070e10e400485f3173e17dc5ec895d06b22f744fa8bdf0722002c5e780d3151a13543ba85210f8a1ef40f38bd3010e0f1406284210039008e00f8bd3179a21043488023179a2f4c0948055024604740908a3104b60954052824d142a14aa011c0230b660f3c1ee84db0ba21d04046825b04aa3754126402397a62f7c6728bdd0a6e274401185ab14f1008e3b08e3502ca2c24271824c803f2f7c1c882fd01a6172404383c5060e1084608801d926a01442964011800200242f98b9f0bee2f6c5ec895d06b2)) (q (ReplayFast.packedGroup 2 0x12b45e98b3705e900360018011001a002c00c80f305ce004c00c80168027004c63783a8802700040048011000617cc00c8bd3001603cc1738b9f0042004c5ec8bdf0aa200345ad845f0bda178c0698a95179a0154094868f066e0a5c1fd878a803300045ec80c90027002400084230026006400080090be6) (ReplayFast.packedGroup 1 0x5e88249000a000400485f30bee2e7c5ef8bd905fa117c0058bcf05120044003800319ca0034546848701c63a740078015135e256c0248841100e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8084008006000000080006000000000000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8084008006000000080006000000000000000008000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8084008006000000080006000000000000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 157, 158, 175, 205, 206, 219, 230, 235, 243] 0x8084008006000000080006000000000000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

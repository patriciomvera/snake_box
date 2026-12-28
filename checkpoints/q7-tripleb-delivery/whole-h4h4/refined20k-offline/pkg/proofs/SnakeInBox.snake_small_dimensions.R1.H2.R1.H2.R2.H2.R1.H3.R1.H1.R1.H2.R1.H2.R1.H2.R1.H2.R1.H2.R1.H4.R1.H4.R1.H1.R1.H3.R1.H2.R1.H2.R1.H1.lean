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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x256641c85590c6d255e2ac86890e85255641e844305cd250e4a18c8492a7250c64149518d261ac24a7c479111211ba366c6cd0d8e1aca270c8330b7613842dc494d8b4a1eba4a5c485032211d24a4c48508e9251e41a8443121d25160c8847a91af20ec35888d70d5d250e63f8663190125062f685eb0a5d24ce38c89329273201c42645e78bd2179c29749378aa615b249ac689124924ce38b852e82cb059441a49318dce1ba4426492f8cfa1b7a494c8310c8e2472493c71d0bd2154c29c49258e221da43a349238e3614ba44bc83d05d6225c17342eb85d620f2256c6630959246e41986470b4a246a490c4731081247e33486b0923b20c43aa85590ad9246e419850b0f8216e248cc2b7056214b248bc835021210fc413490d8582243248ac10907dd244e3fc87e292230d8c1af8532921f057c41a46e58dd61b9429a45718ae220c219ac49908dd0cce19983350a5915d62ba8830921b0aec296490b906e1264484c08503bd241e37e87010a5d2416198832f0a59240e37d874492030bc417b853291ff3284658484990922bfa47ec84915f923ee4248afa91f3212457c48f790922bda36ac6d5142523d636a8a1091e71b5450748f18daa2832477c6d514151ca63948a0491db1ca450148eb8e52280246ec72913fd22de39489fc8e571cac4f348b58e562792459c72b13c522c639589e091571cac4ef4891908a264243fc845131d21d6422898c90bb21144c5485b8eee25ba40bc81712bd216640b895c9047208c4a848479046253a3a8c941108e1d44499482d908e24ba28cc82f0a31145e41785168a2320ac2884299905a0a6242bc74111ba1d1242ac71110a71da439f432b865614b2428c83d087a213e14a82e28a7f165c29f87070a712126579859d15e9209e0ad88348fe3031c02880cc8ef31e243c5852e8eb720ec16c805b05c11d2e4b3807912d11cae4ed859913b91ca64fc89fb021720d4085883e8e1327a443a89ea8dab281c3028a088ab7156c41c445388a626e44e344539092114c4228993108626144138975102e259439587290e961d6c3bc87090daa32bc65688f48dab1b5448147098e1224423bcc77912351d6e3ad89288e971d2c49c47298e522522395c7f112ad114e42288430eee205c41189a5134e26544cb89911302260c4bb897112be254442787510e5624c4499892d1242114c48f484f928202fc49d4849935226da423c847123a153c48f48478e562482422c9870c062622421c777104e25ca3bbc843108a1ddc3a8872b1286251449e8931126624b44908451123d211641189529087205c4b04827904e208c3f88954904f205c4b14823929617ec4a6481792b2165c4ad47f18e521ddc4a347298e961ca449b474b8eb61d2c493475b8ef21d6c48c47798ef21fc46568cab11e51fc636a89008ef31c2448747778e521d4449a47298e961ca4492474b8eb61d2c48b475b8eb61ddc6558ca911e11dde36a88fe8eb71c2448647518e521cac49147298e961ca448a474b8e961d446548ca711dd1d4636a88fc8e971c24485472b8e52244c395874b194a328c475474b8daa23e2395c709120d1ca6394872b194e3294476472b8daa23ea394c9090e1320b448246d5905223da342c009116e002a340c009116a002a331c0091166002a330c0091162002a328c0091156002a316c0091122002a315c00510ba001a302c00510b6001a301c00510b2001a2fdc00510ae001a2cec00110aa000a2ccc00110a6000a2cbc00110a2000a2a7c001109e000a29ac82f10562122299c82d1052211a297c82b105e2112296c829105a210a292c00b104e0022291c823001513e640b800a89eb1de400544f38eee002a278c685000d13ae340800689d3198c00144e78cc2002a272c59d000d13862cc800689bf165c00344db8a9e001a26bc53500051356299800689a314bc00344ab8a5a001a24ac525000d123e2918006891b13e4001447f89ea000a229c4f30005114627880028837001c27580048833001c2748004882f001c27380048827000c27280008813000c2708000878f000c26f80008787000c26d80008783135c00443bf89a200221c4c4ab00110cb6229800885f7114400442ad878e0022155c3c300110aa61e08008854f0efc00442a5855a0012151c2ab00090a861548004853f0a9c002429d854a0012139c2a3000909be150800484db0a7c002426b853a0012133c27300010996137800084c709b4000426184d6000211dc2670011052e13280088293098c004411f84c2002208ec11f0009046e08e80048233046c00241178232001208ac1170009044e08a80048223044c002410f82220012074c10f0009039e074800081c7039c00040e181c60002069c0e1000102860508004813f027c002409d813a001204dc09b0009026604c8004812f025c0024095812a0012049c093000902460488004811f023c002406b80d60002032c06500010186030800480bf017c002405d80ba001202dc05b0009016602c800480af015c002405580aa0012029c053000901460288004809f013c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f0005) (q (ReplayFast.packedGroup 6 0x27ee2ce8a0e8b2720cc3de85930b7927960f780f513f62792493c597124d196e12e865a98b70d5444c8356917f0d644358352806f00dc41d456f906215bc45f857482a720cc0a8887302a531664208477115211ca051c6030145311e23788408dbf11e442043ef87de20fa307c60f106d182e30588368c1b183441b46098c1220da2dfc5bf1065199e2ce86668d031b7c41e44d38d02134a2b6c56d106131162b788308c6f18dc41c46338c6620e23bdc59d04ed1946328877a8d731ae441d46b78d6e20ea5fac59901d901be2cb806e85b30b6441d4bf38a9e00b20b0c16110690b5e16b883a855f18ac15743f987f220fa5f4c3f7107d0486302812088ab198422a415d82ba20d20abc15710652f9e0a8883280c717ec031414d829a20ca597c153106505560aa8832964316642c141e383c620da0f2c1e5106d07860f0883684d318b41344b1183ce20da172c2e510792b9e170883a85bf0b7c41d42db85b620ea2dcc5b910652b66358883a903b1a0440e4ad78d6a20ea176c2ed10790b8e171883c8fcf1f9c42048258d0a20923f0c7e1108118e631c88388fd31fa442047e58fca2102500c7e3108111c623888408a73165c29c46358c6a20e2318c631107127de34284d893b322cc418896d1352274c4dc89bd135a208c4ca855b132d1cce5da8733176d053e0a7883293af1d4c2ac885685970b14165852c93ab20fc250883f0212216a4e2c0ab014e14b24e1c73f11b21d1249fc255008a031a46dc7af11b61ea249dc93b127d25ee5888c7492d72c44639474b8e9625aa4bcc97912f5270641d803300c20b6a4dac837011609540ef46b38d6620ea17ccb6705f22da24d9c59706422bca30bca9b0c2e2a7230eca9b0c3a2a724d8c25d077a03224d1c755138e1d0434a852e93431adc2878830933f20ec16c829d05b5266e35382c70e8126463158532931f2b6412e8ad693072aa45558a9b153a2a3c4478a8692ff2d9c3768b688c0f181c41b42dd85ba20ea4bec6410c6525de14a83f892df04241fb49698f7a237a0b1c1631069253e0828834866b0cd4420493d906e07b40f348e1888604a421348198b4216a429745139032144a12ec25d106921fe4a7884085d30ba441e48758b5616b4297485b888e280227ec54f09f903de07b85931065211641d868b10871eec35c47778e0e1c0c297472b86c20d74425472996ce0c0c5b446d58e86238439f4563927a25f4229c6d50e52205c4fb872b10fe216c2298777108621144eb89d9135221d44cb89cb12d2158c418487592de260c43a8995139202e44bb4875932225fc4c789a3136626e44e1485b90b6267c43a487f935221fc4d989c508a627624bec5af144124f651a8a33127a1c265118709144924f640b89f311da23d445ac5af143d205e45a897d127a271440b887f136925f64ea896d927a26e44e0493d902e21d64d489b090471d444cd48178ea2216c4d0475190ea24f44b68817104624ec3a8496d8e9625b249ec97912f924ee49d804d12792b96572862d15cd2c7e58f862b16412cb659686a7165d2e765f483bd17cd2c4e5898c470f923112589c83b162631143e58c46962720cc6228435188d2c46638848718dd260664886811925224664c8685193521fe42d89a3112225e4421898090b721fc588874b10b52c464bc897e8b5f285441c85af142d2bfe589883f052e2c420efc1df106d2bf6491852f0d321cfa57dc835087e2bdc4888af981fe05a40b14af7906a05b401f890e95eb21042f389230fc125e64bb808d12f120a64e489cb0af615e429a40379062143c414803695e701d4037415f90761a543aa85010d61056e41a815b01d2057a528c75511ad284e41d87551076142c34786b0942321043fa85d10fcd283e14782c504ed283630a86130dc9237e3d788df0f550c3e18786ed10750ffe61483ff1855282e18883090a65282641d84350eb5281e41b89df0657020c2994327864e0caa502c4751081280e1a7826f06a9280614a83ee93ff1dfc3c0852e8b7716ec41947f7808e0b8a2d3c5a71071121e3fb84871081063e0c6818f0a5919263248243106527f6136853293f7219c0eb49f9906604a44f3c83301ea05a40aa49e583de03d40ec49e3831e01ba350c69b0d4214ba026c04d106927861ec83d70a591be6215842d10951bce37986f90a69277e0ef81e5021e27760f885328f071e0c3d449718f761a443d543f387f221e41f949618eca1db44264945893625124aec835107a2554221894705c6056c13680e90a65248e38e89228cb3202441f8917106d00be01788331062015c0128027106a25744b880d1106e20e432c86470b4a25824edc68f0a5d271e38d868f0e8126de2a9871d0e81262e21e898a8e6f191c31947338e6e1ccc29a49a78d221e243d549a590ee0582311c62310990b9e173883c93272944533498d953607d454e498b852a0bba49cc8031271255e3aa8956931320d40b28879121d261e49886b2930b10dc425497598b2198462d4973976a0d945db497184aa03424b3c31708e5259640188071261258e5c58b9c92bf2fcc3288bf492a731ec4a9495d907200bc41888330c8e16944ae883712be19644b0c5590c69257e013802500ae21ac065495d804e009402b886b10d2032a366c6cd1075256e1e4846e9147228c23b46118c2220da14dc44f0535) (ReplayFast.packedGroup 6 0x30fe3be87ea807b00bc01e8bf2987b10fc2134c3b90761adc35c850f0f92053a3dfc7bf103913ae35984eb15b130de148877a8ec71d8c1cf883a986b00c45f94c2790761b9429a866f0d7122ee45d86b8984b0bf42994805900a209260eca4b02fe293260cca9b0c422a7260bcb95181b2ea45df482d935220b2604cb7118072d145ad4bfd9496170c5264bfb98521e846154bf9949605c4526436f976a0dbc5db4bf7981e307a5f8c08b018d2fbe31285348fa71f4c3d54bed94e229e25f5ca9b0c4a2a725f2c7c10f5519a6334866697c7112c41a4be185920b0c2964b03807e0572580cb010cea2c0a45dc8bb0d6d2f7e41d867310892f5e5d68bc0979b2c041418b02979720643d54bc5984230c21bbc3770a652ef6627844b18a12ee65768aeb12862bbc582895316152ec629d85389757142435984d50b75139627284df0c1d2e9e3398ba595b212ac35c4ba3890a11c25cfc83f173b20dc250810913692e4e3e687b50f6121de0f1887703c92e4624b84a30fc120963e788248f6f1f343db87b08c3f210424d887e8c331b9430f8618971f210424d894a918f18c446386369717140427e4b858c9218da5c0c12d0a592dee2d1859f0a5d2826296818f14111e363c6884107ab0f5441f4b798efa21fc5b6c497107d2dae0798b65820a2fd2504c0f302462fd23e5c75b14121f2c4194b638cd6199a5aec6410b4a18ea5a6c49b094e1f820bcc17302f224425a0c1291066169c39b4b39906605b40198152934b20d44d2890e966f09f43bd4b3585261dea599c48500ea0d024a5c94b10812cc60d481a70a592cb60b4816d12212cae1e983d10a5905360a6887b029d2ca60b4816d0a650fce1f9883e95d316944b44adb90821fcc3be8a008cff19fc41f843f079a2b6a572c2cd059e14b2571c7850f0e14ba30cc9310c321b92570c78515bf19f43334757873e1d5c41d4add92e62f0256dc83f0942041c1f74ad5981a307249dcc0317be24ea569cbbb17952b465c88baa95972e445d24aa196da2e0a477c8ef16ad29d65a08b5694872d045ae4a2995962b4a4fecaa1156d27b65508abc93a31dc454549cd94ea2a2a4dfca75152116be2d78a66937728a452145218a4228f24d5ca291479263e4c78ae91799263e4c78ae51779263e4c78ae3174d263e4c78ae11725263e4c08adf170926064be8adb16dd25f64778ad516b123be4be88ef11e2263c584497d95a22d0a477c8b711622b7456748b78fa227f455c47d18eea27b455147758ee2273454647718ee226ec53b47718b5e26ac53445af8b5e260452945af8a4223bc51f4521916e16bc515451f907204a40a0897d106514761de8770899f1dd4290444f8fa2147a12fc81b0a3902de12f80b68073113c01c420d899e0832416c751137a20b44bdc92d13a122de3a888b7125724ac4df497592ea25ea578c97515e12bb65768af0964f309c61b4b25984a30da591cc2718692c7e6128c34963b302460c4b1b9812305a58ccbd713c52c5e5d88bc6962b2ecc5e24b1397622f12587cb8b173d2c365b18b78958b2d945bc4ac396c62dea557cb6516f52ab647e8b4c90932b0c4244a99958a212254bca9915592a0654b8aac935f2a64557499d94de2a022b1c56314bd26662b18a5c8ea326643a8899c933326644d7489199122242585cc8711212c1e6448c8c960b321c64648b5916a291a4ecc8b51489158e45a85631491216642c8a2c916b2c1445a88f511da27644fac81713e92c1642c8a3095ff21645174891991622424a1cc7d128525ee636897a95e331ac4bd496b98d225aa577cc6712d525d6621897495db31044ba49f1987e27c2575cc3d13e127be61d89ee93c72f944f1497997c625e24afcbe112be2e745f6495f92be2fe2574cbb915cb2e8c571cb8f15c32e0456fcb6b15b72d5456acad1167d23f658788fc91f72c3447d48f9961623e2569cb0711e12b464c78acd959a2b445828aff16292b4658f8b22959b2cb4598484995aa2122475cad311d5237656888dc95972b34458498f95ba23de47b8adf1596263c56d4adf95ca2ba256ecab513fb2a7c4f6ca89139b29cc4ddca651357293c4c0ca3b11df16bc51348b7939e20b22d7c92d0b5e22ae47788b713da273445545af8b5e2862496c9bb125726644d5474b925a1d2a47fc92b0e95224647f88911302325a448c891193d23fe47f89fd130232524fec891193925d64ba8c57162631324bac97518c127c64f88c551626312a4f8c97518bd27be4f78c53162631224f7c97518b9278e4f18b9d17e1278e4af8bfc92f325e45ce8bee92f3257c5fd493b92762e745f5493b92be2fda47ec8fd12762bfc58e493b963e2caa47ecb2d167123ee47d88fd15fe2c6a47ecb1f165123ee5968b3691f323e447d8aff163123ee58f8b2691f32cb459a48f191e223e457f8b1691f32c7c59248f1965a2cca424c84911e2263c57148f195ca2bc2475c8fd11d6263c57048eb95ca2bba46ec8fb11ba263c56f48dd95ca2bb2458c8f91162263c56e48b195ca2baa42cc85911e6276442ec9f111d521662d78a1c905b20b4423c8f111ba22c44f7482d8b5e286a3a5c85d12f21d2c42c8847105a24ea286c50d10610b863c3858b0bb62c8213bc59d10760b843ad89fd04ed277e4ef8836810b165c04289e298df166409b810301d925de41f849712ed))) (q (q (ReplayFast.packedGroup 6 0x215c4eb8757069119c61aa889506a515be1418675107503be233846b01de1f5c41883c7078620e443a8737106632da268c83916f61cda077c3c7078620e4235846719720f0c0718599098e20e422e846708c211ac23485e30fbe20dc0778831134620ec65d8831078e0f0c41c8b7b0c8e13fc65e87530ade1d142b684db09a203cc63744d1877a20c441c8647107a0ad446285bb0ce2134429a86051202255441a4cbd873e0d2414188c4997720cc0798428997332dc4198b7b133218ca636c3c7078631b441c4cb7825a03cc652cbf5194a20d24aac04b12a90e7e1cf88930ada01e41a140ef878603bc34f873f196b0ef4659c08b06a9061641a8185196320f441a804308860b9c0308946995f191c0a54cad8c8615142b64ca98f4217ec2994c6d8c822dec31948c58f2623143cc42d7820a0fba071c2d701c52d8e21b872a95fb20d401f824b02c924f63fa87ea85af20d421f883e81df21543b4869f15f9038e07782d7098e12bc25d845d08ce118423580e290d31e140a341e3906e2c4443481e28d1f20d40b0886102c5191612e8af6831315640c3c7550e810616025895c828f1a3c5b140e381c6047e09b883481c70bec0718bf502962fd441c8999107216941af86330c6a178c08f825d127a1cac0898147140e06242c9414b81e620ca074c185030e1caa071c83901c603a43208c6c81c7038c069883903a60744087814b0c9224443958c6d1066061c4188b2f0066013c41d8c9f0d261d5465440e99072175c07180d306be20cc07486450c6e097441a8b2901f22cbc657890e98db034c41c85a50c6610a62f1883718dd0bee64d883881d3038c0698c6d02aa03a448840ef85ae131c41c84af09761174233846108d61034205840701de20cc21482fb023e32b44638c9a85f71cac17d8be8995f013c4884cad927a05e441a4ca98fbe1d0249ec25d02c5047e2eb85e3106e24f40f6811f03a90cb6155832d10951d6e41c825d04aa3154463442981de20cc2cc883901a610a407788331072326c3ad442983a6074408786490296326c65484290e560cb44e183bd122232b401f8834995b0b9c42b8cab8eaa20c2214c83b08521caa654c8390fbe248c2d1863299371564418475b9072175c64d875b118d076e347866681df03bc21580f30e5608fc0ed8ca782922bda077c0ef17ea244464d4ca5820a20fa64ec25d0c1d0b5e20782d68eb720d412e883f129e16fc0b183ef00a609bc299464d84aa209a16bc46708d63274263883905ae19344cc8833025a1d6a326c8390b32193403c8831123a1564285850f0c6620d4419812b194932764188c9c925320c4285892881df03bc488475b906619243ad4ca582da054a651c63704ba0592650c05302c51d6e0798c6c8c9b17b43ef88310ab2268a16bc46708d61d6c4188421082a0cdc19c846708d6327441d883905ae00cc02c804f1066191c65042d790720b5c0308055194219344cc8be69943327c2f189a5106d327664e8910993f256412e890e8eb70cdc19c8ae70eb60a8c2998831193b20e42ac8c9d0bc620dc0788c6f98de20d264ec839193a20cc32386330b4e20d407880f917e9327609680ef17ea326e07c8834993301dc1a24c97819602440634c9596a220f45b88b7312fe2cf453a4c9387723246045834e991f1a24646c7550e85322e0e8811503a9322641d828115cd321e18a8293166d32161528532990720cc2c887bd0b71320618b848506812f6e41a80ff02d205825dcc6050a691d763ae8761109921664f48a39106a20cc5128bf910b22c665208a5491ff23fc5dc49eb97b62c6249dc9eb17b624ea4f7c8ff13dd257e5ed895e95ff27a457f4a29960228a247ccb0111f11f464f4874b0fa22af247dcb0111f52ab65808aac93b327a44ec4c7f93d2216245ac9e9116925f64f48b010e9625f2477c74b13d22c0447749d193d21d2c4e8477593d21d2c3ba49818e9627a45808981170514863a589e90a4122de4f4874b116d31f63a589e90fa22ada2d7c9e90e9616ba416c9e90e9620b23b8c9e90e961dc45484bd98ac62672576c8ff15d925d647f897495e323fc57849f191fe27c2575c8ff15d52c764f58b1c963727ac58d497997b625e24f1cbdb17b2278a602c9eb1809301e4f58c0698f715442aa852e893f1d8440e4259893e10ec1da8259098227da63ac5510aaa1de2083c10717e931ce296832718e30a4c1a74c6d829e01640aa4c6b82122c42634c98d1551319e3da87b910990a5e14b883e8b7f10fc08288268b7720cc2df88c50b751e963d2863298c32a6c1048a9c98bf0ae415f852c98bb21042f188090fc1315e5c884a118ab178c41b4c17971a25cc60b4c53906e128408481e098a330cc60d8c1e989f193c2dc4c4d98521e8461542f58e9627a451c85ae85e70bcc17a884a98931da43a44c018e9e1d025ffc94315de254c62548cb8c12232c3034bdd880a20fa226c443089a1a4c5e6c7bb0f61266632388308ac727a44cc8bcd146e2ef46248562979b27642b14bbd97f2288a4f5cbff0f1a30024f4c9e901ee27aa47fc83f177a20d23a5cbcd0e96143447f4bcd90662f343a588310a1e23fa5e6c83b11fe00d43a54b01979a2c0441d4bdb97ba2f6c3b188309897323c4484c4990b222d242dc85b107d1e863d0879f0a69310e225843f0f613106146835f117d) (ReplayFast.packedGroup 6 0x34de08c85329a6b0c5c6964d33979e303a1a8c34f11420d42698c03301d2054a697cc17179d34b64888c4106aa02042994a998682026c1a448dd958e237247ecac711f928a65638a2891d72b1c4754981958e2a62424cac7109125f6563897c91df2b1c47747c9958e260221ac7c9086a20ea695c0ab008a2fca694c47d0902301a693c83f052a25dc08883ee9a4b043c2994d238216231c41a4d2186b202541a74d1f892e128c3f34d1d86260c6c42b491390821c144894ce98f0233a25f6caa91306185c5f64d1b8f022ba25eec7c317ba14ca68cca4b0b8e293268bcb670de22da268ac98d154932a65ee8ca88907120c269443188621f2441d47478e9e1a243a34d1396ce2da43948c2481c7038c2f587949a23090c2b64ca98f8632a2687c11107f1343641f8109118d342e0f981ed1095342641b81ef0202078a431c83d05da218c17446f396ce1bcc5b44d07907a111c02582e298031a4c6004d0590ea20e2681c447107933b618d87e0886b10d43de883299c3022c1d8834e959321043be817c958f2b241218ac6916b22d45bfca3914812df65bf831b16f9335e5f1883e996315545c5453f8aa614fa0c6c18d079a041a143c2870ef517662e585d70bb220dc4208499063e131c4ad47938f2623543cb4c15907a012c1d982e2980f05bc0b5884a980b14f429c4bd58a66277403b8cd719b2338405147f187621fc25e8ca2519fe20cc52a8a5717f228dc4d542dd8eee0b72452c31b077a22944614bbb8a1e2b625a7c4db19d905f6382885a82eb05d40be8910952f0d1c433834890b71fcc46943d5907e125c1ea885a935f1ef45e5488f952e26bc54d8a9d15262a1c4478a8496971fd43c84b1d8e9e1c143a44b1b8d4a1eaa26dcc4509b615b2469c8411402234c3f4444188822d8a4f1c72b109612241a1498f93c6263a47cc9e31635237646e88f893b3276452c48b5916a296a4c7cc071639257e6038c149277257c5dd8bd091fb24ec580874b13d2263a47dc8fb160223f45a74b4991f62d2a4bcc8fb1691257e4af8c048ca72f544bc4243848620cc329883092bb32c44ae4cef802a33ba5bcc78d16f116fe09b85be95c31c5c5704b6b82462daa4b7c83f093225ba4d0c9a1107530de1628c3686470f441914d0185760f2c6434bb98dde282c3788bb890d31c6c43448058ede201267fcaff1375232e465883699fb1a94351852e99f719cc3dd8ad88ff31fe43f24cf990121f9267bc5d7140133d633987ff0e4133ce486877a986f0f2c61b4bd397a625e2678c04917e533be5958c3683831bfc0e04ced89d614d2675c83309fe320a674c58b164107063bc87f90ba20702481c3b30721156e3a98902819f156c41840cd819a218406749eb93d62c6a673cb3d16893396349883a99c7033443180d099c3023c04981d499bf2efc5e7cc05179e257a66ec64719a51e6e3cd8c2a99b721dc41b4cd9813602840ea4cd7812e02740ea4cd5998e26c22efc5e10bbe14ba628c9cb01ae2722625cc0b181e308c5938aed1286312c4a98aef18a22baa324c8390c92334e31a88d10c65334634e88c2999f2d4c36d8b50999b20f44bf883a99972d9c44f8b68861f0c3c180883c95a72b4c49d4cc990721a8c3528cc90a5e177c3194cc98d4621d24edc69513b5331e0258834998b20e432a863f0c6d330e419815710be0552460c8390c62230431c45798af220c22e7c5cf0a8e2ec2660c5530a76173c6524cbf854614ca65ec1d10132075a65dc837150a185c5478aa4989f20cc2858c4e95f325843a1455d95f220d20c3c55d030d230e3a388c30e7d27760f789dc9973121423d427387de09cc5f44cb7908212640c88c58995f1c3c389852e994b1c4c2a3853899432a6c54e861d0c4e2132191c323155709f41588c3693072aac4c18a85151d225641e82e9112a0b9a600c705180131be1e58b3498db13fc27e4c1398322fac29a48938e0a0b763a9874085b720ec16e889305b510362068407121d2706043806e933f267c4e085328faf301c60944e9852a22fa214c28906b1045e221882681df181c322853281c7271c3a0869512810386140853281a703bc07184c708ba119c230846b08d2045c06987d7085203dc07988330f7a03cc4198839106232bc07085590f2231b4274442988ce03bc235846101a620e42144c6d8b4613fc2dc48c591260d1208fcaf70a65034e08f8ca5118a31bc41c88310ab232bc31b825d01a6047c636883e98df03c42994c6d906a10fc65085be918f20fc21f83ee918b20d406987c30fbb20fc21f8be88f87100c41f4117907220c42ac87dd18de047c0698caf0c6e20d412e883f087e16fc5f481630806045c02985328f2b15842af852e8b631d5c3a783448aeb20e42b08c6c81df1df441c8c9b01dd0e7e2f181c190121faa0a5c297117d03be07184c708ba119c235846901de052c08f84e91949052e071845d08ce1184235846918de052c41c8831195e034c46287d7118e18cc12e87f30fde1fb407b87950f8e1f0c2d8883b073e0d1403c81c10ada15d4588874d09ce195c4264c6f994a047a274c839106232bc2cc89230ade31bc41e80f3106613a42b7807919720d0a274c92910760ad4274883110721d4c3368cb70e8913a61a487570e821d142748cb7928232da65cc53d0cda14ba65bc3bd107a256412e818498df)) (q (ReplayFast.packedGroup 6 0x26045564b0790922ab24a1c943160d2c164a18b04961f2e245874b9997122e6a560cb89173127664ec8d88916b22d46c448eb958223aa6c3ca571b0d3866251883e927f24fc41b4483890620e24b3c967108136366c688309abf357c41d4d6d9ada21026a6cd4d1081385e3b4883d077a012c1734cef802233ba1ccc433073116fe2df88348a2f013428b4a87950e35e2152c0a1054938462c58e109b030afc6c0408580ea02120d3c1a70352317a03dc0a700e301ec0384127824e048c2964c7d98fa28a26c0c1271b0138560ef80931621384e55289ec950f2a1c6a94305860a27723e8c7d111b932b665688309c231eec339879097ab27942428bd499a31da46684e0f97b226fa6f9c7d7181e308460f8c31185a2bac4a94c0d981a194a6accce111cd216642c8d8697a32f446c34b8794862dc25b9cb73170d33863dd85ab0b5a353c6f9463984ba18e249fc4970652338414983b1011635640d381a9138a24fc6394a87950e2a92706c83514722fe43e44e0b851a22fa604c2951811036e4e580db13913826349896b8efa2f324a9c97513de250c4b58b0712a62242703c3b90661376e2048dda9c0b190c701cc7b0c6519a62d588751a9e19a2543c617150d38060ab8d3e9bff0ec46594dfd96a22d6a6fdc69d11cd37864af8c208a33013428c4d6596ce2da468b8d6499972894419883514722fe46f04c95970e332c64a4df996b62dc26fbc78d179934566bc8d149beb11ac22e81d09a07335c3be8bcd0d16340a6f9c9ff0f6137c63a78def8d261d026ebc3b11bad365642084971b2937ae1d88dea957f2afc4754ded98522f7461544838b96190c31b439989620e642414deb892e0fa41988b2a9a07340c41a4c71892e14b44828c70997f018465f4de994aa361a473c7ad11ce1ea26f3c4350efa1eba6f2cc5f166932261788c8886630cc46eb4967890a259a6f1c90519de14b25b8cb71170d0c161828d0a9bc326ac5ec4ddf833a067c2964ddd812602843384ddb8aa60b726ecc2f1055d375e043834e9bab178c46041d5938a27020e9c1d310e607526e9cbd914f53746594815285330a5c14c4be79406277216acbd913990b4e16a82d317cd373e4b5895285fb2d9c17e8b689b9b19cc6a542eb907a0a2417882ea9b9735a43158c129af329ec6bc4dc98c5620a255dc8dd14f62aec6bcca8519762a3c6bc4dc795762372038c07100dd32161ac8d2119093716045893e90bf217c41d4dc3906605b402d81529b8309745c24c099a422402241c24109052b9e6048b8690bf2b9c42f82de916f22dc5144dbf814e021c0634bc5963e1f5c47fcbc511fd36f628386b28f4330a43d08c2a865f0cbc6374dbb972e2ea46dcc973177d36de12f85149aab35542964db5810e14b26d9c74f0d261d226d8c6730f761ffc3c84daf94ea362a6d6c6930f6536ae419850b0f8213826d0c5e11b4136a641c85a50c65369e0c986329b4b280c4ef4c0996a620f441d8b3d05f230226d1c7530ad936862a38c049b3721d46cd4d9f93e22ffa6cec50f0ebe19cc56c4d9b8f761a2c3d94d7f8df635fa0c6c9610e9103ce079818c9b33090c3238d7a9ad32a6c6b48a9c9b2f03cc5fa4d95865221fa6c9c841063e2e8a6c8c6030a69363e0178d8491df23bc6c54d8d8aae14042b64d658dde14d26aac90513f52bbe57789529897090c31948fd96fa35546b288fc9307260c62542f59aca355417a48ff930623fa6c5cb7d15411f466aa8d650fa12c3e5be8b0e92c72df44b148ef9aaa359447749d19aaa35944e847759aaa35943ba45219aaa148245bcd551aca22da63ecd551aca31f22d7cd551aca16ba416cd5510592f666b289928ee335946aa8770950735945ec45639aca158c537ca6f1505250e4c1894292a7260c4a94b8796fa2e1a6c4cd6514d9361e6b28a6a97132df45c44d7f8d3a35fa6c2c03b17e5360e3a985590e8136060188d2a9aff1d4c2ac8c4892fb156431d47c99aca2df46aa897d154231dc3e44bff93062bc45ff4d7d931a2a126bdc83301ea330c08c81d68f432f7430187a09af32a9c53889cc9aef013c1774d758f7a16943d54adb90821c1456d4d738d3a1d0a6b8c491093a301a4f6c9ed11b933de42087f519ed35be3dd877d0f5535b63f288e919d90a96152805d823a14ca028c05100ba26226b5c09f00be32fa3fcc8410e0a1fe263cc497094231544204c7796a2332c5a94983907e31dc2518c7892ab2a544c1417992aa20f20bac17902ea1caa6b4c209040a14ca6b3c12b10693596530819314c531a641b8a87152631a20c9c8390bca064c41b4d6381b603226b0c28f0a59357e01982f705b52e063eb8c208d331a6434f852e93fb04cc5c0450d93fa28a201ac50d006a20ca6aecacb15a5355e41e83b90096355a6a1c5591a85356e2978caf0ccd356624d89b49aaf20f422182b505c5351e6a38d55932a033c4cb4d5394f62a3c68a4d5192f22d7a0edc70f03b5353e34886970a5d353624d8317090a2484457894a9a971eec3cc4d498ba6175429741ff920207fc1794d47937220b26a2c83b0a021a543aa86b69a87191c31a42d7907e2cac14a82d69a8316ac5904d3f81ee1e42493c08d0116249c41b4c9189423242649c2950942324a69ec3630102316a505cb6714162da269dc08b06a134e646e8aa515752ee65b38bb916d1) (ReplayFast.packedGroup 6 0x2d60e983d701c61a2441c8c9b10aa22fc074883112ae062434488390032326c42a83bd069e022c04688bf03a61f6405a883481c710dc2994041907a0f5c071853307720104077c2e3016f110c41a4037868239f41a1875708aa00dc3ab80170b3a005441c842f121a1dec418826f0ab2215c38e87df09a220d40948b291672054c29980351a22322a01bc83b01de24d43ec87df06be02dc1af883901de1c7415381d307120d2c1a68831106a2ca401b40b7816e1dea22ac017002200543a34209906a04a422187d081c720f441c8ddd014202740f8809304121c442d8883701c620246f780cf19c6348c64e44378142080645f85b1126902d609480b50882080457e810b0c150f5e0e98839191607bc087811903fa326c41b88310bc61d545c2883504ba04a40b281630096110441e83a7926a22fa168c8af098e1174234833b002e004400a883906820b44263833b08d211741a1846b03a639f445784bb095e1184152883b10721c443ec87df07ae0d7c41e83a704ca02da1d3cb35107d0b463a380ef8eae215c64d40b7882a108401c80b5906a2ca41de834f011a022c347810b021e03ba01cc957106100de2ce88390ab213440948757002200541d083a5074e00e405b80b5019a08ec37c815300ae00da152c0170b3a005441c842f121a09f44628bed0ef60d0413782a70eae20c42ac82a503fe0b4441e885709ae1f7c268883502523742152c8390ab209f400b8015121a1dec137842f0b3a355426b87df09a220d40948b39165214cc15281fd13c610dc22a4d559072156400b8011002a215c3a3cd5510790cee742827d1d0a098423484610e8e0cec45f4747898e20ec742826304c21d1c41e883f1d0f0ee468388349d0b131c382846910720f5c41e8e8393ae20c25d5cbab1081335666a86369137226c1724c69907619cc4a8c83b0f7625421ebc3d713f52316462834297db02844628e7c952b29e46348a9517d932363498c8c9d03007c00c808112220d5273fc8310a8a1d4c2b84e7d814202641a14e7b907615bc3dd88d69cf30c5414988be86b712841ad4e778a5a27140238c969ceb20f414a83af1a0e021c5f04e73875e39c614a8d209cdf32141f94e6d98a2036c29947719a8e2bfc5208de914f61dc4543877499230a4c6484e6b98622ffe5758bfe9cd321d46694e6799a220c2732c83502c609cc5944e638f7a1eaa2a1c75f0a8539862968ae51a55186e30d86189c5b2cec7164df7879237da60ec841124628020bbca4b149a20d460e81769b4b023406349b5906e03f44da4bd98bc61f823e8c16d008626923dfc64b0fde1efa3bacd4715fe29046f489ab17b21ff453887750fa22b566be89ec93e327c456a4c259a1214ca5d5c49912412d361d7804300920c9c64248518772214237bc94116991bd637a86f686070c0c61247478df61d1a4fbc2e704da0b8a4c3c83b0d16261a36bc5591681096e14b86d705c5081e12e820683ff0bc417b81fe8407096c4fb41ff840607fa394cbab10750bf65b88da505fa1ca46b4850c974f2e9c41d4e5f9082175c4894e038c8e380a72ec255106d396e42085e319f105de0bb85329cb318e40634e5781a60b2a72ac5331202010c1774e5384aa245a71fc13f1c7d3946088811b0d1d22ee45d883a840f042c4134203840e080c2994e4f81fa07aa724c83704aa3922726c19d16d5349e41f84971a4d15862b0855f0f2a1ddc67e866691a3393441d46f78dee2132304c6090c16234441b4e4d85c60bbc34486ed0d711e6e3cd8c289c97064424d89209c9320dc24c810903bd391e41b849918d539163208d490c65390e21788e085af20fc24b82d69c8309ac14e82e490c709ac14e88629be72e846dd8add179e194c6f94e3f826e14b26c4c04b0766305437682ee9a2f1df41cf4c138c8615643194ac396a220f45868ac316ce2da468b8b5f0dde25e46098aa5954a23aa674c7ff0b1636246744de59bca14b271ecd6b18b5376e4bc8dda9b6f36dc28c4e3b9bd6365271cc7bb0d161ec23c1c7030e0e21d43c149ef906215544f74e3790ea37ea71acb75161d274663e89d11c6138ce4bf8b3c9c63185c2864e2f8ce61aea716c83d16a225fc6d74721907a2d4c17c8df886cb1c8418983649c57304c2fd8d689c53021c62d436586ca316a4a1cded186122464a188909c4f0ca41d88cb29c4b2efc3294e23983220a2710cb4916bd387e2af89fe8e5f271448145438a861cbc39040f3825a03ca4a2c485062e25126d2cb53107a2d1c65b8b5b16760be45b84cb3893632ca585c58b0f212c165828b0a9b27095404583b11b49252618b8948997732ec6e349ef90621d7c2808cac915b364c45689ee9c3b22b42384e1b905a26aa6edcb5f1b9f2dd45604c2f86660cd24f7c31f129125d66088c1f18662bac4ba89431122373c4f78ad5985e302c56a4da1967632da68ac3170e560d523a3c7690e8d1ff65388a79137e34523fdc7fb0ffa2582685cbaf178132de5218b7116e625fc5a98a7492a730b44a94c7d94e2242e3ba850d1afa31f2412c8371b0214b40d4c1a91215202e40588248617121465b43059a160c2c18241ff83fe07f4179490b906e09544854d898bf217d2654c5511b412e6e6148ca918552e264048c3e9307257c4c142d78026003c16b49818786376a47dc98111f5212642488fa955b)))) (q (q (q (ReplayFast.packedGroup 6 0xec41d80e3006611ac22e80ef03a61094418846908c2131c05b8839007620ec019846b08ba03bc0e98425098e20c423484af09760cec4628bed050214cc0fe883501d22d8a05bc83d1072156405b8835029e37745f68e170ab5053e0748863053e0cec462410f906e20d40458cda808320e42f1807700f21564137883d10ae1c6c38e84d1008220d2070c1ef01c103a641a85331652043c34740e3807620ec21782da81c307c41828307061a14ca05ac07717da074a027c757122223141a4807701c100ee34984c71072038c388846908c200ec620883e80771184263870508d21c440a7856f10621d5441c85590e860ef474080d30e3a1f7c38d84d101de00dc22e846b095e00ec1218873170a097441a81291652013c41a8b29025208fc0dd834308822bdc1d3404f83a601e403a856d0a5a143c022840d165d00ee23084c708d21c444188755107215643a183bd1d021c743ef871b09a203bc01b845d08d6013c03a89fd016a118423487111d02034c01b80750a5a27f438e88390ab21f7c38d84d1095e12ec017803b01d205b441a40e982a610ac2058bf3106a103412580c11a2902d629980f503ae20d4087811902aa27e2027c4c70e0a1c440a7856f10621c7441c85590fbe1c6c23084690eaa1d0c1de8e810cde1f543ec87db01de117423584af0976074c6fa8c8b19020d0c07b8533054e0d843c980e9009e04a441a404f8a660ef441c84c70ab213443aa803708d2118425784bb05a60e841d283a30536083402784070df2329a027c153009e00bc02b80b5069e26c410588351ca6082414c420b906e17ec27285350c4a183c105810b15f90e9e692868e82ab101c347414f9062053c41e84c70e221f7c3ec846908c211ac41c84af097615644ab83bd1d0220fc6208155106a0d34094843f173a2ca412e824b04aa331434786370216192c303860f011a13e468a866112c105563888e81107215643ea87df0e3a1c6c3ed87990f2610c407b88351882134441c8129165205546e0834d906a04a421f8c4115ee0bea0a7c7bb08c2131c234871107723a0406987d50fbe1c7438d87db01de00dc22e846b107234fc41885590eaa13443a1814f1072156438e871b10ea312a0a7c1d103ae0d340a78075085e21f4203852d15b21ae4023850f0d8a380417381190605053e41881d100ea27f4296814f00622eea1a6c45d08d6074465e80751cad03be41c80ef19350bee41a8b290a6603fc3474263821209540f540ef907e0bec077883d1072175c234845d08c211ac2638835025210fc5ce82631072190c41842638c6e09742ae8af7069a1d5c418833b1882098c2998c98869b20e442b871b0e3a39a21a5c04d0d010cee38289d685f703bc41e8839098e326c3b487110d3a1cfa077c0ef1072175c2348461098e20c460982fb05a10ce60af8b4b0b16248a17dc8390bae190c4ac825d106a110c09485590672215c3aa883b085e0a0415a8d5f0d3a334446183bd00963a0417d43399072175c321895904ba20d40948c1306721d5441d82b50f4e1fd461f88c3077a012c32c8e8112b90ce641c85d7182615643d3874085f7056c29940ef85f61d5c077883d08d21174457883508860ce441887530eaa2a6441d885f1a4e240219cc2b5107632aa17dc83505f61184388846901de20f41dc8e810252110c0258831023e2ca4596842885f720e42eb84c705f61d0441887a718250cbe0508532816b020404380b481df131c41c80ef0e0a3a0a088c83f02d205b4594828d1cdd03be088883f08d211842638c4101dd08063888cd0822320d409488390bae11a422e8461095e12ec08888310c86256412e8201008a20fc21f8afb17b626244138af7117e2ca469683e51cfa0eb42568c06840320c441c85d718260804168c71b054b1c7443a4201898e11742348037106220e42ac88570eae2a640698b330a59044626380ee816b034c2964037816a20fc01b832e81df1c447334037915e131c2308469006e02d422a86a70576099420a8421107608041f7810b07f204440778d0d106903be41c891101c61c443ec88390bae00e41de834f011a03bc57b426384ba2bea077c25d0c0d02d601b846908ba118426388af01de09f441d826304c211a423084c7067202d441e8201854a20c2077c0ef04fa20ec130820106c609ec13082d1106903be131826101dd0b4641f81291652231c21f80ff0a6600fc418811f9072175c3218c9e816b20fc41882a51d0d00de2348461098e00dc41880b504c2098c13e833910760a94077c83d077203bc66340b5802e004400a88af0e8e20e4263833b106215642348461115e047c05a88570e220d7c14288be823f047c149883e823f20e426380371062156403b807908d21184457877b0d4e0aec20584150842215441d892912ae06241de87d90fbe0d3c046808b106a2ca40a9868f0a1e042c48e8607048609744f3811e854b1d541d3426f80ee20e4418855900f220d40948b290886012c0208999193d02d600b80150eae1d5454b883b04de33ca020cb29025210bc59c81530a6600d468889f8806f0cec234845d08c211ac41c84c7095e12ec45781d3006e0cec168827b04c6098445784c7097612bc235846108ba11a40e982a5107616740204037806e074c2ce826104c609ec13e883b0083010441c8689016a1f7c071c1891061) (ReplayFast.packedGroup 6 0x2444146834905420fca65cc3d50f550076011801d197133ce146883e99d32e845c68b95175e2b7447c8c170ca61f5c5918df299cb368c41842d7907e111c16b4aa990761a4c419883b0f822d3a3acc75918592a4e5498aa899c7036c6e54cdb819e2eec4718c8c99b320f45a8897f1bf12d3e418883b0eaa142c6d58729169d334e04980a106a9266668c899881f303e40b245778a8a15da663c6a70d3a231a24fc64b093d25363de894c997324441408dd899631eec6d64cab98f2347a654c4971971256e4ad8840864f09f41934ca78fda30fa64ec83d0522341a61dcc3b106932663a6884c991720d462ac04b189720d40828c3b888e209a617c84109321bda28bcc2f1081097e12f851693cf0bc44f3481d8f72192c3ac87ef103930b63a188e30e81304e6578cd08bf717ec420414f829e2eda5f3c9111189247e3af891e97cb00fc6b14bd9924606225ddc693030d2e3e41a816d080d2e262808cfa970b2f4c5e7898f13051b5e36b883896c7347c69647379072169439b4b3591aa1aca597c6931add2bf6593897495af1a9c4634a1184ba20d401f80510b7e36d44d849f99a8e332a4f3c28105bd1f462508c72827f20d409f80450fa1278e41f843d079225da4adc49712b52766463883e830b061441e4865906a058c432816493332ff46c88176816f02dc41e47338a5e19f46ad45fb8efa23921bbc7330bf60dda4c2c44101fe14ca49ec933073d24be24b83171881245618b8a00859f0b3c6c748e58fea19fa470c42f121a21f2466c2cb11c1231e41e83b9052a341a3dfcd6719ae1efa45dcbcf1b7122e6420877d142122b64208e1d1409228e2ac876d191d08263bc8208913721041e484c71b290c3641d830d0d71220e01a883a807b00f4296487d825230f22d3c6330c6e20d412e804b104e169c095883290e726345f5883690c71d1c418485193b2292c45a8c7f0fe3289451188831499144641d80350a210e861d0883a8b9b173467447df9b2620da3edce3b10810c9e1938de48fb322ec61d45af9c7e3982074c5af01d11ca6394883285fb0bf441e47d59c0620e230dc71117110e9620983a485b70f0c16d45258a4a186a3e8ce5310691efe3e888348ec31d843df47a784fa39ea3cac85110791dc672588408e8f304c41c4735915a2102380c94910810c2e18588408df310bc6f346f79082228c623467f90821f9c4728a008c8b0aac41c461f84ba369212dc3bd04b516c666988388ab71c04654437786ee2ed21c6ccd9070b01dc462435b803a00640bb42cd85020d7c54b4265871a0e0c13283850cc220fc41a808b0b62098c4ee8023051a0d6a132c383071a09946e2883484cb0e2c1c2818f04ce187c0c782b910760b3441a826504ce156c704435b8b62022c488835a8ab7335c41f84a112290b3641c838b070a2e3c16782cd031e156a2d8c25509f1156e2ad82bd107619143888599106a0b1c41e85b10f2a1a9c3b487491955191604588350ab6040c1c18385071a1914330c4a1107d191612a84f90c1d189649186f68c1f2f9c0f545b18cfe21a22adc38d15ca02244d944f981161fc2272c77d19ed05360a68832896b368441d44ad97b2210222ac8390b4a3912220c16305a634da21bc4310d4e390c67244318d3a20f2215c3b31ced10a66168c631b3d0e9641988190f820e92210c099011e078220ac1ef02d204821bbcbb706de0dda206c5d70fea1f9a205c27d0681101e021890e87af20e443a88c10c890e9e6ea8838874b161c62743a38766012c64b43a18aaa2e2c28086cc866f12d4269428784f60a1a186c8b915ad0c16244837919310b6e34b887519610256050809503d50b4e0b18053104d0aae31a88cd0c610a9e103829b90f6057214cc07706c60d1213cc83d088e012c44d8d0684df1df46ba426d908208fe3888e5b11d23172106c3b90191082e03b81d2841316945f241fd8e2633420ddc3bd07621d0a0bcc25d04aa20e462a88c082ab343c1f7414f8e621cd4426414993a2043e711850c81df09e414340e98ee2371a069c3bd0ed20d5205bc769125d00de41c80370bc611ac02acb9f106900de01b88331072266441885591b5101062eb893c807707bc7274037807620ec01b80411062131c41c8559006e1a9c449803b10761054212842f01de11a422e846b03a623145f6835f106a03a457b875b1671010603a807701a6243201bc839098e20c42ac803b107603bc22e846b095e12ec01b81d3021e0104235845d01de00dc0e980551072131c4188559007620ec23484af09760d043ab80b71072156438d871d0fbe21d431940b790ae02da020c46b08ba03bc01b81d3084a20e42638831007620ec2178469095e12ec3238d99008220e42ac883b021f1c1419d8753016f1d1441e83bd03fe05e441a4041918a34c4488403780aa20e426388310ab200ec41d842f006e11a4230846b095e12ec03a807701a614b401882db05b21d5c19b804105e209b441e88bf0e22215a020c041106e03840874055884a20c401d883b006e0154140807500ee034c296883b085e00c403b88390ab220d40228b2902a61d6c0714055884a20e42638831007620ec077846908ba11ac25784bb03a602dc14e81ff107a0cec4628bed07120aac02a801b03fa20d44c280e880ab0aac1c48533197e0154186884b0292038e4c4883e816f)) (q (ReplayFast.packedGroup 6 0x1a240dd451582561d1a1b5ce97091e11441b58ea519ae3a5412fc84109ca2b9c704871b0e3a144471b825f0a293a96751887b1d2e114402682071d4a3a9e42084e50e361c74491887505c13a962428ea3165a3a5c24784510ab20974321804d068a0d241408b29011e025c28c820d019226c428d883d0762144c6478da90a210dae1b588411d290dae41f825d009a3a8c43d87f51d2e11447528ea10cb238640b4816d091e156428c836b1a5a146c1de83b10a26323c28885b310c53a9675187f5009a20fc01b8be790f605a40b6825d0b7e10fc48b83c9106e238430d892f05f62f4403983ad07762f9a751c25d009a038c6b387469b6f36dc2884e918b563a42750c84119e61f9438e8ae29d3f20f414a83b904f135360c88d4c9d2f3a5c74d8e9d965a3a3454b4e9b8e8e3a66095825d009a038a74bc747091a16ac7498e95809a3a3c3a34e9390823a4649184e49d1f097409582cd090a0a6459480e29d1b20ec3aa856f12a13a2e5e88cc703752f9e6948be69d1320d434588e70256038a306c6870c193a1e38889f89d0b355441f437786ee303a741ca711c8939f639084b49cf70ef43b4808b140539de14082a104d620ec5e6878d107e125c1f947f7907a10f43fb4e718b561eaa737cda514e22a52734c83d058e06122bbc6430aed399e4208ddf0e69398637382d50a1a2d4441e8daf17721f2272dc087136527e63aa89f895fb257c6108afc93cf279c41d4ae18d4e0b1c3a1460d8cd62b820a0c14110690a9e30682a70c1535964198129085e2ce23cecc290f3a30aa0eac42f03a9344e5d08dba999b125c73846f38de6359441d82f91079282e6898a0b1999395e41e82c7118d3176420871718b9379e71a8e4f1bcd34ee14a84a1077234ea105c1f10415394e6e78de91c9f31dc5ad489d85d222741724d8796d20be4360883c9aef263c58f491f9076276c48f852e80b7016c6bb4d5599ae20d412a8109007e1e9a304c60d040e1822629c83d002e00545f08d548d9f1b3c36486b8910b20dc0458b9d110a314a441c50f110533fe67f8d8714721b9a3d3c7a71069393612e8e469c970ecc41e883507460612722ce0f1a7237446f7c98d1bdd0dde5e78377177d382e41e82cb118d0dae41e82951aad0d9e5948e0b16520d9c1b58c069c7f20dc5988e489c7720d40ba868e9c0f125c14a8e069c5b210424b89668fef0a541dc883d05961fdc2964e1d8932064469249858dce0b5204ac497106a04240458cb303d6280c04a89849c070ef43b48bd09c0319cc3a786b89bf320d46fac163121e03fc01f89109be71da4389873e980b154c6024def950a0b52541c83b0a161d54359482d905a361c51c8e1a8c632a0c69a42ab8c6218d4155819304860e32698cc351a61283630a8a0c9bd32ddc5604b9996ee2e626f3cb77161d37965ba8b98958b2d245624dd996922d826eac97915892a9e55388ea9ba32a9c6e348b5916a29f26a3c8b514fd158e45a856285eb0bd44e64cff9a8e33fa57fcd4715fd20b64168cfe864f00541934985930a20d26d1c879107a213c0828be099a7334c42047338d321cca691cd231069358e6b1883487b304b41ec49a1934220ea241c4831071247e48f883a99e710344204c89991220ea624c55919192b9e3be894c85fb0bf457344e589ca2102190c0a706410b3e6798834803b0a2400e40ab81560b3a16dc3c705b50e9620483a493f31a2462448519472214442c8da31562212455f89f91b692f663498bd88b9f1c642e74d35911e34d44244dc18d261eaa6dcc9ff15d136d653f8a7b12a936b63be8ae89b570f2443e4da5906e2a1430b8a929b47158c6d0ca7f111d367e4998c5c8fa303cc3e84d9d907e20f416b8e749b3338b441d4d958eaa1564616432186420212153c83504ba042c1534c27984e20f24c8cc5101b626444144d9386260b3214dc835088e04246b6825500960a6a581c83504aa2c0a64acba1182d2666420877912251f0e6148c2b0f3e1f0c4cc883317f220d2390c721192a2dc22a1c9070a85364641a8c0702521a3a692c4851a4a00dc5b9c3c908f529d65b88b7318ee29d26b6c8350096111c3264cdd90720cde2d28cdc8483122c1208397066d075615e84c7084d004e00a801303a9358e025894699e704a4011801f003610fc17d43d987b2365a66ec8390ab23372528c83b0a1e29425dcc9cb139231442bc8bb88c4324442998cf306b107d631081f5106d32a618b8ca89abf335c21f88e68f4f0a6c413456b8ad61e9a050c0a101320d1a427c83d075e213a67dccfb1075356e3be88de9aab20f41d98c9c9a7f1c743a44d37907a0a3c16282e29a6b2a5455f4ce5906215646724d3190762fcc6ce88309a4b281445789209a4704a408b4cd396620cd2665c755136d0e1648883850a65079641b808319a60792599c63f0c9621320a7c14f17690c961928b3296bf0f4c7264ac5955e2b1463b8b5e97a3125c69a4abb937220b45e88ccb1575309e025844305c51b9e6a389aa8c47042461d4619896212f442545258dd21b9c29286230c31306641d87550d121b92506c83b0c26283461346e5907630645f586e4890715642414d158ab21da464746e58dca309e6de8c268c9b20d4084864c93432cd44d04d11948237a2687cabf15612aee0c88ab11575118e70c831b08c635b2683c83f0a66) (ReplayFast.packedGroup 6 0x2a1441b8617144a31fc2b18a8110662fe40c68b5118ca30e45d085ab0b5a28e442c8d471b4a25cc418855905ba2e3420c8c39031a20cc5fc8831107a1a742d685ab0ab20b744208a2518fe21646a38da51472302c54288370c2e158c5408c6513521b9c6e98a8f154a23ec4a1441990762cec4bf8aad161a26e44b18e1b1626374c5478aa5083232ec558494390b220cc5fc8a2514721b9c6e98a8f062e20fc24b8ab113722e342ac89731792306c5a8883d174234e45628e211c5e258c5d68b13178227ac20c8b8517a62cf460b87d7191a39dc61083bd13a22c9c74080db12853a2660d8bc912e62e845c68bff175a2f045e987d71842156441f89eb08322cf464683bd1d022ca44c48b27007e250a5ffcb51107a3884717494392862ffa20cc9eb16a235445c68c1b107a2e847178b45175a2d6c5e08b8517a6305c3eb8b711842392c20c8b270f4239aa0c6c18d1d123a6e69d883e831b20f46d688310bae063438d871d10ea1d1a0c6c8311066175c28a8559107a1a743218e8904aa20fc291818d0fea1df427288e71abe24546d38d550129063641f8e890942022c418883d0d3a148c1a882931066175c28a82550fea1df4272891519662cb44c480451c7e0632744ce891d2f20fc6d68ad704dd082616d82089d2b2cb431b863304ba04ac6fc403d97c200f2748c77d10660c4c2eb8515107e1fd47484e899d1220fc41888330bae14543fa877d122a3a4668f811f888e012c1dc8d3d18822ca408f49158636245245bcbb9116d3a263be8e889d171d346334e89906220f441b87f50bae1d1c0c6c5ad0b56156434e881d124633145c98c3f100624e43a6818c9cef2d1c5ad872091df38cc4774e6986260ec46964d33982e34ca460c12b1181394e54e81f51535106620b84190de5392e00c801b141538be6e78e331419384642085d70bf53806700883a9abb2cec25a8a431731344e6898bce8c5318a43a44c95971a25cc6ae498398ca32545e78982978b2f4c6328bc49be70f24470474f8f761d3c71745618ac235126a0c58b1a811b7621f83c903a91b4636886dd0f6136ce2af8df283ab04a40ea43339b020cca6b8c9230e8135163bb8db2839b07342e58193173d33d62aa855113fd33263458d6e987b15647434bf1966a351258ec83d058e392a067c0cf0c652c2e3dd89ff0f5529d63498d948bf317e4590461b811a38fa249c7f50c350ed624983b504051cbe1ca82b30e5d187e30f8bb0941b2d1429f49998e1e21d23fcca4314e91cb608484470f4d1c8e6288a0a8b9b20cc2c8891a8aef20f441f88c705ae2f8206bc08101ae032229fcdd91ca503e60b480f88a470ef41d888c2839b0734419851d8ab2190c6d444e7995e27e20e6c5770d2615dc0e687530a8a1564026865b09ce0e1e18d8bf1062e1d041de83870c3e14fc4cc44e78a2a15dc0e687530ab20974321804d03761b0c2ac81cd0ea612542a285770cb61464227877303760974321804d09ce13d633987bb0b9a36cc67a8523141a13d4391851d0db238e4744883f0f1a125c08846c390821fe472f8b1d107e3864396878d141a04444c444e7839a1d4c2ac81bb0a8a15dc32d851504ba190c0268c3d09ce197633987bb061a17346d98a0d0d8639a22e6c7ff0e0e1ddc4ff8b0a89cf07342bb84cf8ab21d4c24a85450cb61464267865d0c861d0c16e85230b561734273465b8c86140448e44e78cb6139c73f4c3d839a1d4c2ac81bb0a2a15dc4f0c25d009a10bc6648d811b7e131c15e89e1187a20fa664c5590a8a190c4c0891d08a20b743ff89ff1c212fc618d87488aef07342ac8753092a151432187471b5233942468db6892b12542478576941b02044d8872781ae39fa0e6c1cd041b0c5c18d84e4839b0734106839510761a4c0e6820d072a20ec1c0837f06fa0dec7518cc90c1318242ac8e8713b1182641f883b10f61d8c0268d710f7620ec2ac825d17e2187c463883713f2283466087270c12335c6ac4cc9839a08341cb839306f63a8c573420d841a1a4c6644d719082256c444836a999307343b18ea30ae32cb42ac87430ae220dc1de8c2d02d205b441f8e8b1a5a1b7e70c88b88ae3156433086de841b3a8c0e68763009a20ec6b88e770d3a20f4353855904ba190c1dc82eb1652020410680d70ae2332273bcd710d3a20f4751887b04ba013441b8623107d15c629d85709ae3073441d839d07363a8c65ac7630ab230b43a183bd15cf20fc0b4816d1ae234b236fcc2d0e8632d21ecc7c715050dae420849707921b7a0e6ce9708a20dac41d81cd10820f643ecce91165d0f660268e9708a20dac41d81cd07b23a54596816902da121c28a86c78ab2097441f8917106e3a841368e19069a13a46968081107a0ec475243d9839a21041b5883b1d360ce659683490ade1eec272877d06710736242855906d620ec74d86c702b22cb466b85150eaa3a5c0e5c88315ce0d141a48b290ade09ec73b8443107a1a240e58075036a07341ec87d90b5e1b0c6474e778d2639da74ac25d0a2a038a573c36315ce0d12363c51506d6156412e804d121e0e0c2428e948707121441d87bb0d262cb43aa804d068a0d24573856f16520c3473b829d04d61b1c44a82e507060ef46464ea581a6323a74ac25d009a14544878b2d068a06d45b68d25107d2b9e12e804d011e025c10680c9107a))) (q (q (ReplayFast.packedGroup 6 0x37443158d6901b60bd2688ca711c1e3352638c82d14f226a44188a8f1a7237447298c7092a72ea44a94325864a14b23bac9b9135220c4709857b0ee9339e45a856299c315646f84579937229c459d8b4516b635744318c7d096a2dc44e589c90c0a15e437944b596762d145ad84b495fb151c3ed471f8ade01e438f83428e470e4c1c844b5896a2dc4391890a91fb23f457e414994e226a437382d5029220c266cc6fb19a133565528def154d15ee2bd8ce297732d4441e8e7716e22ee44854c2381b6242a5f5c9a90dce2a1453882d5106e2d444188e611ca62fac3798daf0293052420d8c2299a730444f84ca3898e323a214cc310851313668e81bb18b527c660d8b25136b307c61989b5112227c44ac48ef94e21f0c62682d510e614323e4cb51107a23bc3e44c9398362c9263fcc190f8e28925fbcb811b3230c4565842912762fda638c82905e931b67228d390a42036c6b44975964a25d2611ca710a1a338c4854c059862303c60f842895db307c4488c3315e110a6576842897e338845e24b05962a337c4f58c0f164a307c6198b0492a72e046188aeb162a337c4f58c0f12be307c4a9440782ea101c4884baf975e33fa5f2cc0b17ed25be3c68e6280bb20fc084849912de09cc02e4bc39bca2f0c4314bc59c6a379c5e1c97f19cd0dde60d883f186230cc6148c2b17f6307c20283769017195c4054bbf888e2f6a3cdc5590e8e16b43cd4baf977a3442582c88516092e662ac84e6964f2c4c5eb89eb17892c165938b04970b30c45b1c891164f2bac4024b2396a220f45868e331ba92bc6575895892772efc49d495f92be2c8a577c95f18452bb63eb8b2295c32ebc5e14add975a2c5a2b1c563111d278e6318aec936b318c578495998c62bba442cc6515d920166328aee89e71cfc27987408fb701e429c42ab855620e20b2c86502c90c9e00b83268247048c41a474f8d261d3a249c5d109250ed625e83b48e5b1cb441a47a59a8620e23cec555090509a6134883888ab1c1c6024241885a0902091c123020a1a3a1a5c83b167611520d4c837021206a20b2c68f02ca335c1a5479b93f209a46574721807e05920f0c6571009028605081e08a3b20c42ac85a51551120e2d18c6c88332dc420c872088ff2cec41d883d16a225fc6ed4455968a3362101c56f18dd07563cd879d12c106361dd820281d33974442401d907e1f6c418851d01d220cc418818d0bae007441d81d50e8e1fd42ac864304d21e942d68c1c83ab03a4094883f087e175c321895904ba15743a3842f0ab20f2401b81d508aa36ac21b82690b5a20f416082bb12461cfc5088e02831b2104074818d0b96353441b418d906620c42ac86430c6e20fc4208cc7039a1d1c22a831701d204a441f843f0c6e09742ae8af7107a210424b8e031d2a052c3d18680803b120c2eb88310c86256412e801d01d220cc094883f087e157457b88310eaa20f434485591a3a175c418855903761fd408fc77d16c500764188483003a20c441984830bae190c4ac825d01d204a441f843f0aba1d542ac8c8b0319007634488330bae190c4ac825d01d204a441f843f171e15743a387f50eaa15641dc85a71d2206246658c8f06361b1408f8b631a7a0f8c5718533003a11fc5f84483907e120c3edc1930b962e72241c841106220cc22a883d0d121564321863704ba03a44198129107e10fc2ae88310eaa156457b81bb17a11156074883f0792125c094843f13c60a544ea8d27106e120c12e83b915ee0c5c642418d8772012c14a843f118e0b947058ae11336021c66a831b1c7903a60c68841107e03a43ed8831136a20dc4ea81090f1a1ef42d28559163632e43518454936b1f6c2d285cb0e8d1f6e0c68841062e1f6c0748c93107d24fe5d0893e92e31dfc4b8493f95ba218c5d648b7974225cc58948639bca393c5cc485197be2f846c4457b939615ec4e447db9062063442080e9106e172c4198643062e20fc223849709d2156474a40f9824603e20fbcbdb1ca90796596868e83631e6c3ce884c81d306c441f818d108203a441e8191035f2ba43c68e2c81d307940d8883f021220c40748833031a21040d7893e83cb06c441f81091062063442080e9106624fc6c085cb0116210424d83290762324459882631c4e2cb41b0835d0212190c2ac85151d2a328c6f58439007e334c73481f70c3103a65588a2518fe26e44168d4710662fe441e8a391c36374c4aa8abf036209544288c0b031a210424d8c6518722e8441f88310c860c5c2ac826903ca2e344b9892f01d22b144b18b131d1204ac6d385b1173903a64dc808b1082126c4d48a25147209544198bf915622aec074803b1cd909a62e985ab0e8d07962ac86430d3a1d4c13486d50376064c2e58e7b04aa022c0f289b50a662f9473f4575814e396a20cc9b9116d09a63a38d830b5a1dda0d8c837107a06c42e586411b5215d470f8ae88363218c41b8831083220cc41f81af87620634420849706523a044978b290b9620ec28a8747090609744c4803f008a0bec66b8439088a37ac670859716be1f6c4b38c710a5a12c40d881af017a39e4134872a90c720cc41888370b960634420883f125e10641d8849706523a045948d810a2a120c12e8989007e0bec6f58b5f12ce0c9c6ef4419906e172c20c88629287380436086d48833302c41e869d1792) (ReplayFast.packedGroup 6 0x20c441a85150a3f09a45cc45158c8615542d682db039a18d2273c7811ce112d641c805b05590a8e41888330c9e20ec285875506ee15146c682a2880f2e844b98c0c877f19cc3ff858b0b1e150c29a42a3907620cc1d2850b0f82247a03dc83900b620c403d883b106a29d400e407b854601ec02d8831106a0efc41c85590bae147c1e0cd6d107d0a8e02d83bf106e20c441a88390ab2007432182a30b610efe03d84c70e6a20fa1bbc8310a7624da03dc07b107107965e9898f03c90cb65958c2e80f7016c03d82ad803a20d2151c5a5106616b42d589330efa1fd41cf81f5906e076e14d883e80cb20ec53a8447076a012c1d98d67063e169c31b810504ba15944c48b8f18a627141d180cb018e0bec14589f71c8222745f082ad05460194694834280f720ec02d81db00f620d20edc5cd106101ee03d804b04aa1cb441f407b80b620dc2e58831107601ec2b2877f0f02381463d85ad09cd01ee418805b1076173453a8837106a1eec2e5831f0e8e14543498cc10b5a21d44ff866b03b620fc186829716be01ea0f2ccdf1bc22c944428891100a2bac6058376828f0ebc41d875f171220fc2cb8497052a0d3c41a8d9d05ae111c42840c1910a302c5c08b8480b720e441f883100b620ec62483bd0ab21a4c0a38835018220f44dc8b51167626a457f8a7119ce22d451c8baf152a2ab44bf8b0d14f217b45fc8bc90a720c5c4b98ba10f76125c6218c6d188234f40748e2d1a4a2ca460c8df7181630e46ba87ab128628946b38c1b171a1b9c17d868f12c6383c688801b01b63a1455883df1626148423f84b5150a38346148ce8818320e40f2883b028e016c41885ed1892030401b88af03e903061de883b0a72113434987bb1aea1ec43d586db1ace20fc0258317092e0a546208d3d09d20bec1728b2906c237e46e183c104960efc196405b828e14e418b8973174220ec3dd81e513522bfc5388ce7116a17b459d8831098e20e45588c39160e0cbc4dc83b10ac220d40f284c7096212f40a385390bda20c42bc804b07620c5c41d87bb0d1638e446f883f05ae335c3648d67092e0a542748e07061a2efc734835117c215bc203805b1bc603046784579828e17b441f83b116be125c14a8e7506a1158641e8b51106a25fc3458ae91c721edc46f8bf9161a39c451c883f1836289442c8cd70f9e359c24b8c411a7a03a43738a79152a177c17d8d111c8a036c7428d5106962f142bc8c7d150a22dc6cc88fd171a19cc18686c10d7e15822efc83b15362a7430e86e50c4e1d72197c5ad0d2e1eaa0face2d107d051e41d883103ea20ec3dd81e5098e20e40a3883d0d160cbc29cc83f0f1a1df4716432f91be39c441d883d107220c42d68b9883eb29d441c4147890a051c3c6877d18b22db20a3c147107d074e56888ba828f20d441881e5098e20e42b28ad70bda2d7c62989c500960ecc22381f5106e079441c84c71152121441d87bb10621eac7388d670b5a2efc29c875506fe15646578749071627dc12d81470bbe21d4652859700f200f40e9832f0689159641d87bb0d161b4473882db173114e62d68d6710761eec339855b120e0c34334829700f7111c0258c15177e22745f0807b060514964b98d0a882b25cc58a42a781ea10520fac29b0bd9079641f81f5093220ec3dd8d830bda0c7c39a8d251a060a9c41e88351ab604246b381e5107e20e46c18735054e20f44188c3d107507960f28e26854f17b441f829b03eb20ec0fa883d12fe2cec41b89a915fe29c445a8d83107e1cd43be883915c21a2c5748859152a339c55685ed106a2fe453c8a39144a1b9c7078ac316a234446a88e351c721f3c3dd8d5b1ace39c460d87b71a0630e42f188310ec20c7c2428a8515623a0c1a58bc3054e2e8449788b7092e32a44b983b11d020bec59480db15ee1a3c12e810b07da0d4404689b90c2227442928d99061a19cc3378b8d1c5623f2153c5ad0bc620ec3b0877d0f76183449e893318f621d43f68cc50a8e1d744c38931109a14e442287670aca1c7c398865083eb2b8441c8d83107e1cd43be883b0f7620c40fa868b1ab638e473886db0d920c343358c7b10ea1d5469f41f5906220e46c1883f15c217b439a883516be20ec681877d090a1eec62986931ade39c45f785ad1076314c4e286930eaa012c41b87350bc61df43dd8809127a24cc3f6876b17c2165c03a89b310ea074c046866b0cce0a9c5d2867b03e91dae41b880910761a4c3aa804b0766178c3b087bb0ab2305444b8cc50e920a5c3b588690dea341418686b30a8e1f6c3378507054e07d40e94bef98e2350a570c83f079232a20fac1f517dd1c8e391883491fb2e545d48ae11c4a263c565893b11f9360e41d8831107220fc3dd8317092e2de43808c6d892e156434983170eaa271c66588751a4a3702290c9b914e226a44188c6d1c8a148469c4b8990761d7c3bf87810a5e353c5c4472382da010c0b045ed980620e2199cb5f066513062f687190fc1063621f84c1093a0632290cda90a410ea61d487228e4305b43904cff9b0610a23bac6e714e233fc53c8a8f0ee936a67298dc89b0734cc60f4d4d8ade0c326a1cb5f1c0e14b2693c127007931c641e844700920b244274c03906220cc323851c85fb2d4c6e88c0305f91dd616a8774905b191c2d285b085eb29c44dc882d14f22a3c4d48c711a72)) (q (ReplayFast.packedGroup 6 0x33243dd877d065e1f343e7883f0b56248c3a480e90eca33144268939194d02ae41f883101ae20f441c883b0f7605e402d803d106a300c1328c1917f21a242ac8755037625cc5d08b8d12fe2d4459d8aff14e2339c45a8a39175e2a545568b0d12c62c4c53c81930dae347421f82cf1a7a09645428a8f154a11fc5eb8ab105ea20b41a58a25172a1b9c2038ba905aa263c2868d99159624ec15486890ab21d540dd8d1d1a7a0b3c21f877d0dae09040c6831d031a34f4167843f0b2e1c745c8834d1cd20d9c43080ab0246327c2968c7315ca31bc2b58926863b0f8c1eb8bd118361552154c9b7114615944ab41798ab220ec34487550e3621a433581790e910996074883e82f31af418640d7906220ec3aa805b032620d406b87050ce605e441a80d71062016c41c85590e0a20ec3aa899b0886012c1dc867303261eec6008c6915b62344441819d033e0a3c2d741799c121eec56d86cf033e20e42bb8ce081af20c441d8755007a016c0c988390ab2099401e88391062016c06b8833055205e2132ce0904ca2cbc3dd86930efa0cbc66b85ab1ace248c5ec87490db620fc189883500960ee414a8bdb1722375c6968da30e4505e641d87550ab2271c41a81930dae110c02583b90d261df462489b710ea32c40bc86db128e348c69b8b2d01ce20fc28a87f68553035c418805b007a20cc41a81930dae20fc41d86930f7609041638313106a110c02583b90eaa064c14a818d059e262c6c488d105521acc2b7866b0c3a220c18e80e70b5e165c28a83d71221035e4188839106a016c0c986d70886156402583b910761d5428586470ac21d6c2688c450b4e165c38e80e70596035c0c2868907b21b143a443b5910a2d8a1bccbe518650c3e5fc898484972e8464a403d907e20e4601883b0d2620c453a87bb106a1d5402d85ed111206740cf803d106220ec41c855913f21c3c38983a1106220e441d8a75187a226a01ec83d17c2111c62983b30096377c4e28127007a27dc44b8bf31a620bec44189a108562544187824b0ade0de418b837f15310de641d8a75033a314c4e2883d088e0ed40cf8be111120c7c1d48903072e01dc425837906850e8643a883b0d261eec3aa8e3707422c2a2f6c84104da30f441b829b1079099641985ed0b4a09920e9c52517a6306c56881d31bc225cc6058b0484cb25c43ea40cf8d26210461e8d95107a20fc0678121853620da067c8351082175c32183b3009609944208835024220242eb86430cfe130462e88750c72033c72c88db011a335c3d3810b03ba182c46585f3039a17de16d85f70bf2367a132cc750f161e242e7852f10ea0b6c0e6863a8243175c3218833074a16943e089a7019e31ec090825b96ba1c6430f41218bae20cc1d28b5d1a9e0734104405b80b6210441c8121107620c424f877d0f760cbc3aa85591c121a4c41a84e712461d2433488311076016c41c812110821df43dd832f18061a4c27386510ab21d5449187491ae22cbc6b38e0919ae20d436d8313009615d412d84ad107e38645df8da30e4639a212dc04b19ae1df441b87bf04ca1f7c12d88690c4919a641e8b930eca1b4c41f8869173a250457a8939198919464208c3d04da20f40fa462797a6263c60585de8bdb20cc2c4891a84b320d412a84a10699048641a88390242007402d8831108220ec61e883d107e175c36b8d6d04da20da090c835107e10fc41888390ab2016c420883b0eaa01542f1826d0dae17b412c883d0d12189c41d8259107a25fc5a88b3b15fe20d451c8baf1a8e158c5388a95155a2c342f6805515622afc6a88e351072016c136883f031a0ec45fc8ba1106221042f186d714f210fc60d8973062609040908d3d16260f8c5428a8f181620e402d826d12e62ac441d883d0d122e8441885590eaa1eec564882d0dca2e345128d3908fe0d2c4dc8bd7172a052447c8ba9080e2fda313c9c71146255c42b89b706360b3c2b2c3bd1a7a1d942f1849f0efa0ff443a83d708231f343108d1f0fda2584599865512f90bd655882f484b320ec418875500b6210441c855904b2271c41a883f00aa178c36b85ed00960ee41368411107620c43aa805b108220e42ac8259083f271c3448957136e1b6c1fe44118f2a1a9c4db82cf106a10fc1eb83ff8846107c208891116d6145446643d987b220ea1fec77d1b35096641f8831106a20e402d80550bda092602583b904da0b1c4c585750307090441d88351cae1a2421f8295058e3624189818d0eaa1eec56488450d660aa42b788830c3a0c7408285ae824315d412083b1062634f425080f30116096464885650fa231046ff89c513fa363c29989dd020203d40f582490e56060c1fe812087c730a41ff8ded15ee05b4125868f0e560f941f188be882f2e6c20b88ee8c3b20d40948295087a38ec6c88491117d127e3f787c5093d177e6078aef1926278c60d8aec854f03f4153457981161284131456581e60c84572456190761f1c3358a12863b0c7461b42f5907620c454782f50aa331fc69c42a9855215422aacde1181630122a8c35d05fe353454b454393720d6c6114515863238a21dfc83b0f761ffc41d875f0ce633ec5d38db11b9a0c3428084f1077d12d600e85d70aa21c642e78bb1011a39220e0c83113de156c0e0407b972a14945e98ba112e6254a02dc4b5107220ec03d883d00b6) (ReplayFast.packedGroup 6 0x344c3e48beb13962cf42b3874e829b360407784650aea2caa077ce2d01c30c9c6ef40d98e0a1df43f9839e80c707cc41f8109106636041cc8b5f06662cac2968c5f01de27745948033007e3a140a684bd01c2018c06c861908722c0a0a6c83316be064424c851708f6070c0de814d02ae04ac37c403b906a20fc074883904da00ea0bcc7211069039e419864f01cd00ee01d80cf906a20fc032cac901d100ee4188839007615645e4802f108226e44b98b8d106a007441f80e90bc63a7c4d48aff14722ebc6a38a71152a29e42b18ba10efa331c40e818d106628945fc86e71a2223ec0678c39028e2e4c59e8dd512c62c4c5588cc51c8a06145a28a0d02f202ac3138d2f031e35a40e08a851a7601920e0c9b914e200bc4d48149148610620c7ce4b0a862e1a067c9a915fe20d451c8baf1a8e20e400e8a71152a158c53c818d144a1b9c4198bf91a2223ec01d883f198e20c42ac8bc9005e26e44b98b8d1d3e2e8460d8d011aca0b3c4888ab11c8a2b144b18b13031e00846288c61010231f46268b470eaa14fc59e80ab14862f4c73e898f1a5e3784669824b1c1a2a1409f80ce831f25cc5d08b8d15fe20d451c8baf1a8e20e400e8a71152a29e40c68a250dce20cc5fc8d110ac623ec017883f1562391456289631626210441880e90bc600ec2ac8cc51aca2d0421f8cc7179226e474f8c1b1bda0bec605828d13d6063c18d8463114a06241a88b3d01162d145068a85015605245e98a43170239f467f418f906220743be817918821ed43e68c5705a21eca067c18f019d06364188835107e03a466e418590820c6c67684f3127105e64188559005e057e62082cd19561d8c3f68af88077302c57f883514722ebc6a38839003a29c454a802f108220fc18983b11a7a0e546c98ab1157e2e3453c8177106203a419b8a250dce39142f1883302be2ffc0558b5102a62ca401d802f108220e44188835003a20fc07485e30ab2331440e8cc712e62e845c689a915fe28e45d78d4714e22a545588abf0c622b144b18b1311f230e43be8e9f1836392c01f85431cee2e545d484070bbe2e0449d8b251596278c6d78891167a256459787bb0eaa340c1978aeb025616ac6188c9f12460754314403b92e62e845c68aff106a28e45d78d47107200745388a95005e210441f8313076234f41ca8d9315622afc3188a7902ee20c40748337144a1b9c7228ac512c62c4c2f1883302be2ffc05588f916a2054c61c8d811372306c6f68533163e278c448895915d630c45c08407172a39dc0a48a85094209540458c91031e00ea0afc83516520ec40178831052a111c02582b31caa03fc5df815d02ab09744604153906620d41678d650a65051e3be8b2f0f761a4c3aa832f0b5635c20a0c83d16a22fc2073c5a919d5033e4ee857880cb37f45dc405b98120bba01ec76f101500be41d803d107a016c0328839005e064c3cd883080d720d451c830e807b01ac01e82a3005d01ae035805b019e20c441d883900ca00bc01e89ef0ab627fc34983be819f064441b406b807a0194420802f107620e40e081f480cb00bc091403d805e20ec41888390b9a076c41c8837106200f4017883500b6064c6018747003a33042ac883b0b5a190c06789ff00ca20fa01ec831005e00f402d883b024620e4321819314ea156431b82c7063e0ecc12e8747028216b428f8835184e061458e844300d60e042d380e7085609842428a98824720e415640ab974225cc5eb403d805e20e470882ad005f016c0c9883b106200f43aa80ab108206440ce819f106e20e42ac81230ce600bc3dd86931806139c0af8e01198a1ddc6a282dd077a051c41e86e90d8220fc3fd8d5908aa14f40468364828f20e441d86930ce61eec0af855909ce0b7418b8147107220ec34986730f76057c2ac84e705ba2f846a28e010d8a20d43aa8c6911061eac2268d67182a34ac6b0412395fe29c46738b3b00b602ac4208ab1160e20c441c855903222a1441b803d174222d45c68973005e30e4601882d106a28e442c8a2515762fe453c8a951a1e1b9c16a8a8f1baa28344b18add17ae048c17e8b95080e263c0a9803d12e62e8402d80ab108220c441c8559005e064441b882d15762cec5c68aff14e222d442c8a951a1e28345eb8ce715622c1c6ea896315ba28e451286e7150a300c41a8bf905aa048c0cf819d107e20f45f088c682a72f244c141239676210441c8559032220dc4168abb168a20ec3dd8c3912e62e345588ba11832306c2868cb7172a101c5d4898f01ae34bc49d8bc915963664420883b107e125c41a86930f760c5c0cf819d11121d5414a8447075e2f84739812308ca0e3c1bf815507f2341c5a688d10ade33bc6934123908220ec41f8497106a1eec5bc887f0f561ec45958d670d921acc4418d2a81af37845928379076900be41a883f005e016c0558841033e0674705402f907e20c402d81930dae02ac420883b0d1200f418b88390ab2222421f836b1136125c65184af097606241de892f1a7a035c41983671066067c0ce883b0f76108c20782fb02a600bc52882030a59035e418805b107215640c9883b1252158426b84d0815720e441f805b01ae20d40558831107a20ec24f85590eaa064c0748cc50fe61c1441d8bdf12ca30fa055c83b01ae20f4344883510621d5402d81931072156424f80ab1c12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c61a854f1b0200c45ed8cdb182636cc61684130ec60f5c4f3838480bb20e441f802f003a00ec4188559090a22b441a81930e6e20cc5fc819115fe29c445a88591cde29e45128a390dce344455d8ab10c622b1401e8d7f171a258c0ce819f1be630e4542883716a22ffc02e8831107220fc017801d0ab200ec24288ad03261cdc4198835033e360459580ee80bb2f2468a8157167a2e540e9805b93722faa01ec831107220fc017801d0ab200ec24288ad03261cdc4198835033e067424b836b10fe302c61c83d11656049c6c08045007a246422383b9052a2efc02d403d979225cc41f803b125e2e8400e88391062156441a81930e6e20cc5fc819113522bfc53888b510b239bc53c8a2514721b9c6888abb156218c45628a85106e306c5a881411c42055c5898bc313d602ac5938bd3185230ac5fd80d70f3e10144c88d131c5626e43e4401d907e00bc41a8e9f107201742d2803d106a007441880f9106a00ec418805d020e00f207cc69d04d2304c07c87a4820f131c41c85a51a362ba43bf8e0518f617546a486450d4203e60e6879c80bb20d441f802f1d3e00f441c8835003a20c402e85ab0b5a304c419805d029200f441a802f1b020e5401d84c7107216b441f88370212095424c8831062e00741c58d7f0a3e02dc70a842108b6102c59840b7907216b42d58835003a32bc41885590d3a1da441f803b035200bc6c08b2b072a359c41b829b0212095424c86431cca335c07c8637039a02dc3408875052e2ec459b861a81f31a7441a801d0ed206a46c08b2b106e0a6c0848255032617546a489ff0b3a19f405b87b1104a05940268435020e03e40a2899e80bb20fc41a8149106e042412a803b093206a4419803d10720074418805d106a20cc0a4803b007a20fc0d488311072190c01784c71b022cac0a9405d99a2053c34e8269195e064c6af854f1c8e38543d38b2b007e01720a9c83f106e042412a84990d3a15646fd8d5f1b4e3a147238e1500b9052641a803d106220e400e85cb0292053e41c81fd19a226643a34149906a20cc0ea403d82a620fc0178835007a052474f8833007620fc418831703fa334434e870f1032053c41b8833106233720a7c48503222eac70e896e829300f44198835007620fc0178831098e12c425e88390b4a191c0a4883d088e012c1d982b30ab20b9c4168da70c6a07fc7264149907216943de88df037a1e341858836807b20d441f802f1d3e076c41a81530076121460d883f005e20c418b8cd903fa334434e870f03e606c4223829b150a20e466e803d14ea156443a8d65056a12ec257840f084a30b43b18c8905f601dc1558305118a09741b98c071ac500f661c8a71106a26a457f8a39175e29e4547883119a21c3c66c8b8d0d3a07f45e48bf9116a2a5441c8ab119ba29d42ac803d10ea38dc3188abf0a4228944dc8b3d185a1d642d887cd1baa28340a48b450e9a18fc2b48ca112c610543fc814f13962e5470681e48363054c0ed803b1062336434e8317106a121441f802f0362103c2128839059e337459c8559009e30b20d8c15303b620d45fc81b083e720d42428837035206445d58e1d07a22cac09380450c9a335c71b883883cb149456881e4836330e45a8883119a21c3c66c8b8d0d3a07f45e489a915fe29c445a883514722ebc54a8a79183600bc41c8ab119ba29d42ac803d10ea18c455f8a2513722cf461687590b622c8c3738d510e9a15a431f89631d0638bc0d889cb082a242c73b8b950a4a2f4c6bb80c083b720d40eac83f005e053401d41bd907220b467a8ae8831f16b42d5802f106215640c789ff0a5e1ccc2ce856f0649063e2cb85470e26178429687db0815054e41f8831106a03a40c6883500760c5c41f892f005e2d7c0a983231c0e0ee414a8ccd088e012c48c812703ed054e0c7883f005e20d474f803b029a1a745fc88310ea6054c45784651072275c2ac8783037a070e36d8d72837b2d4401d883f106a2fe40a98c0b18721e344188753005e3a7c34e89b913022f2457f8a71116a28e45d78a9514f203a44b983171742339c60d8703135e289441c86e70ab21e0c43a8d111ae606ec6c386490f5623ec59181bd038312844f28e851a5906f63dd8a85167a1dd46a88b4502822d6c5898b7113d624fc5e980d71a262fac558418f805e20fc01d8835029a2f240c788af107200ec41f8c0b18721e345c6883517f22bfc53888b514722ebc54a8a79005e3a7c4b98317092e24bc5d08ce7090a2ba451286e71a2223ec5918963162627ac5588b51171a20d45fc8ba1183620fc7418bff01562f4c06b8b811a5e2c9473b80c1185230ac1ee83db07be101445f8385165a0d8c5818a85082d063e5a88b8d107e00bc41a8bc917f22bfc53888b514722ebc54a80e912e600ec18b892f1742339c2428c1b106238b43b88d0f1562337454288fb1646289455d896317fe2c4c0558bd3131e055c69780d718720b3c6b28384831b20cc66e4157805e39dc4dc814882a720c43a9883f005e20d474f869d137226045e489a915fe29c445a8a39175e2a54074897300760c5c24b892f1742339c2428c1b1c5a1dc40c98d0f10722ac466e8a8511f6275c2ac8a251576052456287031ae606ec5a388750eca1db47408dd90c66054c5e2864b187237ec58987cd199e1b6c3608ca11cee24fc5e9898f01ae) (ReplayFast.packedGroup 6 0xab61f8883e855716dc41942a98b7a20ca153c3fb0802212a13bc8d90d6909d6459896d1352274c4dc89bd135a208c138c995015e265a081c835026e040c41342698d0a130c26c405f80be14ca130c7b50f7224e212cc59d062a283a117c7650e7d082e18983950691080e05684cb046d07fe12e8835088e012c41341ab835a06ac29641f7826208b2068c0cb10d603420fac1f508a6048c51041f5946a28cc384881713e623b447a81f38246287a0f7cb6116ea2ddc5b38b6916b6227c5a841ed862a09f41a441e98a6a180c29941e78a8217d2080c8370942281c41b810103a907960f4883682a320cc098842f02a107862b9883083ab07bc0f3415384a204940a941b18e3a157c39f40578afa15fc42640278b8a1724426402580ae00940138835036207520edc6910d61075612880d083a7167c0e6c5890b0506f618b8474836320d44358057004a009c0d4c2510195069e41d800709e21aba0cfc22f110e08aa0c9c8330c8e1694270418f8d261d0a0c6c3f511320fda0bcc2510469055e2cc85db0b0e160a0aac5990b0e16842c14153846a2234117414f88de24120a4c6fb10a5051604581438772031a093c31506be0a141ab4123942a285c086c13d1069002e410800a820f207c00540f9902a002a077c8130015001e34180068007199400140eb8b36001a072c581000503862a6800681b314dc00140d78a62001a05bc52b000d02d629480068143149c003407b89f6000a03ac4f70005001600384ef000901b600384ed0009000600184e3000101ae00184dd00010026254800880d30f14004406784ea0002031c2710001016e0868004807703ac000403781ca0002017c06d000100ae03480008053019c000401d8056000200dc02900010036000800d0005004e009883f01d220d2009c03b062e00744188835107e006c66e8833007600bc5af80370646004c39782011d3d00de41a844700960c8c4978e07062e0ee414a8919024e34f40fb401b803600742498123003700743be8835107a1a7401d883f005e20c441c8cdd0ab220742f18833198a006c1008711006e07843b486dd0e922e4c64c401b803a20c466e8a25135228e43738aff14e222d442c8a9514f220d44198bf91c1e335455886311d062b140a08b511c4220e42f185590076121441e83170026306c41f802f174225cc589806317920cec5c6805b079211b46058c39028e02d459e8b4516b601ac00d8ded00f626e45dc406b907e00ec4978b29079230e46058b8d005e00740098831062e018c5e484851836282c1c28b71007e01ec61483db07be1a3c0aa87a680b720c441c883d003a00bc41f803b00260c5c41a80630676125c5af8bf9147215642428a71183611ec4a2819f150a37cc0358c39028e2cf402d406396be360403183d108da0172031c497090a038423d40378fda20043f54013907e004c017803c802720d401780631062007401d8037107236b441980a1040220fc191846b08d236045af852d00ea004a050c83f007600bc191801d08c211a44978e0709d20ee414a8363106a012c22381271a862efc15b8e5480c720d4418803b014220fc00e846b01ae080441c84b5016e042412a802f08c2041c03187f50efa20e42eb8d170e2e21d41d38e050c023502031c1a91c2a391c0f68062816f028401d8831003a035c1008835106e20e441f846b096a00bc40485d108ce1df407780410e2e21d47028599016d035e09180a080f72f0c03d40a1906a028441f810904aa007401d803708d61184233846908ba00bc41880d704020e5419088391b5a20cc1058b5f1b02317c504859d04fa0a1c59b80f90b5616b46b3887518f624cc0bc80d9184903e62348467050e117423580371b5a20cc1058d5b199210d43e582d904ee2f54153814307c2394206bc01d007600dc235883f106224bc2bc89dd107e03a408482550efa035c41981bc81b311a422e85e301b22bf420540d78d3a3a140bc8d670f5102de6c0832700b9028641b801d007600dc41881bd1062007405b838b0402028205bc01d007600dc41b8831037a007401d80370d3a20dc3be883508d2117441f802f106220cc5af80b704021da438883951b0220e42ac80d903c2178c1cf818f0e9233143e987ed1d1502de41f8835007620cc5af801d08d6119c0178c8700ba028641c897300762e8457f8a71116a20d451c8baf152a339c51286e7150a29e4547883317f2335447d8b2300d6007401b869d1872306c41885591126051c5c68b3d12c62c4c02dcb510dce2bfc53888b5106a2ebc54a8a8514f22a3c66a8d5117922e8441b802f156237440ab8b45127e34bc5e98de1131e25d4125805a80bb36042ba852c803b20fc017801d007b3a7c41a401d906a017401e8839003a00ec41f883101f200ec18b803d01de0284418818d106a20c441f802f007a00746c080d700b9028641f8835106e042412a803b093206a4017839500ba00f441c801d10621b746c0832d03262cc40d3827d0e8e35fc3cd80b700fe028207cccd1029e09a465781930b96153c41b81a9065903be41c883f106220cc07385a50e8e17542ec8db881af20e42e58747198221d42ce8e6680bb048c01ec03b062e20fc01788351d3e00bc41f803b003a1214456819d033e20e44188559106a064c39b88330d3a00f46bf805d06462464223804b1bbe)) (q (ReplayFast.packedGroup 6 0xcde13883c5066d0c4613883c50621003e138800e895309c41e284a8824709c41e28122805b09c4016431f84e20c7a2a3c3c513250c261e28271061112961e284a483eb0f140fa8a6e8a870f145364333878a29aa164c61305910036018800c865b0f145be8271065a2a8463b8332833b210443f819d120914fe2508d0c8a7b2f8c21f87a88a6f0134413453185260d4a295c5cb16b90f16530819b14c50b562ab87550d2a1d0a0f6c35710da0d62039c07303d907964ee81e483ef07dc13841bd893606f20fbc9b9063d03e611c819903ed038607085fd01f20b5440683c5102114a62ab8b8a8a4f02b40c34525862a14b228fc51f0fc114860c5847a865b2b1c1964327958e0c9a199cac70665147e46787e889f712840418352850b0c54142877a89a71d544db84fb0e8100be24084d2805300a4017834e8a2f012420c439984720e620f7cb6103dd145602583e08553210438887e083a321042f188070fc903ae24387f503a102de05b80eb0551143e31585348a0b1e1c0e645038bb6177429744fb8aae1de21f7cb21021620d441f844707dd052634e814887eb20d4126813b122d02ce0598b7e81cb2b8c1fa40d981b203942974457890e115c3f344f792220d5a279c7b111921ea2278c4cd027608da277c0af12461cfa1ccc18b073102864198505014216ea058c3cb079a02c222ac0ad0849081654d8205153908b6116886f04650c8618d8313138507ce1908a58816707cc52d40b1816202ca20ac415107d0c0600083008507104c3c486a108aa0a0c33344939082175c13b43f9901220dc1fc849284ff09f441d827f108504de1e6813689db174c2c3859f1641138e2b7882b0ced13861cf89ba89bb1f0427544d987960f3429644d18a0e1ada263c3c9107d12f63be87f30fd102ce059852c8977132c46144b5814a02a429644718042006441b89dd00fe21da013ca4b004e29320c0ca4b030229320d4c04b035103ae0758534860327fc336866685ff0bfc180884a85b3210423888a705b1045e41a813b022d12c609c80af084111b62c887bd0f2107be0f7846c83ff253c0ff434781522fca0f6c0a5138104de09b8b6481f70c5413e834703d903c607880fb17e90cfe19f88a106810a0e141883a88ab19d422a866684eb27a451c8835106628945fc827516310e7e4f4839e864b27a43a5832515790c864f48320895f27a413a41f393d207ca196c9e916021d2c19643278e9627a45808326866f27a43a58336862327a43a5831086671d2c4f48b0106662e0a007c74b13d2003a254c74b13d20c9455b412393d21d2c091402d93d21d2c016431f93d21d2c18f430993d21d2c1848a90894b07d44ce4139826a04e42964493907e31aa23dc23310e208d223cc70b0e1a14ba0f4cb6703d22da20ecc0f70b22076223bc74b13d228e4091447592020a2c1764473906a0934237c10902c511b65a9883d16ea2ddc22dc2f916b62cec5a244558d0e1a3429743a78f822f2a0fac9e9074e116c51b8bbd08aa07d222dc32103e9115613a81f2887b10f42134453907e0a5421e83ee8897112c21f87ac889b04ec09e87aa8893210467c442b9012128c1ac442582761086128819e8833143c2858bf3025e20ca20bc835009220d422381090272209a20ac3ef17d20a3408d853287b309341ec440f947226aa0aac1550a5d0c7e4d4831e8817128c24b87e487ef20641fb44018342068c29643fb832a065c29643f9894a20fa1fbc58516410fc61f8883e87eb2c8429743f185260fca1f1c43910950f8612880c687b304ec11540b78b7202dc15442c98c2a14d2161c2c9058606aa0f0c5c70555035e418883b0a0e1acc1ec80d7117a07821efc84103322e8a1eec83b0a161f1c56c43d981ae12ac62243d78c820f3e5bd863a8733093411b43918a0613f21c7c7990f2e19bc2c78534800f1e5c0038790863b0c741e483798fea28021b5c45f06d50d1e433834686e720dc588886d03c90dae2438a0084af16943de87b2848f091c12b884a86cf2104242894b140a179441b436587be05821afc0ad07620e42193c32716ad0cde1848a8a8247048c533400f801e28f2199c32d07322dba196c327071e2d62193c32d064e23c41b98b08865b0de45a14327864e22c41b58ace864f0c941b38ab8864b0c441b28aa286230c241af8a8c86130c2419b8a768613048c1998a68824700b41968a52805b003c1938a3e801f0c940918a2a801b003c006854f008e246401641e986221bbc378830903d1074e2cc87870bd6074a1e2c65f0a950efe40d880e863f1d444de831f12f50c963a8832512550ed65d98bc683eb07d452f43a783ea29720f9c1f3148d0c860f98a4483eb07cc0fa8a4884eb0c8451641f3874e07cc47a88ed04ea27d21d3c32114610e7e1908a2e87332d541c7cb3f06f32b341b9c8f706d72ad41b3ca9f06cb2a241afca73066f2994199ca4f065b28ec193c123144d0c964e7831e824724b4455812314310c8619088f304ea2172190c12314390c7e423812314350c761e7883e829f210424b814e861f237c3d78449107907362cc81cc83ab20dc07e81d481db166409a810501d909de42087f50f0a1f8a0d3c007107613c413b81a6861702942cb80870632065c57942f5908211e4446847285b311dc42042d5811a20bc2a442c78dc620f215bc6e11079) (ReplayFast.packedGroup 6 0x323c418407f90620aa441b823f0452088441f807f185d030e084804d0d2a245c473407f855220dc41a883f021208fc11482250442085c05780ad0d060cd441d883d088e012c0b384a103be078c03f80c302322404172804305161a9c15a8b2904de20ca154c0ad055220f44188cd1045208fc3888221108220fc35042a98d620b641108229047e194c05682a910620294054883f044a085c341883b0646322c29646b1844208a411f883f0efa1abe42086a1892e1bda34fc6470b8516e62dc88328b8716944be454d998221d42cf42d9847e08a411085e31082121416c43f99066142c1554093906a38641fc809303bd0cd634e8cd110aa1c5419a409381263992081c103096911d60b885c3106511c665e844103ad08fe41a82250442085c418854d108202b405480a50d0608fc388883b19a220fc41e88370f1a1364084844702ce128441b8109107a012c23881d503be2404061889704f21a9c1458d75165220ca021c83d1202111c02184748a9b029441f80a9165503d601d8826803f008c00f883301ea2ca42a646838d261a0a322c8330f7a13fc3224435886a1ef459c46978fda319a34ac04d19ae209a2e0c5910b811a466038cc28d1b2fe4188432b875e0caa133c44106e50076133801d0a5907be5a48b3d03dd1a1e2a085348d0b1f1c2c88c4e8d071d540578bbb11c61d0a340c97903dd0b7e4b0874d0e85016602c82de8b73142c2dc467b8d4a13f233bc7c70f1d19d62ca82fa8cdb16fc57d80bf018a316a0f7cb8d12e607ba334cbdd1a9503e626480f8826704cc1608c348b8f171c41d43918786276c1c846678e361c7449188191635199608685a5106a093411a465f906616443de800710321762326c64d1081194e70c88090ded193657188e48a970af42a546158f8e1852325c3bb04d115ce11c857283cb20dc04581e48b47121c22e87e6800f16443de800688eb11d429945378d3e13fc29b84fc86430c841af43918b460e421b7c69b06dd192608581090c0d19164198b7b0b71059e12a804b02cd11be41a843f08dd128e41b80210032062c08041f383e6292c05984af0fe10fde41f84a3101908de0928236861310241fb412382460c220cec19d108118e6388831b1d01044e089883a8c6f0ad472142f785ee20f22c4c589108118d6011801f02ed18ce38e8bb08c63090c3238230832720cc3e0850b032518a61cb8393180d165641a825115ed0fde2ca83f68a8f042c2a381710d1d18962c887f5000d07960f288368c3f24e45cf45eb8fe617aa30ec5910fea1e5a30dc487090a1f9a087c5af021d0c261848dc68c3301e449446158b222d2a04cc09917d9026e1b1809b0689040e41a84430096040a23bc841092e2cac17a435584fa246423b409b8136023c1aa409f813e02441aa46018a5a246409c8cf08bc320d409285e0881f0e7c41a8a391482103a2fec4c90fc917e60408c5b013e0322184c1f7073e29042b48a7b06122a1c18845ed907e0a4c1e583008bd721043828a008a8f142c3e385c082271bac26840d981b223aa02dc05b02261a3a065c04b04a20ee4065432590321eca188c1f7073e29042b489ab0a8e1ff45388311064a2b522f2c08705950bc614582f105dd178660381628207095408145d9816e1e5a2e3c75f0a16235a2e2c83f02121f722a5c13b099a109a173c2551211010e02182e6876b1ef43be879083df2d140f78b6115822abc5d68b0f076a152a25ec4bd1081103e2078bbd0ad1114e41f849708a5103e270840f06650a76135829d05dd0bde02182f7112903662af80d88b7b18540f345bb877a1d0a2dbc7030e0e38da2d8c68b12d516be29f83371c61169e18585251a59167e321897c8b372a144d481f71356151c4e68831106e27b471183248b1f0c5c1ef4521849a14822c0cdbb0ca504b60968d9680af272c02b89c881f304c407c886f0b0116260cc89488b0f172c16485f4846f066411c84b5046d067624b819d029d0dbe3bf836e8b0b0c7c4d54203824a080a012c0250a5915d62ba88be8a87022c066453f94e212a6188850d1afa12a2294c02100fe277a0f9c1f30a8502ce05985428667295c19945278d12149a1b7c6fd06dd0c0629f883e837b06f44204283878e0c020bec17d10810006000828286d71e341b542858d2a14a20c6c27b050904be0c6883e81b3354c6bc407b80f60362006c12f00190e660928398895312a4514454b93d62f042a54325864a2372290c2390a41160e2a985570a5d160611c8199046515fe58f88fe8afb151c4df427584ea0cca2bbcb29131115ae2b583588aeb0a34299400d8152003211bc251046d129e06e84a6864f20a4193455f944a20cc41a8a3917f2157a2b9c3fb046d15ae6908cbe8ad32954199456790821df442d41eb810607aa2b2c2550289158e0578c008abf26ac2a3455b8a8e29ea2aac54713990cae1898911065515364198239024a330a2a4c7d718ca1522195c35906aa0a24195454b97a62c7c3eb8549984239aa253c0df109501be03e806e88ef0a3c3bd4203847206641014421815a10821b4c77d04ad0c9e193832d1b160be459d40d5810203541b480a284070944101436f8cda2b7a1b6c36f0a662ed41b68bb6878b129c24c87e8804b00946c24347864e362a023c047068d09c61e2827108ed0c9613883c506490c9e13883c5064d))) (q (q (ReplayFast.packedGroup 6 0x167400a8295077a1df440e84ad19561cf438e87390fda0d5443a883b165e1eec07582c5087a27ec3d982ed085a09fc08386f50c5a0bfa008c017002221041e8814e83cb089410b883518aa12d2017c23d096610cc01741d783ee26aa089c1130dd6141c59a417d84d60a7c1ac4155948215a2076c2d3082a058a05cc83b0a161372033c841092e0c5c17a402993fe398a00dc83d052a125c014801a80b7210418b8476806f0884114883f006e002c654403b86762b5c44940378efa083c110822500fe000c1de883f001620d4054803b173a02bc01b87f519ee1034655831b0e361c7431c8c410cea20c432185e3106616441eb86450bfe055201bc20f0442089403f8003077a20fc0058835015200ec10b805b00ce20d42ae8595006d019e4198221107e01fc41a8b9d0bc620c4057822500060ef4005820f015200ec033805b0c8e170c32a87bd0b4a20746638b4f1a0212d450880f1020a03b40ff8d2d0d1e164c41e8ced0b921d9430f405b80ce01fc41f8221106a2e74107822500060ef400580a90076178c70c8ced107e088441a8b9d0bc6347c3f787ed0006315c39e88991062083c0be883f00fe315c38e871b10ea000c1de8d3d044220d45ce85e31a3e1fbc3f6873d11323864052800b0452089410b820f16d6238457d8675096a20ec62d827b04b2016c3dd808d107a1ecc32487650eda02e20bec83306d2191c2e1865501d620ec6ab87cd12c103ae419891b0c3203aa05cc7cd0caa2132033c07f107e07dc207839f016629fc5388a95015a088441a8b9d02fa083c1128003077a002c054803b18c62f240fa888f1472306c5d08c0b042e30e46638d75106628942af8bf90aba16545b587fd096a169c475859d062a128462b88fb1a7a1c7417d8ded10ea18ac4dc8b2f0b3607ba01dcb9d0bc6335c21f8d03088e20ec41e877d198e25346fd8c43106616b42d58c1d1246121c3fa8c571af610d401bcb6b0b4d002e03f883f135207dc1cf80b303ea306c00183bd1742302c110878d015a02a40528bc9165613644208c63187220d42078b9d198e29fc56485e31aea223c2af8a7b12aa00741f483db07ce340c29e835118522cf42d685ab011602e45568c1d1af227244dc87f511d6002a00ec0a9014a136459588410f1a01fc1078217044208940018835198e35d44198b9d0bc60ef42ae8595003a0c6c0338cf706d612d401b803b08e2209c14681d6803b24446968c5b017e078a00dc3d31656007400d82e283c70f9c1f5882683af20d43c6823f007e02fc70c83e719da157427b415187560d740f641018caa18ea019c83302da00cc0a840f78d4a307207ac485003e10d402740038452088441f800301ea085c112807f000620d441f843f106202bc05680f712ae20ec68081011062089410b80af096a166408285a5198e14dc277410190661a7439f831b0cda12d207bc003107e20d41128217107a0294463804b18960b2a07ac84107921aba005c0c50d01000e05680af044208a441f80f50d5e20d402a82b50e3a03dc0018875063602bc4188c8d1076040440e877d106a089411082170bc6331c3a1826f11ce1eac29e874d10661ed457b855d059a002c0f18655109a1fb468f41b1973a20d207ac2290442075c41f883504422e74154883b0f1a01fc41f8831106a03dc14b82250442085c05785e3015a040440e80a5198e06c43a1873f04de1d34001831b106621d429e88e70f562bdc07a855d0f9a24443e782cd0296195416c40f7907e03dc41a8221173903de0f28835107e20c407b878d044a088410b80af0bc602b405480a509b22cac2f582a51076207466381b104de1d0c39f88330e9a0c6c38d88750a7a1eac3da85950aba0b340f186550cae0b6634b8d1e859b1d3431d863f0c3e0b32152c75510d21a4c59782a50e910b3630d804e83cb08a411081d7907e2104093c4970e01031651c883510662894346405b9c32209c16980bf018a0d5c093836312220794220805b0bc6115c0eb40f5906a20f41dc804b05c603d400e423f817e03141a841198daa1d4c35287770e89040638287530e8903de080883481d703dc075410182320aa441d80ad015e0b6411f8119015a0aa441d82d9015e0404056875700fe0464154883b05b20cd411482250c6e1df41b9831b0e761c7438d82cd1aea21d400f87ab086a013c488853305ee3864040867085ef186c17b4373815a02bc15ac73f03b31a9c34e89d8820320cc0ec873f0d4e04044ec423f8e8a1d0c18d871d0d4e08fc67e85990969076619a807f044a088410b820f06361cec1378443056a076417bc5e313aa20da0ecc10105ee0764025815a83b31df43ab82cd009e2444299848710ce186c54b8e190ade37740ec83b4866b02bc38287450ea620c216cc2290b1e2102154c0ad015e3234418423f851e2cda07ec0fd02d2219208cc0ad0231059e1b981f1106d046641e8229015e1a7436a873f0e860c6c3ab81191076059c0d8871b107e0b34080883304422dac34e877d10ea14f411284b501f60d8c33a4101815e1a743a187570e7e0c6c36a82cd107e20c43be81b10e3621d429e82250442085c57486471a02040408284b4820304bc29b816305a6046c27789410202013c282863b0bfe186a0f1c217044a157403f85951a5a24440628e79104e253c25a416786360f7a08cc0af107a) (ReplayFast.packedGroup 6 0x974321804d03761b0c2ac80030ea612542a280350cb61464227877303760974321804d09ea000c3a985590376151401a865b024a0974321804d007619740018035099d00ee00187530ab206ec09289e1006b00d4001831715b500d60ec86430006151412e803519ca11442ac8753092a146428d85130a2216cc04b883b00f2000c2ac883b085e01f4001803a80fb210472f8893107e1e3421f854a80f3049441f81bb0f561eb403c878d0d2a1b6408287430e920dfc6c08705033900ee2ac84c9107e080c0cc803b12b500d600181d915b600d441d855900061d4c24a825d009a06ec061807d057e0acc15c8dbf107a14b42cc808f08a2025c28c87770a361d2428986d90a2216cc3d640c380fa0d7c265407d8006049403e883e812f11442da8db6811f1d4c0f24035811e1a9c41d842f0c86000c2a280350ab209740268097011e0ee42184097818605a404b899e8187097402680f70861025e04087270191023e41f80030ea615640dd883b085e04a43218545006a0974026898900f20b3c03e82bd133e35fc2fc407d8ea615640dd88930daa1d046168841107609740268989092e17e403c816916521b64501828d02fa021c2b5885f00fa16da01ac03519c901f62df890c8007000c1064079907a0a5413c4003800601e41ca883b0d26000c03c839510760e041bf837d06f6030c304800300f20e5c1c9837b01862b9a03cc0790d26000c3b180c30ae101e6061804d107601e434e883d0d4e09741dc82eb1652325c0084079800620ec1ce839b018632d2038c3ed117d01be2478db6800701c42288003107601bc42087d9009a01c42288003107601bc03e8079165a05a40b68487024a1b1a03ec06f1082000c41d80c3067101be2428559000620ec061806f02b22cb466b81250eaa01c40e5407984ba01e2037c1250006156412e804d121e0e0c242825d009a04944878b2d068a06d45b6827b107d000e038848f08a201bc0018cd704be01f2001c0c310f601c4228804d040e3a9c24280c3165a0974026834506920a04594808f012e03444d8800280df01bc420807c80df20fc12e804d018621ec3fa807108a2038c75086591c322cb40b4816d0b7e10fc6808c4105f60e1454b84b5067a06dc03740e381861fd4026883f09922f9a061c25d009a01e609280e280e301c40f18643018620ec03c875512a215bc64041e390821c4427240f78252251a061c0710bf601f641f812504ba01342208989152e05b40b48281053214ca038c07d1d3a01c474c407980f2247203ec071091a16ac749804d1d1e01c612e804d107e110454b8e8d009a0974092883f1312110454b827d05022ca4038878d03c6002c06185bf087e04cc3d3852d07da01f2061c299108233cc66380c280e3013412e81251312110454b8281165209f420a80f7009a0974092898905022ca413e85bf096a04cc038852c81ef0a64420877d1a3e33cc061869d01ee20f42c5829507dd030e40e877d0ab2097402688e701861eac34a88370f6a253c32a8939096a325c3a681ba8533121414c406f826601bc2964441906a0494596898883ab38640ea8a06803320dc00c8528887b373c22d8de8886b29c41ba42e785ce20da219cc5102ed10b600881a8882b121c3fa8066881f132c1c8431986321492206c44706e50f9e1bc884080e302940cb8070846308d4440823085e3111c02583b305e10f7e2c285548207040c14b43db8e0a0c6c4ad4053906a04ec239805307e90e7e41987c70b710cce4698a0103362e720fbc1f7066628e40eb4391815a094411543758afa34e46e88355931a0d521b9c835009609440ad4305860a0bfa1b8c555177a0c221b5c1250a41045e41a8251022d0d7624c819104f5050e025814286af05d46fa4355950a15520f6c1ed066628e42c24335894a34d207ac31701e9024e404809283e707cc53f41f583e607d2059c0b314f90c7e0598a7e861f02cc0fa427184e226fa184c27113990bde1388a7a83ef07dc27042ed83ee0e7a0f6c31f09c1030e061883480c707b4031423d861e08f210bc125042d0b8e2e5854c82f305e442040cd83320332129c2530c950b660358390859b104c18440e19c320382162c51f1081007600e883a805f0e7401742b5991e0ef42a1429f84ea28e40f98db503ee157a06cca3903e609d453f829f150a36940fb80d911f50aa608480ec854b1f046e0429f83ea368214bc04b0ac904062e5863d020103360cd818b089220da04fc081013e033213fc0af0ab208aa13dc48509922dca135c50d06b634646e5423f888e213a11ec8df0f561a9c42742259082121402d40318a5a00c4300421784a215ca03ec07d06a5083e1ba8371180d076e1e484c903b507fe4188541125107be263845283cb20c42ac8cac83b7066465441799012179c3f04085814a021208bc8350096045a0a7c1250841041e092817881fb133422a40eb861614b2031c357117e023470c8606803b1eec33581da8023004441f401786260e1200ac0fd106900464188221000608a40f28011002a111c41a4015802a1b6c36586c5003a0c54555883b1c121d5413f89fa802b20d400a8229044201fc0f2801100060ef41128217193a012c3538063058a09bc2fc8c410cea20ca00ac1e510620894110820f000608a400584a1106e12742488c790022118c24b8e19002e)) (q (ReplayFast.packedGroup 6 0x2622037c27510662fe45128a3903ae156c5478b8d062e20fc24b8ba1137224bc128806f144a20cc5fc833718a2036c00f853280df384c5628bff175a3a244b18b168083020c1b18670805f00bc04f8e9a805f20f46d68833005e01bc189883f013e022c1d88c5b165a0954084883d05a20104092816280df00bc189809f107e12841d88c910116095408484e5015a13e46e28b310c1d010666b8dfa805f20c4419809f0116095441f84a1021220f4037869d0ab20494020831b0e361c746208875005e156434e82db1d4a1de41b1853d0ce900be41d877d1ab6239c6af87cf1aaa1e9c2ae8675008a34b44888075075a0eec0dd810101ea1d34633802f0cc61782020c83f013e12840458831107a1a7429183510526062441d8559045e20cc2eb812504aa04243fa877d0082139448a8cb3165a26240b18045088a10e46218e3f04c218b4017872a828b0114200409f813e3a5a03ec04b088e157403e409f813e20fc41985d7024a1fd43be89151a3e111c62083b901c734f433a40638216018a04fc83d1b5a027a068c03f00a2034204fc77d013e20ec4198831107e051418983b1024a094469e8d030b2a038a0a2c06f05b62f642d58b2e813f20cc41f883d013e0c4c1d88d3d0d3a080c088409f906e20c441e809f01e9044609285d70fea139468f871b0e3a310443a8d5f0ce903d634e8559103a2e4c27288b90e361c74401880710ea237c08082df18cd027e01b8831022220fc41e869d125e20cc24b8559062e04940a2869d125e125c2ac8317106604942d585ad1ae2248c291809f0cea03d4621414591be357c33a809f01ea06ea088c83d10620cec41985d70406244a071c5d70fea1df46818d1f0aba1882063ce33068d01d60b384fb05261002037c5d700de1c6c38e88751062000c2cf406f9d2e20c441f883300de175c001864300ea04940268559198e09441148523018e325c4c4808d165218cc497877906f101be419883f009a175c418806f076202b409283130fea1df467b840b013e038c594898904a1038e497883e80df01bc272402380460084505400580da001437940c98a1e05da05ac50d1b31026e1078532812714d40d3838e80eb123403a863a811f172c3218833011e16442de4091809a335c3d3408f906616943de8591000e1762037c093014e156429580e30b96167c246806f0d3a023c41f84971066013404885891826125c2ac83170d3a04f422f89231ae21d8c128892f0a46026c2bb409190660c5c24b858918261a7409e892304a2148c4c485f9022101be05380930b9620f4048814500dd024641e883f014e024c2e5859f091a024414a82d7092e28e42ac852b04ea07cc0f18da5150a04f40268833088e2f6c30b80e318360c5c60580c902fa056462487550f760ef41ac82e5069e34840a88b2d0606023405a816102de1ae20acc3c918720f4418b8973171a125c5d08833107a111c5ed801116a628e40fa827503e6223c5e4883b167a0be40ac8031155a2c3454781ad12c62a945898d5113d6373c5d68bc117a61f5c0a883bd07560edc39f892318ca22b42bf8d2906ca30a20bec0a7107e024c2e5859f091a024418b883d052a0b5c24b8559027a01342958833088e2f6c4bb817d00220c8c703803082fb20ec6248193077a311c6428215171d05be308866f0591054641e829518120b92064c693033a20ea048c559107a004422385cb0b3e04f4295883301c629d41718caf10761a8c46183bd0a2a10b40488279051619d2049c837034a20fc24c80c9014e20dc0d2883f0212038c026844702a220fc22380a7106e0694084849901c6013412a81df011a024c3c683c903b2175467e8d750f4e20ca049c83f0212029c0718559185e175c3be87f50e2218cc34f87eb02fa024c419415183de0c5c14a83d502a2078c2eb85d5037a33f4240847d1aea20cc092816e819320f418b80c90bae0d9a064c83f106e0424053804d0b3e1a7c126813d1066385434a898907ea2ca40648c4082df188c4d2816f048d078e12681d9907e029c026859f027a188a0e5c23f107906ae4198a2317fa0f7a0cec69d19fa20f42cb8011064600c20a2c6930289064e0718bd882c30134085816081c31d5466589c7079d02d607088d5016a1342070c0b51b79018616480e080b3018402c417d824a04ec4198cfd1ae905162cf848d011f156407182dc80df0514037808e828b00440538559009a14ac41b824d028905664198bf9144a03de0eb855a81c7174c2d5859e814f000c2e5819b173d00ae1d98be1014e00aa070c1e70a6900ae01580c6819333440fe870f1c6d030e710843c816f2ff4414407d931205b45e8406f88a201ba001c1d9000620cc03e884104de000c03e804d027620cc2d288410c8633ac27283691246335c10382e0814303842fa407d800601f4264883304de35d43c6883f012f1214033407d800602dc18b80c3000620cc2c8813b0c86169412e804d00fa20dc64180a11106025c41f831712b634042df81ad044206ac4868bf2818720cc5bc8d74816f20cc2d2864310761d540c9850b0f8202e448e87290d0d025e41987bd0b4a190c3fa877d0c3a18942c38541016d01f61fa883e806b00d44194079857a0e541af403b8a7615b201ac591073d000e01a8693006a000c3a985450ab2013432d8387024a00d400187530ab2) (ReplayFast.packedGroup 6 0x268a002c10f14e226a44188daf004600143028205064d008e5388daf0046392c5058d6918a20cb2087ca711352075c2aa810f106105865528355154d043e087841b02c105b641d86730f8e171a06ac0d5109501e618984cd00f1059e5eb8bd3131e2b2c5698ba919be30445778c1b12e903ce11c818b049e03cc25a823082a31c440bc85e711d20542050c95f0141031e5a8883d018e0cb20b1c82906110586538850d19c612a20a2cb45174222dc49f897303b62ea44f58bd30289056642085d102a104a65c68b2302510556420871b04ed0546420871119f105165c08cdf180904ce3de8324825714b418c853082532ffc4b180c2823f09441d140f782da01d2019c12504a200ca03ac25100e9027e41e883b12fe2d4459d88370c2e2a1451284af013e2c1c586896316262f2451c8275063e369455f847f17ae2f4c4c78b1f13c622444ac8aeb1862378466f8ba9172a0d2c65d80f681872e844b980c2823b21043be81159cc616a442087f51cc6168460e41139032237a07ac841101203d2088c5a10ccd03d607a88408203094464540f58e220b12070c56f0b221fd41da40c39626030a069c0d303ed03662aa843306e1002e255800a818727ac06140a193c60282069cbbd02a903265898dcf13d62f5c58f8bd30a91030e5eb8b1f17a6278c5c080a1912230c4578409f861e2a0204ec30f111d025621d80948133044c41d4093881a20d2047c2b305e101be0378270810f030c5ff406f83ee0bda01ccd29124100be0b8890e802320cc28481e0801713541554003906200440058003107e0f341e584b504a2027c1e488410bae1fd421f878d02761f9c2ac831d0e3a1c6c04383d709da17fc1038837028a2e72008c00b000620fc41983cd079612d44188011107601cc18584d88023002c001883f079221042eb802f063a0c6c41983cd079612d4128809f12ae00441de8d3c805f0ec4419883f062634f4008c00b000620fc12883c91082175c3fa878d1a3e0d32001c02f0fea175c41885590022002c09d883f087e023c41f800b007200bc0088003086e01bc680842f10fa0b0401b821680df1fd441885590b2220ec3e3850b03fe1d5403780d70f0e074c04c8092811f1df468f8b5d011e097425182a9106d026626f87928073002c01c82bd00060e54189835e807320ec41885cd107e002c64d843f005e1fd42eb801102761df45ae8d1f04ba00ce2ae80c8802300bc01b800b027620fc21f8003002220cc217842705820aec10b4011907620c43aa800b107e326c0088d1d0016000c419883f005e10dc418883b0eaa076c64d81bb1a7a1df4088401184a204ec41e8011013100be0018841001320fc24b85888007088c5cf8003005e20ec108800b006620cc01c808b0cc208a425b84c30446086441f83010b8a10fc0848263051a002408e8533013a150c1d685e0807320dc01c80039062002c26488410fea175c2ac800300d6102420980d88007002c2ac813b04521324420883f043202642c886410fea175c04385fd0926074400186330a760282001c3d70a5e1a6400140398016132441b86df005e20ec0058229106601cc1118219107e34044198b6b007101ce022813280730c642968073069900be00584c9099a088c41f802f01a6275441e883f1062002c64d84cd0eaa347401c402f906600bc5ce40d380161324266883701a600be42087f50bae20c449485590eaa14ec01789c700d603660e983d70bfe3a82069c00b099a132442085d71066326c41f843f0fea08a410c813b10621d5406989571a3a0ef4068855d023d034e41f800b0452086409d80988193165473440878e3a1a64043409f907a01a47054099907a231c64585e50285025624e8268805f1904037802f13b5021e2ac85d70e3a1c6c49183d70007000c241406f8c82175c3aa80e11ae2000c16c4069810e050a01cc4a1011609540948afb01a600e201dcbcf1cee305a017c7550a1600ea005c8310ab201bc017800b0f7a210441f8497052a111c16b80110b4a1904065804b0772331c1988317197201a41ac80ff155235ac48c82ee81072ff468c80c880fb2dc4697406f906601a641f802f1082002c1288125077201f2005c83d005e210403781a5001620fc0d7400b80de00bc42081a5107e126c0458263107a002c265869d044e08a425984bf049a20c418b855901a2020c03488410ab20c5c1138211013101a641d8c8f056a3a941de823b00d20f8c04a40999082126c0d2808b04c620cc265809f08b2026436a8e7b13b9026604c892f165214cc08a8cc2813f071417a4083871207e40fd8574801701bc0178841034a126c41e8083106600bc420806f034a126c18b8c4700160e62041c841062e311c3c68ae880df01bc0178841107e20f4574878d012d01be0178841107e125c03784cb0b1101be4198bf9144a00bc420883f106e172c30b8a85107a319461c869d1816020c6af8a3901b209d414f8831024a15642cf89b904ba16542c2855d0ab62a3c5528e0318921b5441d89a900dd020e419802f108220fc24b812b062e20c42ac8083187200bc4198bf9025620c441e869d0b5a16ac2ac82dd108228942578275063e369451c8c0b150a20dc30b830f150231944d481d70ab62a3c55288fb00dd020e41d8c8d077a24bc7408b29033209444c4804512ce0c2c5954075807e)))) (q (q (q (ReplayFast.packedGroup 6 0x13ac41a85611472075c016834b1a5e20fc0748151011610fc2508473027e05d462681030255054660c8a8502c614346cc8acb15a6304457789f0820716642c140f980be20c4036883300d320fc41a804b0772110c440883b0f8e0a5408080690596382c0fc82ee80bf01b4419801b108220c402f81e503c1032e41d868915061b14647405f906201b441985610036210441a80fd027605640ec805e814324ec050405f907620c43498ccb01f1008e418806d1066158441d87550f8e006c4208711030e20f402f806d030e006c4208711106220cc2b0883b03a213340118151106e20f441a844300960ee469b810280bf38240f086930efa335c41a844d074e0dcc128804b0722154c05683b307161d241d1805f01950746418883b106a03f409d81590d2620c441d87551859063647487e4830f20c441d801b108201b4419818d030e03f441a418d8c1a1a243be8e870aa60e9a0c3c83b0d12006c42088310eaa2492098cb25182226d206dc83b10622a3c06d855080db20c40c3883d107607ac0fd801b108220d403681d10eaa1a240c980af047204c411681bb0152029418d883f087e34f426c8b6b096a04c4211818d0ce9061e41a81eb03f604c4418883b0472006c42086930f760ee411681930096108c0528187008f20fc18d883b008e1e54376898a83f707ac0988239099a08b20f5c83110761d545598b3b05da03cc538810f160e02cc00d884118721a4c41a8a3917f2034c54a8a79157e37540ff8bc903c228940eb8435168a37646f381eb0d06064a0f5cba1116e080c0798ab31076006c4208693106a2fe453882ed1472034c53c883103fe078451281d7086a02cc54a8abf16762d146ec810f160e37546f388b7174215f45e48d6f1ace1eec7048c39107e306c1dc829b032603a407b8093150a02bc2b1818706da1554646831b03d61b6c69e8bd705fa07ea101c83d0696026449f883f18362f4c07480f7131e2b243d08d2f014107ee6f68bd31a5e07ea0ffc83b0036210434988351ade359c11c825108f507ee4c780a19bc2028207ac8410ef203d2081c103106907e634486ed150507d63be81f8808f20ec3aa86b3061a220c280856f124630dc2cc852d0596011a0acc25104fd03ce418883b003603cc0ac883d1082183438889f90aae154c281864c82b3006c07988311076210441a81ef0fea056441b83c081e720fc418883b0eaa006c0fa81fb107a07fc2508835049a07bc101846f165a39e407942038d12210441a81ef0eaa382466b8473165a022c62681f283ff20cc327850b06ee00720fdc835106207bc6b641f990821f9c48a842a83eb006c42088370ba220c441d883503de1d543fa8c0b0d261eec3be88d31886347c48a871d03c607c416785951a5a06ec0f9c0af032507c641a8bf912e62e845598b3b05da28e4069831f013a2c1c6d28abf1baa20dc5648b8d12c62c4c42087f50ba2306c3be89151a3e20ec34988310eaa30e408a8a2503ae156c65d8a0d17ae23e4071883d069602645ca84071702324c4f1889112b22bac61880f70f4107be09e8125009102c605883d883db20fc14a84470559035e27584db01ae14d20f1c8330c2a19ac01a40f7824a03da093c0af052d03e64198819155100d641988190091007641d88330a16193c01a801d1031038e41a804b04a2110427440498d0a20ca00dc83b003620c409383170a721d54349883501c620fc4188049107631241de8693024e20d400d8539062e1eec24b8c43188234f413d87ab1ace19d2071c0f9032604945e680af19ae20fc0dd84971882038a093c83b003620c40248a750d06064c41a4049803620d4101401b9806049c0f1883b106220cc28584cb096612fc2648755035a1a4c00e883f0036155c2a989ff074d006e34988310eaa142c6468741185a0ef418d8e2d092e1e346fb896f074e335c360810d106a165c26b801b107a08942b682950092090c1ac82e5046a0d8412282fe824f20fc0f1812683d72cec6ae88630a1a306417e41e3906620c40f184c9099607820f3ca7114462a141848837106609ac29f41e383c607963be88351066094441880ad0c6220ec3e086930a3a11341c841e3906220cc57081e18efa20ec2858755054a1a4c00e8ccb103107661218647045906ae25a8424816f14fc73b402d935200b2036c755126900b60168c5114e2288c0fb8a7910660dd405b806d01050086010806d10e6384c0b1ca23135220c40d58162816f29c44d48a2303ee29e44198831005a02dc1ba41d380d220ec5f08447052a1d546c486b281b334ec5424021944626a40eb8a7103ee29e45478833137205bc1ad8d190106372c01080d91c2505be0eb8a7103ee29e4547816e83a3149c0c941bd98a60fec0c941af907a0a4415882e8835b20ec34987c1150501be250818b049a04240f881ea805b29c451181f714f220cc037802d1a72318453883751a7221cc041419d96e234ca088c7c102220a920b8c4210d2611320b7c55502dd03265c689730191036e53889b903da29e454789a902e234e46e8862b1ad2036c184416194e205820c9c239020d05f6387881882c315f40b0417183da29e44d48831151e34e46e88e5302c5017e70b89f700bd01a612880a500d105be4dc89a91062384c2bd8310821f02cc04e406b8e0a134a002c9b90009008e03583c30aae) (ReplayFast.packedGroup 6 0x20ec41883b3002220cc28587c1107e024c2238101023e06a401580510a6627dc34581d280230054008801b111a018200ac015004720c441d8011000a20d40018a751806008c00d8125044208540d282c3106e20d40018cc110761a4c53a87bb09ce356466b8b8f023e012c1d983730a6627dc5cc83c70741005600d819910820044002883b10620054419804903c220d40868420802b210400287f500221df441d87bb0036066c41887550d2617ec7048dc10fce20d46b38e19122a01843df888b008200540938621065616ea030c01b033600142fd8c0b03e220fa016c0af0ab2054a008c01b033220fc41a8831107600140f788410fea006c0cd8d6d04a220dc6b18011107620d40f782511ac635b40cd883710821fd41dc8295165a07d2008c8330a161f1c2c8864f07f2004423a80610cde069c33b4005803600144208198800b001400d819903162b2441b40059076001441e8835106201fc00d802d00c6382466487bb0efa300c1978cd7107e16ac5ec8923033606640198e190119018e41f8831000a20f4016883b003601fc41a8c030d1215643aa81bb1a3a34f4167843f04ca1df409d8221032a088c0cb8215012a19d41a68c5709221c6c38e83fd0f9e03e44ab824115ca0c841d486290bc226241f58045050e0fea016c07f12e62e3441d8005107a1a244188755013225fc41a8b5117420bb4538810f0166006c59d8ab30332062c5838837150a2c344b18b13005a30e43dd8a39107e306c60c80d3152629e455f8a8f1a720d2c0238833144a2fe407b81d70f42155405a806c808f1df441d8e090d121d542b089af022206b42a986c10e9100b641f8005106a10fc03f8ba101fa2f2400d818b150a29c41768a3901a629e441b8ab3107a20ec41880db06962e345ca897301662a5455f847f17ae25fc5a8810f16762c1c586896316262f4c4c789b91aa204ec344875501321df44db802d0b2a1e846058c1b028900b641d87bb0036062c41b883d0d1220c43aa819b1066142c2b08133017220643668285014214bc1668828800b006c0cd800515b60662002c00500fe006c0cd883b1062018c00d8005032e08740ca883b10620b2c3dd80470036065c0ca82cb005a01fc0c58837033201a44184047906a012c1dc883b0d2606240234063965e1eec3be8c03065e16ac5ec831300c620fa034c83f106a012c1dc8183131500b66018005906a012c03f83b912e62e3459d82ed14e2043c0598a3901a62a545568a791742006c41d8831156606640c58195032e094455f8837150a37545478963162600b461c8e090f761a4c3be8cd7089a243c1b98069106628945fc859502d62cb40eb84350aaa2d145068bd7000a029c66b883b0eaa0c4c5f0837f0972131454b856f053a1b3c1868533060a2252053cbc9014e20ec3dd8755167630642868cb71872210441d85b10c4e1b245ef8d2e814f0bf46978626800b01fc4b98ba105da29c405988351472034c54a8ab3157e2cec5c68a791062006c0ca8197005a01a451281d710662fe421a8a0d03162a142aa82510efa20ec34987bb089a382461c810f155a37544b18b13151e20dc3aa819f02e202bc5e4818f0db6333c17e8b95000a059a034c83b1c12012c0f081ad17c21b240e5883e805b20d400d8251032e065402583b9106204ec1658947005a20d400d8195107620c43e3806901fa110c02583b9084a06ac05780cb1a6d00b641980a7043e03cc10f8197032a0b2c221883b0eaa1a2464b8b2905120a7417786ed043e065c0ca82cb10761eec20e86b304b200b2079cc9712b9029e221804b077220ec3aa81ab0f760c5414788d10ade30dc41f40a19836006c0c58199156601fc5d089a9106220cc0f3816d1b322e34697897315963784569813080ff006c0cd81990316210441b88090e2201fa046c841031a1f8203fc8410efa1f82016c51707f5008e3498841187a365441e883f024220d442085d70c860ecc025802d108220d401188090bae19fc2608c5d10ea094403f83e111b6023466b87a70216077430588cb0be6029c2fb402d98ea1e2c3c485cf0a5e21d416d80a70c75008e2eb8833074a16943e089a700fe31ec12d85d710660e945ae8d4f014e082200dc01b1082008c016883b10621df43dd832f0eaa15647048693180620d466b84e71ae2248c328883f18ae00ca031c835024a094402583af052a08f461d84410c5e018a036cb97174228345eb858115962b444c780a0805b20d441f843f1062008c2ac801b108220ec3aa805504da04ec03680f3107a1a24081883500da00b2081c9c71146255c42b89b706360b3c07cc3bd1a7a1d942f1849f0efa0ff443a8595082103ce00d8023106a20fc02a813b00da012c1dc826d01f220ec418875500362104011855901e6107a07cc795059e20d421f859507fd03ce41f8831106a008c00d8055049201b6601802280bf24ec2ef402d815a094411c84f0804329c44dc8a39004220d2011c01b108220ec418806d10661d542b0805f0206006c02f802301e601b455984cd096e130c4408bc901f226e401641039c12078459786930efa06b441a838b107e168408885830e921b04463402d906220cc41e816d12e62e841768a710166288c0fb8a95157e2e3423f8bd716762d446a8810f160e375441d897f1c6a2c4c5e9898f06161d5428587c70d12)) (q (ReplayFast.packedGroup 6 0x94402084c3096e00ac4dc897317420cd45918963162627ac5a880e9096a14b400e854f008a209c085803b192e148c38d871d1246179c40c81cc801f30e446f84f3172616843e786670666230c3f687ef0eca1b4c0138057001e0dd40288b3d199621a41d3406b906a20fc07f8e51025d015621487c3018d00ee60d8b81000e2acc51c8835174200144d485331bda0a042148055183e079c01d8c0e80d3017c030c105032a04b202fc4b500e614b202ac83f051a272c4e480dd01be0a9c1f982af09220c1c2534049861620d4128883f0356109425883cd020a065409b85bf017604bc07882d3046602fc48881b9038e07240518c4d0a661d8c150833e80670c2c41a8251000a0a5422383b900961df43de8cc7089a024c080891905de240464b85f9062a12d2012c835107e03a40028e9f108203f43be87bd11be04342d085a90092001c41a8251015a067c26284b9000a210407e877d18720ec441f8e9f156626a41768a3901a60c7c5388a95157e0cd453c8ba1171a25cc019839506260c2c69e869d16a22c8c6c98c4312c619d40bb802b1626288c62d80fb03ae022c1ba8a8517fe155405588f9004a00fc05e8d691372272428680c71cee2e5c2c08acb15a2017a012c835104e056c082853318be0092024c4790acd011e5118a71147220d425481e700de020a003c007033621042e88054808320d441f84a1021201bc07640118ab6292c526835b0c6a06040bb838500ee05ec244848b038a0352003c8410efa244c42080470092001c00888410efa20d40038833107e0b3c21f80f7108200143fa8d1f122a094c6208d2d075a0102008c77d18720bb441a8a3901a60c7c04e8ab300222cf4583883317f228940eb855b12aa2afc41f80f71792001474f88410fea347c48a8c4100c2302c0284063803e0e12030cab31976007c037853280a325cc5d08b8d1baa258c5898b51183620fc5a28a0d02522d6c0558c2918562fec313840503d201f2020c833024a08e41c284890916073c34840078022001a011c105096a0072003c841000a0384418864f106a20fc6638e9f0fea1df41f3811d0f7a16440aa87e7000e11b438e861d09c604cc07786790f9e0efc1fb8041000a340441a813b0fea245468f883104a203dc57d82cf004634b43b181bb015e160c039859901d5012641a883f000a21040248835107e001403c8e9f0d3a0472024c83301ee1fd43be8d1f003e39a2023c83f106234ec41b88410fea1df41f381551a3e245438e80e31066193c2c880418b7a197a019c3b9106a012c41f8447052a09441ca8313015a0acc04789031a7a0bbc25c84c51caa03fc0ae811b02e607b424882f280570d5c41a40238fea245454b4011906a20fc4208011033617445ce401d81a220d200ac8310c9e142c3aa8376802321043be83e7063620fc3fa8d1f0f7620d4008883d0d16310c41881ef156626a41768a3901a60c7c04e8005002a21043be8011107a1a2c00d801d002220f441a883f10821fd43be8d1f0f761a2c6218032803b0454419401597920054665875502aa26e401a825115ee310417d8bf90aba34b4628808106c60ef40dd800f06a6052c16a85830ab6162c4aa8abf109200742c5877d106a193c2d0854702ad0076512812310821df43dd883d0d16306c41f8c0b0f221aa416382b70122042c1f280e518521e8c61c8128803701e40024011906a20fc420800510620a5422380110336233c2ed85dd0ba2353c41b84a1021209344ea8e1503be0ab420b878d03de099c04481e30e46100c26c86690f2635bc35586ad0cd617bc2f8807b0ad90046420877d07ce0c6c41f87f51a3e20c400880e3107d004641983a5009216a460e4005800a006c0cc40059062001400e8011107a20ec61e8840800b007400280031069007600d81990036062c00e8005106220ec008883d005620da00ec01d0316006a00ec8371592006c0c5801d0046007403040239066004441e8831008e210200ec011107620f40028023099a210441886890eaa26dc00e883f000a008c418801b0436084c57d88410fea20fc41a81b7036a20ec3aa821f0336108c3be8d1f122a39e41a183fb0ade011420c89508047008c00282a3106a049441d80051062006c0cd802308420052011c011107a210441880230402008c008883100822e34002801b031620d441d8841107a1a246658c3912e62e8460d883f0eaa2acc0f08099003a03dc5fc87a1013d010641f8841000a006c41a82510276018c00d8011107a210441d883100a201043028005106e184c41a883f087e04ec12886890eaa066c327858d0fea17d40db819503561f1c1ee83150e3e2bec4888df902fe0fe2031c83315f6066c3fa877d1a3e065473c81aa80a320d441f81a1034604fc2f6852c808325cc5d08b8d1076004441e897f16a22acc59d89a905da20d451c80d3063e02745838b0d12c62c4c60d883f1062008c4dc8bc9106e2a147378abf08fe02ac5e9898f008220c441d87550a1600143278011106a20f434487c101ae02bc2124041906628941678bf9132216bc0918d990696344c1258de119a500ae4208711198203d42ab89f8804720d40028831107607bc21040159082244c349806a8023008c00d818b002a006c4468841000a20ec418802b0eaa1a4c4db801d002100ae41a804b002a006c10d821f0426) (ReplayFast.packedGroup 6 0x1c3c40c869d0f7a223426485390f5500c6242819117560d744b7402d8002132a013c835107e001474f8001099200040cc801b004e00044188cd10e1e1a740fe8cd9062e20d4242883f000a12cc25f8251047203dc092838d005a30b43b180310f7a206422580290cea13fc14084fd152e01341078988806320d4002801f009d009e41a883f000a0534000401b80020c5c41f8497090a001441a8e9f004e00c441f8005106a3a7c000814d0d3a20c43a9801b115e119401989d70ab21e0c0e18b51000220fc41a8bf90036302c61c878d10621d4c0028e9f0d3a26045e482ed14e202cc51c80d3152a29e40748973062e125c5d0810f18361c0c4d78a250032075c2ac878310ea05846b981bb1b0e08e43d588fb16463a040e087bb150a2cf40b78d51168a05045ad8b1316e227ac49f8bd317022c9406080f71bd900ce41f80051d3e005c00c4031907e000441a8b5f003622bc23283d1004a000441f878d106a001474f8317125e12145748020804f20cc3de869d00ce12cc25f825106161e341e8805b0272310c022802b00e2209a012c4b50325008607b8062803720fc0008096802f000441f8831003a1a743a987bd0332005c0cc8329081e2de422640179302006c3a9813b07b6005a00dc01b103204343818016803b1a743de84cb0992260400d88190e061dfc46182830da61ec200dc69d130200a427f869d13021ef43d688df00521e042ab867b0db2046200cc8310ea620d400280010d3a20cc11c8199107e125c418819316be007c01680a9014a12d40dd831716560fc414980f71909005e1c8815910ad001e2658cd8800320d441f80e9000209b40034001800e210441880170002080441e4001800a001c4188001002e210437f883f04021fcc2b3877d019a20dc1e2824f1a1200644808837049e20d46b68417088e012c0848135035e0b9c2964017802e20d441e800110821fcc00386ff107e20c42b3877d097a0dbc41b83c506d620cc3de801b107e1fcc37f80cd087e007200dc8df0b42006a00bc0050566000442087f3000e1bfc41f85670efa033441b83c5076634241278019002e20d414d8d6d008620cc09e8968803b133441b883f106a014c126810903aa02c4139401b8ea61da434e85830e91005e41a8109022d000641f8005106a3a7c418800110820804003400f906a05fc03a4001801e000441f818b0361003e41b8001803a006c41987bd000e21043be883f000a20d4128800f107a237c08685a90b42108449984b9098a234c0bc84870cfa1a6c0008c430056082a007c835108220243be871111a6023424385e91d3e0acc3888835011e012c12887bd0efa0e5446f800f021a183433e80931312000402c8016803b001c4208809003620fc002823910821df40568395106a03dc09281071b02053c0cd83fb037a12e4262808d19da168c2ce827d0e320d241a08a990366003c00f809b1985003e3de8112800f033c4188841000e20d400180210ab200140078147167a30e44d482ed1472034c18f8a71152a027453c801d144a075c4198bf902c223ec5e489b9107e3a7c01b8251181600946288081018a050c0284025800a20fc41a801d000e000c605883301ee007c5c682ed1472034c18f8a71152a027453c8a2503ae2fe40b088fb106221040108559001e051c59e8dd512c630e45e480e9183637b450580c31b9e28346a8816f01b22d42007c835003a20cc41f80051a020c2c007401d906221040108835000e207441f8cc70efa156400280e90bc63a7c6d682510d3e095c01b830b027619543e6801d004a24440c280270a660e14040861b189a1d3449c402790621564002815e804b20d441f843f00d6056c02284d8801f003c02f4021800e0014420883f06260ec469e83951b2620d474f80791b5a20cc00f80f70a65003e1e68060800f302c41f8007106a0192003cab305da20d451c80d3063e001c5388a95157e0cd453c800f10662fe451281d706ea2b14002801f107e03dc1b6812504a22e8460d8b8d061624444b18b13004230e40128bc9137200c40258101001a009c61d831915560fac73c4031971a2e8400289a910622d445ff812901562fec3138991016e34ba013c835024a040425a8030804b08e409282511b0211ec1ca80fb07f50086002883f106a0c2c0928e9f106210fc6808cc700921074034400f906a20fc0748ac91372210441f8007004a00cc5e48005106a3a7c55989a905da28e4069831f14e22a5455f833514f220c43be87bd198e003c00387bd107e21043be8835198e310c226830b01d209440028e9f05da28e40698a7114f220c46808049083a01045428a8f00d201ac01080070f7a20fc420877d106a00946638c43089a094441880051d3e3404024841d00822a141858069004e306c0128bc9156626a417688351472034c18f800714e22a5455f8841107e00cc5c68bff01562f4c5c08a23137225cc5d083351646258c58989eb16a200143018c5118c2011c73b8d2f181e334c60f80550495009e5e48ab305da28e4069831f14e22a5455f8033171a2ffc0558bd3098612dc01589b912e62e8419a8b2312c62c4c4f58b51004e00ec01f85be804f00945e48ab305da20d451c80d3063e001c5388a95157e210441f8033171a2ffc0558bd3000a0c2c68088311d3e331c3de877d089a310c024841d00d2))) (q (q (ReplayFast.packedGroup 4 0x2e3417684c9106a28e4069831f000a12fc00f8a2303ae006c18b892f002225540018ab3157e027447d8ac512c62c4c4f5869d0b221ef43278c39183638840068b3d12fe07bc3aa80150a160fe401a80c9001e19ac3d0800b0d7500b624b883504a20c8c2238e0709d204e4015401f8002132c00384c9106a094434e88310f7a006c327888d107e049400f81fd19a21c3c40c844b0052155c27f84fd0b820134017401f907e20d400181930152007a006cba1171a306c41f8087168a02ac5ad8bd317022c944428891100a2bac6188c33185230ac5fd8c1f080a07a40ce4007800a001c41e883f1066003400fc30b0449001e41988350066000444681f3106620d44188001003e001c265876919a20494128869d062e20fc01b8c2d10f200b40b4872502c9007e419883500660494128883f01ee0004265869d062e12fc4468039106a007c0024039807200dc0f94039906a21e424b8e0317a224441d688bf02960fa401c8164806f20cc41a883f01ee000412881250aba380c3a186d5005b20cc41f883501ee0004002802c8067001400d8835000600041288833024a20fc265869d106207f4668870f10ea357c2ae8559185a052407b8317005b12140274027890a2eac0428b2a8037006c41f8005106a009c0168e9f106620c400081fd19a2) (ReplayFast.packedGroup 3 0x132434e877d106a119c41f80051062002c3de8e631886113412885a90b42248c25d8c8700d60024701400b80060004418800b0402132a005c83f106a00044198b5f000611ac2338005190e017400380248013008c1694007907e000449788351066000c34e846908ba0014418855911260082001c00100120014001883f0079000e00380010996132400d88310d3a007c073800303fa33440be8028800700040038a39003e288c0eb883505da034c34e8831003a0c5c25f84b3111a006c41f8005125e000c0088ab3005a2d440058cbb0af200c401381bf01521992005c83f181600042658bc9174225cc4188007003a)) (q (ReplayFast.packedGroup 2 0xf4c09c8237096a20cc6d6822a800f20fc00380050079001e001800109921df441a846108ce11a422e883f000a20c434e800b07160804497800704de1ef400b8c43089a12cc25f825100d600ac1c28e790011001e41f80011062000c005838b040224bc41a846908ba0014419800700320082005c0030002) (ReplayFast.packedGroup 0 0x1800600140008007107e20d474f82510332076c1858ca907a2))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 9, ReplayFast.get4 done.1 0] = [0x40008600800000000004000400000000000001000a000000420000090000000, 0x40008600800000000004000400000000000001000a000000820000090000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008600800000000004000400000000000001000a000000420000090000000, 0x40008600800000000004000400000000000001000a000000820000090000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 9
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008600800000000004000400000000000001000a000000420000090000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008600800000000004000400000000000001000a000000420000090000000 (by simp)
  refine peel_all [28, 31, 53, 58, 85, 87, 100, 158, 174, 219, 229, 230, 235, 250] 0x40008600800000000004000400000000000001000a000000420000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008600800000000004000400000000000001000a000000820000090000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008600800000000004000400000000000001000a000000820000090000000 (by simp)
  refine peel_all [28, 31, 53, 59, 85, 87, 100, 158, 174, 219, 229, 230, 235, 250] 0x40008600800000000004000400000000000001000a000000820000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])

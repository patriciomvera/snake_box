import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c63897)) (.fork (leaf 0x1021842f859) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e27c4b817) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10960b414)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x105139) (leaf 0xc8589310)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12f82e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe2dbe37a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1ee35c5b897)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x113e2026a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235464859)) (.fork (leaf 0xde1a433827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc157b2f4)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x6604c)) (.fork (leaf 0x19a2444688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12d8aa)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdd5b3364)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10e615266)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x122894)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1035ff260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e638c59873)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe7dc8250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63cc758e3)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13783e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe619c31843) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbd5732e4)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x85)) (.fork (leaf 0x15226444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12c828)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c437851) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x10813f) (leaf 0xdb5af24a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee19c2b847)) (.fork (leaf 0x1722844c889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1338b6)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac2582b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121812)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1005f93f0)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3ac678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63cc5d8b3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13683c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc4d82302)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44680d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfadee25c)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ea1d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe05b924c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3345688d)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a432)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x140850))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x123896)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2744a815) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x105e04406)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeb5cf252)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb4561234)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1388c0)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae34c63897)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba56d236)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x18628c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf0dda256)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x108a0f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd95ab248)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10a60d418)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xca58d240)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xba1340e80d)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f725e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3945686d)) (.fork (leaf 0x106a0b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe3dc037e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2dc578a7)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x114e2226a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1bc33847) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc357f23c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x73066)) (.fork (leaf 0x15a2744888d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf8dea25a)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdf5b724c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f44087d)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10fe18268)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c336)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x131832)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x104a07) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xe95cb252)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xb255d2b8)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11b62f26e)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe61ac31823) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbf57723a)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x4f01e)) (.fork (leaf 0x13623445883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xdc5b1360)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2744d893) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xce595242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xbe15c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1025fd260)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac6d8cb)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11762744c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe21a433849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc6d8623e)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x11620c05803)) (.fork (leaf 0x19e2bc4888f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfbdf03de)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x148689288))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12781e)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3544e895)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x111e1c436)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1bc35867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10760740c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043f879) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xed5d3254)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb6565234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021842e851) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb956b236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14624c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12b8a6)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd85a9248)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xf61cc1d833)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x109e0c416)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10a139) (leaf 0x120890)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15222414809)) (.fork (leaf 0x19e2bc4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfedf625e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0xee19c2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe35bf37c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da394568a5)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11462126a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23646a859)) (.fork (leaf 0xde19c31847) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e88c)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x6a054)) (.fork (leaf 0x19a2744688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf7de825a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12689c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c440871)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x134838)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd159b244)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x153876))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x103e00260)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x129822)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb155b2b4)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11a62d26e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1c61cc33863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d80a)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x87)) (.fork (leaf 0x1922a444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf3de0258)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c434851) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10b13f) (leaf 0xdbdb035e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x10ce12266)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcd593242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1308b0)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14685c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe65c5250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c678c7)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x116e2626c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be36c6985b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11f88e)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfb5ef3dc)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf21dc39857) (leaf 0x144858))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe0dba24c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be33c4f88f)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21bc35867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd4da2246)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x106e06262)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12a8a4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xb5563234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xd619c31843) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbc5712e0)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x110a1f)) (.fork (leaf 0x15224444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021c43786d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12581a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xbe15c27847)) (.fork (leaf 0x1722644a889) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ae0e41a)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xda1341680d)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf825e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe45c1380)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac578ab)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11562326a)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 7 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63746d89b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc3d802fe)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e82c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1d439835) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdfdb824c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2b44e88d)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110619430)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd2d9e33a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x105603262)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb355f2bc)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11c63126e)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1a433863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5b036)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf5de4258)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d239464869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xdcdb2362)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c2c857)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10de14266)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcf597242)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13625449883) (leaf 0x152874))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x102dfe260)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f63dc79873)) (.fork (leaf 0xf61cc3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe75c7250)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11862926c)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f636c6989b)) (.fork (leaf 0x1d21c434867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc758730c)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfcdf225c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1cc33857) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe25bd24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x17e2dc4f897)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1358ba)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x108e0a264)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2022043f841) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee5d5254)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11b806)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x139842)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c63857)) (.fork (leaf 0x1021842f821) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8d6a236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x18622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12b826)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c2782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13225c4a889) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x109e0c264)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d21e434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x108139) (leaf 0x120810)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4780f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfe5f525e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe35bf24e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c4e89b)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x113e2043e)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646a899)) (.fork (leaf 0xee1bc33863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e80c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x6704e)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf75e725a)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3b47586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12681c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc35863)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10e615428)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43582d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd0d9a244)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2744a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1035ff3fc)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe7dc838e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb0d5a2b2)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1378be)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe619c31823) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbdd742e6)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7)) (.fork (leaf 0x19226444809) (leaf 0x14b866))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12c8a8)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c437831) (leaf 0x142854))) (.fork (.fork (leaf 0x10a13f) (leaf 0xdbdb024a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x121892)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba1540e815)) (.fork (leaf 0x16228448889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x130830)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac5786f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe5dc4250)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3946a8c5)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1368bc)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11f80e)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef25c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x146685508))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b9370)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2bc4f88f)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023846c8d1)) (.fork (leaf 0x10716d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd45a1246)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2d44a815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x106605262)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12a824)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xb4d62234)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11de34270)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe61ac33863) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x13224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf15db256)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10c16f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd9dac248)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xba15426845)) (.fork (leaf 0x1422644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10ae0e264)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61b43582b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcad8e240)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xff5f73ec)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e43a869) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe45c124e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc568ab)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xee1bc33827) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f2fc)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x79072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf95eb25a)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21d439835) (leaf 0x145683504))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdf5b736c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023fc4087f)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x110619268)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd259d338)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1318b2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10114b) (leaf 0xe9dcc252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb2d5e2ba)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11be3026e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1a433863) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbfd782ee)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x5602c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f23a472869)) (.fork (leaf 0xea1cc31853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdcdb224a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xced96242)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1025fd3f8)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63d479873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x117e2826c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21a433829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758723e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfc5f13e0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3545a895)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13583a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1328b4)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2022043f861) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeddd4254)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4b857)) (.fork (leaf 0x10218428821) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb9d6c236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf05d9256)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd8daa248)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x10a60d264)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21a433829) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc9d8c240)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19222424809)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3946686d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3945a8a5)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x114621440)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c31827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x72064)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf85e925a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdedb624c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e440879)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1348b8)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c244)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x103e003fe)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x102a03) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1298a2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xe61ac31843) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11d88a)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x4e01c)) (.fork (leaf 0x11e23445883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf45e1258)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c428831) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xea1cc2a853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bd))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10ce12422)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3546689d)) (.fork (leaf 0xd618c2582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x101dfc260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023c4688b1)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c668cb)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762726c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6585b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc658523e)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfbdf025c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf21dc39837) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe0dba372)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5788f)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c268)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x107607262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023e4748d9)) (.fork (leaf 0x2022043f87d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xecdd2254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11ee36270)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd619c31823) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xbcd722e2)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5)) (.fork (leaf 0x19224444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf25dd256)) (leaf 0x3783f0600bd1742d05603c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021c437869) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10613f) (leaf 0x12589a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x133836)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcbd9031e)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224446889) (leaf 0x150870))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xffdf83ee)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x128820)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63ac5d8ab)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x115623444)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc4581300)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12e8ac)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdfdb836e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3344e88d)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110e1a268)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x123816)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x105e04262)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xeadce252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x11a804)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x138840)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xd219c31847) (leaf 0x128649276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x5d03a)) (.fork (leaf 0x15a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12d82a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdd5b324a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x20238440861)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10de14426)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x122814)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16626c49883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x102dfe3fa)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe75c738c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728e3)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x118e2a26c)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102139) (leaf 0xc7d8830e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x18620c21803)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfcdf23e2)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac728cd)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe24e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be35c4f897)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11361f26a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1de1bc35867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10960b264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63cc758db)) (.fork (leaf 0x12622c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee5d53a8)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb7d68236)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1398c2)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcde4cb84a485db0bb46b9433585da35c2192c87107ee248a18dc7730f210c5e2fd89b30bf90c563a389268623248c23d8322861f16642b0430d895e128a185c4af09450c1e34d869285eb278445c42f38d361a7c49b42ed9ada06646b742eb8bea270c2fb42e98b4a1742173c68b13961a3215ac2b512490b9649182e1131e0c82170c32512450b7631b8926859b128449542cb85aa0b3c0b142c98f721edc0bd42c78baa245a162c40b056f12fc24e42b5826e1fd440a817a855b176448b42a9923a13040498212854f130424e42a5893a0a8e1b2836302c5086e48e821b12e6085a09bc9250fe204dc3fa42a186b60d640b1429f86560cc40b5429d9b16366a0f2c1e518110a6e0f28c0685330794602428b83ca300a142c1e51801071e0e38b1c84f7071c58d426f838e2c62135c1c7162d09a60e38b1483a30744587426783a22c3212ec1d11615095e0e88b0884ab074458341d383a62bc2128c1d315dd093e0e98aec849b074c575424b83a62ba2123c00b15c109160ee8a8884870774543424183ba2a1211fc1dd150508f60e78a6683ab075452b423b83aa29520ebc1d71491077e0eb8a46839728e40ef81cb145508c60ef8a26845724543a9409b9226026a029c91300a508a63a48926843b1a544db869284030d840b141fb924611ec0f8c2c1063907b634c862f0cfd07a63098615126d079e0c185670fb615820f2cbfd00022ffa0f1c91b0cfe26b433e41d994be2984041c5710106249204cc581013224720e9cae5030a2b9a0e8cb03160a055631f891d02aa24a20e6caf312da2bd20e4cb1f164205d60ba86591235071e588818d1625070e5688acf1546259c55240f1957203c2005c00b15962ae40e2800b03b6077456581c314f22a2454d800b03ba073c56581c3159a2ac45598aa3154a2a5c54381e314ed07164b18a8e83872ae4537895b14e1002e0f281c703ba2a2c0ed8a7d03b229b40ea8a5d03a607140e481cd03a2070c0058d991b2e27b2005c00b13f5070e0e18a0883a3074450941cd839a28820e4c1c9146107160e28a4083a7074c52741c783ba076c0e781d503ae2a7c5508a8f151229e453d8a7114d2295c52481e70396071c5148a2b144a28640738a1683cf28e451a85ea83cb07740ed81cf156a2adc5518aa503c22a6c5448a7b03c7299c52f895514c107865528aa312be2a3a0efc1df142a05f450b41df838e28620eeca7f03162a020edc1cf03b229aa0e7c1db03ba073c0e581c7147628f451a8a291456289450c80e5142d07760eb8a4a83b7075452c41d983b2075c0e98a4c83b3075452d41d79486000c52241d594a2060c52941d3838a073c51f41c58392071451741c9839a072450f41cd83a2073450841d183a2074c6cb8d9513d5074e00589f883a3070c50341cf838a072c51641c58392071450e41c9839a072450741cd839a073c6ca8d9313d1073e00589f6839b070c50241cb838a071c50d41c58392071450641c98392072c6c98d9113cd072e00589f48393070c50141c7838a282c0e381c91b1e36344f141c9801627c20e3c1c313fd07160e281c71b22363c4f241c7801627ca0e2ca010387244c4fe400b921e27ba004c0091356002a0d8c0091352002a0ccc009134e002a0cac009134a002a0c9c009133e002a003c0091312002a002c005128e001a0c6c005128a001a0c5c0051286001a001c0051282001a000c001127e000a0c2c001127a000a0c1c0011276000a0bec0011272000a0bdc915122224ca0b5c913121e24c20b2c911122a24ba0b1c90f122624b20b0c8f70015057e47a800a82bb235c005415b90e6002a0acc767000d055e3b2800682771d8c00341398ec2001a09bc75f000d04d63ae800682671d6c00341318eae001a097c731000504963978002823b1cac005411b8c9a001a08ac64b000d044e323800682231914003410f8c86001a086c595000d042e2c980068213163c00341078b1a001a082c58b000d040e2c480068203161400340fb8b06001a07cc557000d03de2aa800681eb154c00340f38aa2001a077c54f000d03b62a6800681d7152c00340e98a92001a073c5190005039628b800281c7001c28a800481bf001c289800481a3001c2888004819b001c28780048193001c28680048183001c28580048177000c2848000816f000c28380008163000c2828000815f000c2818000815b000c28080008157000c27f80008153002427e800a814f002427d800a814b002427c800a8147002427b800a814313c4004409789960022047c495001102262498008810f12440044085891a002203dc407001101e6202800880ef10040044075859a0012039c2cb000901c6164800480df0aa4000406d854e0002035c2a5000101a6150800080cf0a6c004406582c60012031c15f000901860ae800480bf056c002405d8272000202dc13700010166058800480af02bc0024051815a001201ec0ab000900ee0538004806f0294002403581460012019c0a1000900c60378000805f01ac000402d80ca0012015c05b000900a602b8004804f00bc000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x11fc5f4423f88ea2fda11dc28b047611fc5f3423b88ea2fd2118c23104de02f457d825c8463072459341df83be09ac12b824d15f1077e0e48b2483b308fc22481d90476077c11884788a2b14b402189168a27335c66a851319aa0f8466b451390a22492152c92b097a0a92288c92b09820a921ddccb5196e0d741dd4439924a206421c4437925212f41d4441f92361a7420f440382fa100a1c5c92911a623441c58436827b06140bb814f02790c3e0c1830e83db07b448d428d85060a321b3c92b06ce0a9a162c2c51255129635381b315a22b3c308860b091a048c48b42ad874225641cd419f922e174c4dc82ac833b246c0ce896b033d128649584a513361282059c18b0165143e252892a893b127449544a7894e24aa216c42d12510de61bc89248a1b000439b450b832a2362284c88b124d06660cc88f889d71ea449141b1836213aa283c5d1122d14162e789168a07174c48b45018fee249227fc7f31249026e04c809a8557000415544fd8fea249227dc799124113e63cb892089ef1eb449144f5830a04f21bdc37b12490df61be89248813064c20444f3831a193a070c0e1122d0bf617e892085f70bec490442f885e24a2278c437125110d621a8928886710cc49441a38346246a277c19d123506860d0891a89db06143114215842a247210bc21712390c7e18f8922860b0c1449043038606248217fc2ff1241139e446892689cb223c49344db8cfa246a26cc67f1235134e33c891a89732244493449f8f222482193c32712450c7618e892284a7221c493424f893e24aa120c253123d075e0c18560808b1bfc48f4009801213d2021c04500862484298891a817b093c05e8ad915b62b4456781c303ae02f456c8acf15a2182a0ebc917022e2ae455f8aa903ae07162da8a8e817b12e41208ab9038a090455c84d3097202f40eb8aab152208fc22481d90476077c23c82311446252c51244d384822ae425c8917154a2aa405e81d6838b2a8c55481c503ad02f605e8a8e8337066c48d41d392521314494815303a5133e5a986a116a9133600484d909e9132e40d8823126d11e623c8a368483090456143d187a2358a261c3d11ac112e61208ac483b307645314449889229ca258c793124112666a38d49090a24a224bc48108ee24d224acc71066631ca249cba50dce2e9a248ccb5102e32da247cba50dd62e9a246c6af037605ec002816a88ff2f8c1418be088632ecc5da8ba5174e2e644c38b90883b31c43dd8c728777207449b4301860224821d4c2c1086d0e96164841d02f50ade15b892a8687247c0b9825f04a50c8e293879085bb196c330816485071c7c48f8283123a1c92123c57f0be9090e24e892a847b0eec40b892483c315042a181dd8646248a0edc4311251074e24183da83a305f428d41cf8cd2198c0b24147828e0b7448d41cd8fb61f5c0b241c787520e9449a40f198e20d0c639400b839a11fc0e381d103aa2c040e98243047a002c0e781db03ba2b845678ae303c203c45478ad1159e297c53080db0b6e245a078ca6714f603c45478ad114e21772078ca8914ee2a1c54e8ab101e22b1a11ec23d152e091c0e18aac8487091c0e1824315622b240058ae288ff072459541cd967e2cf423f8b2d039a2cba23fc1d515fa099c13d825183922ca20eac25108fe090456481d504862aca23fcadf04822b0c55c8add15a225a4567424183aa2abc55681e103af072c54941d5839608f454c41cb848211fc24681d503ae11e40e5448d83b2299223fc44914e911e651a8543146511d65f7800717e1118e61480051855118661b87851871116e670832519c5116622c89271a82231c69f4459924211644938d3f1192350222cc91b1a7e11bc6a043d1924e357c1e88d5c88af35ec0d88d7c848b360c0048d84848708f454e82450892076c53c423d8486115c0ec823c88af112453b41d994be076448b808114c1072658f81c9123e19bc5904451983a24a41618c1a8427084c48e444994de02645384441959e2b44310861f02f510fe6358c7d18fe31c46398c65132a316a21ec9210eea214c2928790887705ec0c5816a88731d0c3fc441f8a521a0208fc11f02d5107639f8798880f15a43684405918222e2201c59b0a46146a200c76b117e22e21fecd25087a349a07cc68f021e03e40bd43fb924e22344e9888e87ef040c08585f687e31fbc492410f8d16043c347421986960d140b5414b923a052c10c435d996a32dc1a68825124908061ae820087df0f4449343ed894624aa1f4c923053e05ac02482e487b70b0421643d990ee21e40b243d58cf6246a1e9c92307ea012c18e417582ea197c48f43d191ce12c449543cf8bf204041e6c60502f50f2e230846512690f1e2eb8916844308840a2820a8787054410943c18ef21dfc0b243bf817e030c0b143bd8832105c0b143ad92460c9c19243ab8f8a1f2c0bd43a7924a1fd44e987f6820317e408085f487471fc449243959112249a10cc22104310e46410882702f50e2e160892286ff10dc4b8843086e31dbc0b2435b88f60d6a1b7c69313661a421b6c36706be167c1a843218642248a1b5cb5916dd0d865d28227174d0d6e160832886b31fe449243579a9e06546a843518ed221121a6ccb5075a32da1a4c34f09410d1e1a784a28683323c650433f99da064c67743359ad20cd219dc40b0939)) (q (ReplayFast.packedGroup 6 0x39c07285f48d3717ec07485f48d03181c30489368cff180c2ba85fe84532494114867d8ade0e8a33dc9b906b119e609d813509fd14de0bd8537079d19de49188d10a82073c2dc46758c0615d42fd44f9924213e427d852f0cde066a187c579061d19be463892689d7248c468854109d519b615e82aa87c319b442e83e1124119b642d89248c1f15fc175460d8c1e183449b463983be18e232fc6990c761a5210ec6990c76087232ecc8b0c3f327c656861e8cb70ce40b545f78d3205ea178c69b0d1d077e08280fb0bed072e5d286ef174d070e0e581c303bd0bbe17782f10335196614e804303b1194e63c8651989e3192327cb530d662d52326cd25113e349a0d7cb53035e2d52325ccb5077232da21ac92903b6263c21a46499a123462323cb530d5e2d52322cb7b1705061e0ea8b4916ba2d7c5a98b5508a2061c252829d03950e465d286f1174d043665a8391196d040e08180fb09f9041e086810709f9190e1ac810907450b8e49388750e8a22fc2f842df85c60b7c0b1464196a61a9c5aa463f98160c5460643e399aa0f8c66b461f8ad216342b88ccd0ae60a6430f46378dbe18da31cc3f709f9048e5688acf024604a40b546378dca24da313ccad197d189665f8ccc81d7033406080eb01f1188e60582b318191886088869281df134c07784d88c3f160468086150c3b342c30dcd1d1a5908f611e816a8c2b116c22482ed0986094419a82448c27194432a81648c032e0c5cc45f390de15fc2a085f48be30e5408984b88bdb17fc4df85f88bd7248445f85e98e8a178e24f80f309f5177e49584af049d1776492874511de0e8a2edc9210a56231424f45d9922e215c29585d7922e15bc38485068bab1e1c3c684b8856708a415989248ba72484233804105f9174610a896f042d173e096812b12690c3649584c1061917362ba86030c01172629281d08b83026404a85f48b771ce43a5850c8b7313ac27b813101f116de29381d0882b21fc4958415125116ce43a8243097a24a22d6c143029e13d2111c91d0446023410a45ab924a159c477858b924a1d142c545a3922e15ac30182c68273139409c8394874b0e9449040838106245a01fc03f0339166615f82aa8b2f016c24e430d861a24aa2cac4130822058a1bfc37f1251164e48d826d0286066a1f1c3e310b224922c8c7510a19163e2c7885107c224922c7c85512410bfe428884b109e248448b846700820bfa2c6ccbf19820d346548c931931162e492884b074516263e28333124114c649484c502a210b2296cd071a350a2e67e8cd90515146e65c8cc88a33325c6554517992e329a274cc75191108ee11d8c608993312c63044759896319a230c47508c112365d58bc089132eac5e3447f86962e5223ccb7f172911ce5bf8b9a84d309a45b741c983922d2a231cb33169511660e48b4488a32ccc5a2428584ae11fc63b42578476118c631423b88a208ec12b8285182511462288c4c8477116411d853117b1116622b852d1785115e21d851b175910ee1a58519172d0d2e1a5851717010d2e134847916e109a612a826916b509560e48255168d072612581c916690d161a587bd0f7e0d1421d43ff8d4e06cc24643d1921a1ae214bc90b0f9d0a5614b8294813f0ffc04f4267891211ca0e0c48903810276264809c80ab13a402a41cb8396099a0efc1cb157e077c22c8ad68497072c125845715810d5e1ab83d088b7116c1e845879a4634ca2c2cd211a65160e6918d308b033484698457d9a0634422b9cd031a1d15c6668829a8ad332cc6624561996233122afccb3198515766588cc28ab7323c6514559992232822abcc6d190115566378c808aa731bc641455184de315a0f2cbcd03c9153e5e781e48a9b2e8c5db454b97422eda2a4cba31771151e5bb8b8a8a8b2de45c6400b80162d9a13dc00b16c9099e55f824a8397099c0e58a9484cf2a4455542459aea0912128cd751af102f605e8b4e846302f45a6400b817a002c5a841d584622cda05ec54504a209ec13380bd03aa2bfa2a2c231167514f61188b38848b35dc12242ed9ad60bb21e8cd5b07a1130e6ac84c286af34f41ab445b9a760d5a224cd3708910a6e66f829a8533337414c433f99b60cfc22d8ce6867f0cfc679447f98be118e2288c4884df3064137426b982e09aa12ecc1504b91186608825688a30a142308463181e114460f446388c630b2230c461187507965ef81e4849b2f74126423f97b608fa23acbd704750a16298828508ea2f5423f8be488eb11d45f94531977e14b65d4851b972614665be851796da11e65ab8269968609560e48b3084972b540ef41c988b20724134825515ee2b4c12541c983922c8a22ccabd08af2a4455341d9944a076214eca2303b1091614e824508ae3602122c2451b110a7614e845908ae35fa22cc2451b0d0d5e1ab8d4d08b235121abc3571aa911262248d4b08b2350a224c3571aa50a6e14d845b19d50a6e19f8cf685330a6422d8ce885330cfc67a428b8516116c672428b867e33c2137c26f05161144613428b88c630d2137c461188509ae135826f08a23092137c463186509ae2308c4084bb09741358451184509ae2318c3084bb118461f425784ae09742288c2084bb118c617425788c230f20f2c1e504ae11fc5f6425788ea2fea126c29b049a11fc5f5424d88ea2fe211fc299047e) (q (ReplayFast.packedGroup 6 0x152648f89610481066647581988a0f15342a48ba5174e2e745c88987171d0ef626f83bd0939140e28181050a0d057e1ca815f09cd12861f788e309410f8e55c81c503850a6e14d83e284bb0a6c2b9423f847e0972118c23116c115f605e8b6287c71c7c2be426f8e3e3432135c26b07c609bc62c467b84d6315233cc26b18a50a6666782988cab034c3d44485869a249408686ad0d520eea13ac929090a2354491427184e2246c13a870d122d12661ec87ac8027004c3d540b7816e1e1a0c3c1c50932061a2d9c4150b6516c632a85b0819b032406645ad9252234449182c1090a10b20b3c1670b59166e3bb859a878714ec1e144438f7a08643df851287fb349469383fd088504ee3ab891e826b04d4492813b0cf619e23e0c4e307de236c1f6446388c2118a10dc21b12391eee3c1878102c9021e0438934881b103420781628f73102c49447b78e8a24823d9cccd05311ec62a0868a8f5f11b40d847ad82ca073c31e86bd0f3d1eae2ca866c8f5303540b144d39236148c269479f8c5a13b22cdc53b0b3518864938633072a142445081150c411e7634e8690843709fc10d4799818e032c0b145db8e8a176a29ec53d0ae51e5e6238c4e8f2b0954392836b035e2d023c9c033006e081a391ccbb067f1c8c665833e8f23225c693478f872632922e8c5d112391e360288059040d0b1e48b82c7135a0f1a2fbc69d0bed1e2e00f801d0246245c3054625995a189414c4789869e324a3c3c3d90e7a14323bfc923083a248228dcc71132a31ca145c51b05151dbe1c78ca48edb1f741a7892486e31dd41b8476b9256093c4cc850e8ed3248c43584f78a8213da271c4e31212247a3b3c86b0be91d9648d81a3129a06823b1c16d02e2058a01ec203007a08223b0c91d171e124c3afcb99175d045e48b8aa5022d1d76224861d8e3e187221fc43f0db519f633e892484db245c020826d01c10d561aa875b895e12a23acc6990c761a4a250c92b097e1282379c7df0fc20592247cba5174e123c379893688632ed42188b8f17311d5e120895c8643248c0ee898d06411d4e29f87518caa148c0e841cb83960e440bd4443888624d21e1c655080506e648e84c5078506d60da81b912691d3e1ee89348e9332fc6968ccd1a3a0a643a3c71f1a151d064c5837c8e7f1b04494843582a210d239dc56b02f51cde2228928873b051c12943158aca1cf40b242b3873a26341cd414d85660c544904083829a084a040c08101051cd648d84670e61000e360800302d51cce00183b502d51cc6020819a829f053c216472f904205ea032c929029213d403281da8e5b050c13682028bc7316c4918c7918f6107462384c888d72484020846b05f90bc627d85e305e11b9e4908745117e13ec2f582f1827605ea0ddc71705e106ce5a98b55036606ec0b5465d87ea02541cb43cd8c060f32031c19b00c613ba2fec5f9137a17f232cc15503b518562a085f8828305040a484f480eb01d40b544d3923618d446084d28b43245c2d082c6822f070c12581171571161e25783788a2706340bd4459924a19ec27f429d853a347c2c386e70c2909a624c8b41122e1964552845906d61b2c13443e1853a0f842898c7f191a31e432e461f853a0f84289861e8ae30a7430a453d87c215c2145c51307c20a2a19fc3e1067d118624c853c88af0f8c230425d87c609720ecc49903b2115c5e3426b87c609aa2a8c3e30aa108c624c823083ab12640ea41c983b212640e440bd893202f212bc49907c6076412b423b83b212641f1823a88ff12640ec847e887712640ec843a850b076424c83e3050a3222395c1d909321162394c1d90932115c5e047258932076413442558932076412a424b8932076412541c3893207640e1434b893207641a58b9a8a8f002c2a345458016151222dc29d08b50d5e14e835688930a74224457d8a2615f22b9c5130ae50a661f0829885370f84669829a8e47144c67f471f8a263402385c15109e90afe15f839682f305dc0bc81628e0f247c12089648b37166c33485c88dff05fc0c081628dfb0d845d946fb917622f449b40cd819a14d41e746f19236107c294869d0de11be6192886b10d2248c16083968def1dec49146f58a66102449a42c3858624a2378c9c507a91bb6638834518e519f6427867c8dd70a0c390821685b72e9411c8ba685af0b5c16d8162894724ac26084a28c172b443058ace8dd309f412046e79a5e345468c46e59a4a1b0469346df923e02e236ec1d909320954267836a87af163c1eb88448a670cb419789348a3f14cc28f81d08db731744918c7d18fe1b6624a8c65188a313a31fcc7918f6125462284c88c47111c494452f864a21ac18e427b8e7a0e52005c49904f614bc5a085150db2002a297c231001514560d78b2c8a2733e420a8cfa89332bcc0a38af4853b126449188d11a91076628981d90a2a0a72289c91b0a26076432c89170a5e0a72289c921053a011c0ec43e38c4618fc49043e199ae33541f0851307c624821f0c3e1122d1b660ea80bc83af16bc2bc81d68daf05cc366c47b08bd16de491886b0ced16c62d8853b0b6d1b2e2678b2e8d9324a416086c788f610b2362c82707e11b0e62e8c648d83227c44e817a8d7302642bf839a8d4305940e786a08d670c9443483a08d4316c429d81d0822f2b4408b8ace8d3f16bc2d8816481cf) (ReplayFast.packedGroup 6 0x4641d880b2889b23fc22646c78d8e24722f3c5e70bca1a3a276c63d09d9074648d865711820742153c35f054d224613c825904811136495844d089e22843ee889109392286495844f089a213c494847b097a248c121835f1119093648d869d0a520f520acc92711de1d0c0ac824c912312f449448819256247c3b584ab095a12bc1f7825f0482096c106820f10ca14440118079117e1d14421858b0fe2220243ecb4110f9223e0aa8212911b1dec445c86b1089194e62e89231242311c24a86528f3f198c31e879e91131a9c346487d8e5621f22c8c73d10ee1642443c73d0b21210e2b7884291030204105415982b212e2437c86f0d1521fe325816b076b32d41da8cb690fb0dac36581c48c7f31744918c5118ca18fa29bc6750a6d1cce65a8cb70c961ccc086487b8aca0c3a439c745074521c638680d88d8b15ac36246a78d4e1abc0bd402b828600aa11acba5046a2e9a437c15510cb050c27a486186be090a42fc0e901ea1a3a356c18b02f5041e09b810702f5096e48f825b04ee090211dc23b09d1142e356850a86db21ac1b647e58fba16d4422886a8a7f1dcc334853e8f8732d41d98cb68f7b1cf433e47958f7a05ea261c7d110ce211219ac8b70ab10c062618334810f27643ca407985fa0c0403c80868f2b213c3e8859f098f21a4422443f8f86131c21f429d898e09bc3f2829c838b2da40e2879483cb1f0c26381e490bb131c14e43e18f86131c1f04269838a2da413446dd96d2071436e461f898e187a2b8c4c70ae113a63e184e883b307145b481d88ab71f0c2ad43418f860d020e4c1c5039108ee0e28b69047511fe0e28b6908fd10ee0e28b6908751cae0e2872a8e5307145b487288e4b07145b4872484ab071412a41c3838a070a1b5cb6906d50d2e5b481c50695151e5b4854680172da40058b7717190bb626382ec866b131c19a485b8f86322a42ccb6916e921565b48b7290931f0c646484390ae1772142c86f09d5095e5b487c3038a095c274880b050920fe1b08b8e90771e740c586c081c301040704509800e24d21cec1470a12277c1ce483797622dec23c44ef88de13ba398c8bf124211bc4608731123520d62a08831820216e240bc059102d20be2a088d10d1d20ae244823e904305543454817864a21a41cc481190d61852004c3f3001105263a28774827f052409f84f49017316c28d8c5c898f24a46b284c71acd15165b48b750a8908e65cf8430846b08e411a816a8dfb24745c88b9d0df91626638858918e5050668c8cbb028120263a38d1c900f247c3cc48058cae1fda400c48d08ad1df648f87988ea7169c3be87528de7247c067450d82ca1bcc286424b838a2ae43058254822f071412581168ffb2e145cc87ec8ff7150443787b4868f13041a346c7812a1b1a3bbc67918d11dc63b8877702c91fe649388bf097108be14f822f0a6513fe49283f113ba13fa125c24b0c151dd6492884b06b116c63ba85b08fef276445c4315924a116418a83a68feb24a42ca82c1029d1fce2ca813c8fe3051c1ca45c982aa1e1a289c3b51042144a29fc53f0b4e172232ec2c1098a197210ccc71043231ca3d6c23f175e2f12221cc71088631ca2bec91f09c215220a0c33f1a11018e48d8063028200e40b1424d909e15bc3fd423f8afa08fa0f2c57d0a0e2e7c0f28bb30aa22f242ab824d068219e42ae8c690a7a31f42c08c8d0f5a15c222bc57d08ad1fbe2be824c8a9f15f42a7466f8afa079212bc57d04ad08ee2be823a850b15f414245138a2605aa237c66f08de248230ec929058210dc030842c8ab3248c43585b886a7247c130854882370d4c3ee8924806304e408d817a805f00bc018839680770e8401d8396887f313c63580bb0aa632342ac8c9d0aba32b429e8cbf0b021ecc30e8570817731ac21f40b1817602c42a087868f3f21e43cf47eb89223292322cbb30862124c32247e982121fac3f482f08f3b1cdc311816a8a7314e43ce46b596a61ad45aa47bf98e21efc63947ed86c22eba3f2cd051a11000e31180028be717cc39041b1895a06c23f1c7ed0fd60e52234c4690cde24823f0c8690fbd196e6388c7301e2196a3efc69f02ca1dd4422473b850617d22e9c5390d3a1a3a2c7c58f1096174a06cc73b1249015602a80d88fab00140bd40038e6e000a02fc91d04fe085c02f8212844b24a4112847b0f9f0184278473b8e760ad2386c92510221c32363c27f042508963638928843f089410f89348c5f19ac32b891f0a92097c48d43ab98e20eac63944f38c5e1b8434c84f28f97248c241804f063911be23789271182246a1e3c917078e26b42d147c791fe24aa2becbd304e22f4205ec57d017a1f145a440bd817a2d823e2cb5316aa25f45a047c3990e32141a987dd1249184607a817a881f184430b817a8057103c3854029805600a40d1469b8afe1a6a0edc011001a24a42ca84bf02a2076a3d6cc9d1a5a1eae6568d1d197e1ecc3a341af965e118c48d8b5d16be06bc5a084508f530a0c2a0868e838f0d3c0e3839e8f0f073c3454697923e0efa26cc6570d2d074648d86990c621362023c1d10b92011a38ac7150c0e17fa3abc07f04051c7e1a987d912491c363a18458880702bc20146a9923e03121e3c3c7122d183e3f28394878f15ac30183c68ae721bc307440385ba100a2a6cba5046a2e9a023c0471241)))) (q (q (ReplayFast.packedGroup 6 0x4dc5bd8b8f11062e0c69387490396123c075850a832715e40f38917154a2dec1df814310ca24043b281550842019c34586931a4a24d42a084a5032609a43b04161923a05840b8816d054616cc3fb4161923e138c493846d08de097c13a8241027a096c05088ff13b216d43fb84150b6612dc4808511004e030c0128917109e1f944228923064a0b0429982e082b305f429d886f0549001e48f84e3123624a43358007123a23fc0ac891b125224843358007123a04f447f8d5709c6247c12f85b5048209f45a08cc704b60d842a483e3035e21540508ab9116a12f4682846d177a311c5978d350c16213c44688451246317419282c1092a00bc14a82d50186009455182e1038a0cb42998b8507fa12ac68a834711bd056648b80bf018616544808510800f247c48d825f09c619ac12080a1124224a404e8c47177a2cbc0ea80bd0a8a216448d891f04be138c335854907c606bc42a8b890a0e19bc2a8824101422ae449484bd124234142368ca51a6a331c47f8d57034a2d0422881591236247c12f84e30cd615241f18b2f1252248412088ff034a2d0422886630cd2355c2da88fd11f6331c6238bbd03aa02f42a28859035e21545c485070cde15440508ab9116a22c425e8d05124e11b4042846f194a34d4305884f111a21144918c5d064a218c1608495005e155c46d82430a1e0d241b183ef0956324c18a83410066051c0a1819103fa07bc1fd81390fc60a3c16583bf16a62dec5d28161038e0094551857d170610ec1708571047212242998bcb047e001c3f7867b189e24dc6348c65112e34542894159922e2a9405f80c30b2a0a941a4814310ca04fc4808c930eca10840da8b8f1a2a34945ce864517921fbc33c843f047e2f142b8836b0612071204ec13d011200de491848307d60272019c02f048215243b28067126a0ecc1cc8211106e0a4414981c1013e026c00b801d031600dc01981bf0416056435348db92460b0420884bd1236247c12f802f1242248c24a8c5d1aae311c5de8b2f03aa02f42a288590a920f8c0d788551712141c33785511572106c20985951a4a0efc1658d15004a2a8c46c82e1038a0cc45c282350e9207945c78c93069e0c320d2c5b51236120c0d2892311b622340a1884f122e02fc061859505491e76692879d1a4d23e61c28cb4857f12f40b182a3057d1c1e469847f0919121e5ae885485f70bec17e42958b2a2404147413d923e0d7c06980d50b2a240416b4089923e13841af891d1236097c13a87070142034c06a85950112247c48d825f0e0e028424183190139022616b8143027a022441b8295090d0b5e069865505ae16622becaa3122e2cbc48d836b038a1904220428f859623e2048c3650121022e04583b90731027648f84bd0582246c12f835f09c20b44383857d072e00ec108802f01aa026c47c809d02860a3c41b490182861c2a1a4c4af0691159e1ff8b54840b12640ebc56703ad071e2408477058209dc1068211038e0e641d382050766125a47cc2a30026058a47bcc7910b523d60c6840e861312945aa42fb86120bea479cbaf11e51d3e228836a8d9f010c020849e8bbb249c3a2884b0bba23bc36787e30ee91a6649085330e9e1a620ebc6bf03ad079e35f81e6836b32d465b887f076e0ecc0da409181220e5a479cc65178a08fc627420589560edc1d380810ade08144b5820691e30dac5c248eb86d611e2289cd2507c113a665a8cb70c96144a221c4c9088613a2473cc5118c9144e4138512904315ac41383a6842b208410a48e19952068663c885b19310226042808903410ce6638833918e5237e64981e490e7238c43948dd8c06040c2ff48db9236097c0b4876491b3248c15c832b05c1235e11a800503951d8659781d5017a151442c8117035e21545c485070cde2e1411c8bc90fde09ac62e8ca5123a2e3c3b08479178a235c11f84570cf6314431f8c690176216c2a988490682187a46bcb2f091a1ca42478b530d622d52469cb5316aa06cc0c586a6906f1524120876500ce0a32245c4c11a0a0c346498c471242355c652892318ba12542ab8c69068231f41f0884918ca122c6278017003608fc0d98bc506d61ff20f2cb2f03aa02f442c8117035e21545c4823917921fbc33c8c690a8a141c33785510aae0d04652891b03ca0f8432583b518ca06cc627834b0f591d266528b9d0c8a2f243f7867917322ebc2aa8c69178a31f411f8849189e156c63283e08917355c652848a8ae32e143b0448b87da3414257861f1926216c64e8653195a08fc2b48bc50a7a234c2c0887f0e9215c214ac29509151d865c78761173220da46acbc5047d234e00e80210a9a06cc5d788c986d62e145cc4075874200ec03a405f812a017a451caa3122e2ae4305847e8d331a6449040538a86014a25ac4b509560fb2418c03b053d1a66182894d0605186e2c087470c3615c22bec91f04be15f226dc41508a710044934353920a0d4a227cd251076349a1d8c6990c62136a1a9c4530762245c1a9891b125211ec48f858f1246228a1a9c92908fa195c23d89230ef60ec448b8455089e09d4435891f12460d4c13082410a820a0c2da8830836309cc1f281b0918f249c3a288bf11de0e52457c495188912de25b88a98956143a451c0c50b6a2232449c6331125228626484e8889b1af435f8164876311342da41198116) (ReplayFast.packedGroup 6 0x246c494800704ea02c4495891f123a1314011835f09c202241214023923619ac495891d123e097c69a8cc710961dcc27188b1114e027412085b50142249c44688450e8a248c19284770046104420980370d2e182c48b4037923a0d8459781d5017a15145c8854b177a19bc42c83e3035e21545c486fd17921fbc13584c512460b0448d891f04be00bc62e82411a0a03ac55c8d5712563294213841b0822104c2ca82231a4a345434b8027004a2a8c0e287fd178a08fc33d8c690aa61b6c424855b0c3e216c01b863f189e115c622848d11b206cc451402392460b04495891b04be1314121876b120212dc1f784ad05461fc401140b19256247c12f84c50ee6138c49388bf117210542d983490ed60d941b183ef0ec6162c1208901050609f41df8159122e026e2b283d8807f15c41b08bae80672414003891b04ea247c01f80330cd605c40b6809b124d027e31e80b0813722fc04d88750fed026e45f892b054616cc3fb4051996a32dc1d983b7126900de6528b2f1236317431f8c6508ae0f842c480f1067208d43834033924e1f1c494803f00a2001c019803511c6247c062891710ae1d1445f84bd06aa0d7c01b887308b20b8c2b287e90ee21e140c285990ca900d649584bd10c100ce3a288bf1236247c12f8cc710961dcc3e385b5097a23fc42285490482355c121850f069223ec47e83251572028407583631a0a0fbc25684ab0b16052444688631246120c23b803302861fc41528697116205f448b8aa302c100ce49182c10f8e0d9448d891f04be09042a484bd0ee6212c3a288bf00460a8c48080350ee61d1445f85650b360f641ca87f90066044c3f44035922e1b3c0cd81a300ce24d414683b305220a4c1cc8267013e11c404d83dd006a1bd2011c9230046009c01280c30336068c170891700ce0bdc27c833d12690146494805101121f1a075c1ad1681022648f841308221952028c03f000e24a449387731096331c68a841b1a4a108c21284151236247c12f8bbd165e34d445f87c7013a23fc47d88fd0826104455c83e31aae090434b8d05035e16d4050891715462154422888d0c160c94431892318ba0714017848308ee2e142ca8b41004e009417080eb069e126c64985dd16f61d841b0820d042208241038399028a014432d829f011103ae48f87c711fe1d1445f87731096246c12f83ed096a1f0425784ad02920e543f886430ff200cc08986e6811331140f2403f89c61f1a003c9051252246c48f800702e205b401f88ff1256138c15284270b2a0aa4124403f9252247c48d800702e223fc495816d09c60a9425e803f0822247c3cc403f81a6246c48f800702d223fc49584e3125212f40b8816d05460fb42578c93054a345420d8d251a0a165449382750cd6022445d8d5711fa23ec4ec8b41177a2cbc55c818710aa02fc6638c4712422cbc48d8d35122e2a8c427859f0c16223442281c5124631744318b85092a00fa044c7c70fee138c15185b280f32f243f74063905a18e201fc48f03c900de48d891f04be04f41208089014200da003c0071236247c12f8bbd188e24844948b2f03aa02f442c88ff125612f4271809d04822ae41f180a1035e21545c480d3034a064c6238bbd165e075405e854510b2246c48f825f11fe24ac04e83e3035e21545c485070cde1544271824101420a0c2da8ab91252001c49384bd1aae23f447d89d91242329413a8d35198e06945a0803f1242247c495891b04be09040d28b41198e16d469a8413082234141df89170c16213c4468845064a236a01fc2430a1e0d241b283631a0a0fbc2568c9300c603ac48b8aa30c16213c0e2888d108a2e144918c5d064a218c11c84951792155c3f783410cf231a463e8849193a32b42b4853d007e248448f88ff1256138c25e824306c603ac48b89d91162229c3348663125612f448f850f095612b41f7824306ca0d24490891b04be09040d280a10b6a249c427888d108a0c544918325058211dc0198143054a0b2c01c807900ce067201fc15902c2229401f8cbf0f661d1c42e8d09067e32ec6548c9910b6194c11f8bc50ae22404165888083272d0448e8b910dfa114412d8bc90fde19e40c98361123e24ac25e80d3198e311c5de8b2f03aa02f42a288591712141c33785510b6a355c490891b1a6a106c20984111a4a0efc6828d15122e2a8c305884f038a22345c2892318ba122c24a878903c9064e121850f096e240415184ad0072009c03c40d392560f1406980d50b2a090a01fc91b036a00fc43f41619246182c597891b038a213c64984bd177a247c13a8d350fee0f6468a85790aca079c0e383a316f61d844418d2681d7246c0208593077d001e00388ff125502762718548810b035410082d6800f246c490892708de247c494827509c6001c0b0800709c6246c493846f123e09d4042817102da0a8c2d987f6810b247c271891b04be24844948241014202746238bbd165e075405e854510b2246c48f825f09c615241f181af10aa2e24283866f0aa2090405082831572001c49484bd12423414493846d010a11bc13a8d35198e23fc4ec88fb11fa16d43fb8d57034a10542d98b410a1e0d2468a836307de12ac649815907b2064c23782750fee331c14184bd12423414493846d177a247c6238d35109e2234422892318ba0c9443184950aca21ec35f81c70746)) (q (ReplayFast.packedGroup 6 0x1b8c20342698cf209a207ac59d01e9108e08b8422885731f41ee422f9002124c1174425845e11fc2124429883a311a212c4931001108e2318486881f1edc24f44098e8a1e6a1f2c39107930b6c24443c592421d1442b8921117e22e424f852507b10ede20a8452841b32dc1db820c875f0304086436989b612721aac92318ba125401943538a821d9a189c84f04a10c2e2da80b90be50c262a0810085e3190c1788358853332ec14c42f5869e177a0c9c67b18d105be0c983aa805705bc015422b8b6a08aa16fc62d07290aae48f817312c2099a128c59f1115093e1f788e30ed509162da822b90d62112009c353002507fe128824481ab0d3c1854013920a004a05dcad1081e2b3a01bc6a30d4a24da009c0bb000e247c18480c51236004c48e84e3000e24a405d8309122e215c48f84bf0e8a22fc13a8773006e022448084a106aa07fc32a83a3093a00042b281cf05e900de48f866b02da22e417a81ff082a0ada009c013062600da009c313017624a400384e30026246a042c9a1049d004e48b891f0e8a22fc13a88ff10820da400980d50112021206ac8bf04ea15142cd8923131e0b441d780890456108c27c4013887a004c491854512e205a41e283c901a6022421482ab0849004e48f8275131e004c335816d075e1fdc16f818307b1004e48f8089045603541e4842b00250ebe48f866b02da1fdc0ff841507b20aac0c1876286d3247c06743138176001c184c28f0b6901ee03d8934853b21dc184428583861142134cc69048331f41d941ff923e0da432a41b586be12da042c167123e021205dc9290176138c47f8905087e00d205dc9290a2202ec482891f082610441df40bb800e138c4948511017607fc49188671236241448f826511fe276412089d904ea1514482891f1236059c06181b48483247415b82850a820d941b1880d0ec609042da873a840b247c0b486e883ff241448f80b8833b12b41f287ae8177241421f89290a220c4c00389d9125209a405d857f120a2484043886908ee120448d8511033a247c47f84e309661c8405f85b501860f5c2fd85f50b9e14ec136820503fe000428781630ec60a72189c91d1236241448f8471120a247c06181b4853b10ac4324269920a144448f80b8836f021c55240bb965e0754494848316822d244908495120a11dc240891b0a2206745de891f11fe331c6238007092234d427180bd00162dec5c3843f0a0e12cc17685090a262ae404381c3154a09a4228839d170600fc5cf84310762235433c8c4f0aaa02ec1ee854f1252241428885130906276413a80070a8a24a4241891b09c6241428888ff087e12cc2898721000e15fc6238bbd165e075405e800b16f62e1c28382ed124212545a08b491572070c228839d17062e7c218819d090211dc284808704d200fc1d886790aaa235462780bb07ba2a9443489d9198e124469a8c5d18ca23dc1de855f0b6a0f5c2fd829d0b9e044c136822f00fa06dc0d986990a66125c18983af0811153e48e8b91097e0adc238836108f2143c400899708ea324c47b83b30abe02fc165829d0d3206dc12b45458b2217cc04f869e8a27247c05c4511800e245c043429d9aae326c6578cbf0f660a6c14e833f1976146464984bd069e1272103c4af00fe081a285c80108e9142656885cf159d12ce25988a889f310ac21244b7897a127225ac5410e4215ca252c16904cd122e622848a807f2dec5c18473007d12366578cbe836f2d4c0db8b54891711d447b8209083a3174264422f96f610ec400883f052508b6117822d0a65036606880c101b112262b38b5288e305b448040039a4a000c693445796a61a9c5aa443f92521044209891f0caa24a42088413000e247c0438917077d109e29a868e884b247c432865488470da4336441b802200343fa440380221fca135c54f04d50f8e337826a87c3153c2a842ed8cde1542128c2ed04a10f76424855a877b212464f43b390923272118c23110b102f605e885887632f2c3f7439d96be2152069c96501a50db6429836c86930ef449543478f761a8219ec4b5125503d607a891e86730ec448d43098fa6221a142c28512450bde1a3892a85c702ac20140b7815e02da170c27d0f510b5e138870e83af1f6c0eb42ad8d7a1e7a154c84312490a561ce8926830f061c2b84013923e219400986548457247c0694013878a004a0b0c22b08ad011638c804482472b44567816102450a4e3948456847f2ebc4154187830e1ff20ecc1d9047d03d635d80f48523249c45f874507290a3e425886904210a362d285a702c9099e48f825f0481096e1b58472845711fc1b0848c84232764422420d8f8614241dd41af835e2152104cc7b10b5061e0c38bae84030b0c11541ef82c61c2a0f3c2c110610796491886b09d5027e390809e83970ab41d086b9064a0baa0e3c0990df107065688acf11ea048a0dfc639105a04020dac4e311fe0a92048c3f5012106963c1878109310676490804107ca11b417d40f58e0201164e7804481d303d4074868c8327063432d418789262e42096c12d08ad0586002840e82b3068c0a38394828b1fb448e413d84de3472096c8eb0919044e62389211246317424a88a081e331c463987bf0f2902c648f83be8143216c28d85e2806f247c062403398ca23da003c90511fe001a011cad1025a2b3a003c033123a) (q (ReplayFast.packedGroup 6 0x18e20d7c69903aa02f45de82ed0d4206bc0e18ab90dbd1a6648286988d43002c5c485068d331a8423080bd00162cb41328b2f177a0bb434c85071712148448382048d43070c55c80b881eb247c38d80f48d332e3c48e800b0a96141c2498b7b170d08be21d822e852701fc257872c845f08bc14946838fb20d9a337c6ff02750f6e25e83da8cdb0d84400435596a62d5400d86af089d02861aa80a111ed18a62f882f089af1db438f892a8993059431484d6895312bc271840b0951082647b820910161322157c2af1249199e00d86b511ad16be2d7857906a500a648d825f02da050c014424790d2091a1a8c86b06a117e620584df0bf1174e0aa83718f720dc227cc9170c0e1c1427c45398ba6272429c41f184ea150c3d381f0844f1bbc113891c8ca732d440e8cb68bf30d3c2fc4645923623040f1463f98ba248c2a98557115e19e22e6c64b076a0fa2157c3df055d07c649183eb03e11626390854110d6173215cc2c30572079637b81e48263248c3bd81308a432d0426784e68963151403c403180620fea08ac11502221a42166c3ed13460b3216cc2d90b110de61bc8478842f1484258408d923a023440b8216833f213c0cf40279256003c2098026801f0054007892b08220a92013c32502c621ac012c0270049155607180d10d4d059e20981668aa7154c2aa880b18d1114608b84508ba3248c2a0872110d61dec2e685b8855324940e682a88b4b07340094145828a2352098c92303ca2344098876889cf2d2424344dd89ce249a119c917109e1694119405f80be2472171c78305c50a9e26e82a68b831c5c18342158ba208520e5c3a10736072c19285c1123918f613b82811269106e49484830835140e468875307b21662057c0af0e420d1c43485028a1b1d3439c850c8987213c2614639973a2eca30fc895113224da1eac8c307a91876494892b097a138c06a406f8e2e1c9c49b402f92460b0425e802f00dd13ce31d84f28067248c62d841d0065091e390824680df104c2ca806f004b009418e461996a62d5435586b1126d17ce46887b0899b1ad4266437b924a0d3c257837a823724ac0da85f3097a249424e884f02360842308c91d09821b1a2fdc3f3126917e625e875a823f047c49545f3925612f419b4395829a0e5217ac2f512551766153892a8b8b1cfc14a446f88de119c3fb45bd8b8a16f41d345a1925612fc19b45918bee1a0a15dc29f05760772158c32b05610abe492807f095e0aba293c8cb11761fda273c4b9138e139a282c46f05f901be037802702c513e62b785a089db231412940f7820217e407b817a89af184c27642b185620c0a1f8c3f703be0fc21acc64306b2207c0bd4437925211ec20584368677164448d42ab923e137c155411f897a0cea03dc9170bb21c242b789c309f101ce2938504805b00b4039811f00f5133632786ad036502a6482891e8013135c00440a78152029c24b800880f7023c03d43f987f21332207c9211096103a2f4c9270c6a230409c45e38b561bb2281c57f01cd0a763bc829c810b24ac04283ec81bb2a9406e8aa28813215c29588c50811067e0cf85030c21177e495840b09ba00d22eec929058214c21bcc11706f1071636e81c512351676160859c8bb7037c06880ba8b9f0d841c8891c846308c45a980bd03aa2cbc596897b16a9035e2da80d686470c8c492403f8e4a00fa268c8d1100912de2688922876f12dc495427388160eda0cec2730339035606a892a89670354495443f896624aa0dac1b5125508ae062822a81b3037c06c414982922492201c4130e150cde4958337093900360068402847b08f465a41af887e06ba27bc4f71245006e00d8017036516ae010801d036516762628398834f05540d386908b33195c20245918082164a245c48b12410abe157892483cf248c0f382c1064d15ce47488ed126d0de643e85728107247413e8082847b32dc325823c855f0abc1bc40f581ea247a027c9230906013c2a887ca8b131e141698251124515f60b98667123d15ce5a0891b165a133c3a745718f9e10b22b4c261095e1d5a21ac929097e10d22b3c0af015602b43f0422592520b04112403f807e235219fccbd067d156e26584fe8aa3264c18f431b92421d1449088bf0635153e48f83be81c3213c428884b01c224821bdc9250e820dea2a2cb830dfa2e7c32240e1922e099407041fb8a8615040fd434b8e42167c2a08766830f0b0401d403f822e11845a48487170a0d2c0c3803e841b083465a429397220a4a1b5c4150521076649287db0b5506ce0d984cf123500fe08b84611692121c228836b007e2dec21d81d9107e20aa28fc4670dad144e3b880b702c914462a681228a0b2484462840e89f3245c42b852b0a090f5629583d481df249c07783fa89a30cac27c433186821572119c565058d06c626881b0845b0cac1988233045913e615c832686470c8c17844db95a2186456744bb8bd22482093c92110ae176c49040ef81de20ea090c121024e05aa11bc33f11c232ea119c237046605aa25bc40b0965128649484bd0c39127e3c88d248707147c0b24371925212f43644323924227743ed81cd06e20c8a1c0c38107060c72004c4bb0011054e48e84bf02a6084a23fc84b06e22112229cb830ebe23520d8c465036110fe23184cf090d106e49484bd083510c65d783b0880f) (ReplayFast.packedGroup 6 0x3c209865484d3213c25187dd04a100ce1348c4518b61ddc6528923124210740198c4f077a0d7464c8d251a4e19343d98ca90c461ccc3a346dd8042038c46943b188621b741d8433f877600dc466868e844f329464c8ca90e460cfc32583b50a2e06cc11346c792362cb426786c681d303a40bd457d96f6189c2838cb5196e192c6548827091215f464c46cb8eb632622bec12d014114e646886570a7111062b2872484af311c62d89231682095a06fc91d06c22e445bd8aa3122e04b4400864108f215f406f84408bc72dec1aa86e511d6173c40043e591fe24a44958925095e0d3c271808484af095c32085e284b70f943af825b0d960712113cc5b1246089c12b4765924620d23b0cd150b091d7e38783e488871c8c19f864b0886145a1f2cb8f173224743d683e50dc51c1e230870680b7016c47f892a8ebb0434313475b814200ca3abc44f0aa11d3e20d82a48e8f202439cc55f0e4614f468485851a3234bc39c473f9a6a1cfa3a0c86b0b3e14da34dc8690d35145600b84e90aa108de00b8236851f349c2a8405b91fe241448f84e31252003c25e8697001a016c0fe850e832b1f44147405180a206541dd44498a2a045a1abc11f06ae0e0e69a844885bb1eec16e838284f7249c43b827a8cf73414324435786ae1d021c1c69f07050ef60c98c4f077a319429e88f70b020d7433d470b88561c2c20e87968a2b1454273473988b61ce23a0c30103fd1576654874d034107260e18515039115462ae86270a7a154239fc45b1a5a1ce639c81fe8cf7116c3d9867b03fd1ce622483008cf71d7418045979a12165a214cc5b1246155c2148678873b2d241ce426f84de347a2c1c7470b05165e3a38d1e8ac332bc660454b995a1582283ccad1981002e005854a88e711cc28345878016141a22dcd5708b50d5e6ab83568603355c180452f8b2e24aa057c67b124d02b6435852e8157161c49240a5815602b405740a3814a028a377c905123d071623181c4890f1ce41a24463822e118a1eac3d5123507260e484868d6b0d042af403392423114019467b8e8622741294653916618a2306c147080507a624f83ab03d21832134cc451242248c62d841d04d1133626688008067313c01944479a4a349c32684470245193e490892703b224943a288ef109622fc1ec82df0c51186e30f83cc8b1b193c35a861a86bb32942c6835d19590ef665285610aba32b41a68c930ded0d7633d86ef077900de1ae8653006d13be24f83ab126d04fe209813e838307040b0448584ca1cc201bc03709090d1662d892303261d02182c345060908ee5cc84630e7e23c20acc4ef02b102866288c650141089e214823a8383038c01081c084332e9c1138ba48043008400f82188e9b030406480f081c7037c07180f0802f005c00c82188e9308bc4734741848210a437b44fb89f6248230dc7d5036518366928d27093e1b9444d860c8aa31ecc6ab861a8a5f248c19285510a5d1cfe2d581228b2f165c00641918322100a12dc25b0e1d08261048c988db72d2436d471997221c6448e473b8d7a124c21846bd91e21af239cc1930db11bde62786f68e3323c438c472d91e2096a37bc6af0ded0b7e49388ef0fb607341ec82de894f24ac25e840b094d013e49182c107ea013a394c90517791c9e49484bd0b2a13c22f1c4791002311c49088a10bc6095a392c13711ba05ea096c91d17220d84096471f86b20bca36cc2410db20eca38dc36108a51c665cc870f86c21eb2356cb7b0dc5122e050848a8b0f01fc2c3465b8c722dec2a244ed989e1ab21cfc4ed124d0e661cc8999073d11d6628847488671f743ec849c885f24a421789a108650ac615889208afb11e4475878b091105d60ba857d12350eae692889b1a4d061e25e818681e30eac0788921092a248a10cc65b04321dfa385c42b0dde0f72383c1170a422cba07ec0fd06391c16267828511d51ae65a086b8899b133447546f784820ecc377c80b18c91bb616585950bb9058e06181628653012419443a592460cb41f3832685931f6426b811e842f248416482170749045e08b8487073a1f142284405893a249c20a84048dd30fbc47283ec842b1bac10a46e7900206cc47546e384b61eb435286dd86c21afa36dc4870a2a070a039c07312411b5e1f78148812312f4160809089530d3c25446cf80f218fa254c4bf09511b1e22888ea89f71d1442584fa8d7f2e3c47546bd923a2e441b08b990861070e0e18487073a1f14142429191de0f6414846b9835e2d241ce8521165e0a12211c91b165a133c211454788c623c42678b2e8963151c25846a188e6162428386fd0d4107260d781c8876731fc1d943bd98fe0ef21eecc7f07b919ee63e83bc8aa719ec2a946af8cf631aa33cc6790aa51ab633c8c6a87632ec41d846a597622352118c231170d17461188b88801708c400540bd817a2e1a2c4c0bd171111ce05e800a838b07142394479838a11e2231c1c51709045e08b846288c3045c23041c38386118a286c50d02c913262cf85d0814f113426440a38146029a1acc3591249091632a824487b70f6c49443f98b3e162210dc91d012a086a153c2a712550a2614483f8859b0b3449545ed8a6a17b2351c92311a21da2258c50709611a8603c83e2896312c41f1469991a210020d7c1c308c102a60548905035d18e648e8b8f0926))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6206fc25f0ec60272067c905123d0116271824c801b245c492884f123615bc3848635012a113436886e1020e14a4378826f0c2500164938917049a24940228905123e138c006865711a209fc29c88c11252049c25e877b0ea623fc00780cf0fba0d940028917124a213c32b891f082a21e41ec824f062a1594119810b026e0e8c2fb817b110a1d64322828304890016268840b05561bfc1db876b068602740e8825903f207ac0fb803307ea10dc2e9847b09420b4c144845f04ae0f2c1ad81190a8601240b5869101de001433885b501bd033e08f8404801b241448f824d125212f427188ff001e033c1b28179013a032c3cc8595001a07d43b540cf801e247c2978798808b0114067890511fe246c48f825f049a24a4271809d001e05a43b18091006505c620583c4819f249448b8905123e033a022c24d09c6011204ac92511de1f5c3de40459252093425e891b04fe011412f89050a9205b40b882a311fe090c2ca80c6808b245c48f86bb0e0216a40224059924a213c27f81830e5d012e04a892300960fd402c859c84ff0934271891d120a247c13f8929012a06e447f800f100d012e491865d01220fd414f804b0545033e06785b50ef6130a0f6c709109e07b2147c883051d093647f892a83db24942b781ed049a0ad2200c4870dee317434c8c46877b246c38483bc86530b04045829f065205aa1f2c5230bad07260e48706878b0b4c28f43bd8cc2134a1dac809021a18921b6c64b0e450d36652834d0c4d0d5e55189171572182c23c4127824e23fc495411788c2045c2c48463047201e437b82410dba00fa0a2cb9115462ae4231814485d3118c5cc42cf8b361262093c8ff1252049c27183e4824f276448b81271242214c49389250c9e149418d414597320512137c9170ac60ba2125c5950b41049e271812683071b144924127920a049a0b7c3bd0e9a324c4928ca5077a1bdc28a412791fe049c49480890069049e48b8357124223fc49483e519262a8c2308b7b04de31145de82ed017a249c3b98925024e2cbc08b854500f219e41a088bf0e8a0ed469a8cc7097a34142008ab90496182c2cf819506ba071437b841d082a060c32685f107de02141b68d1502dd060e48b892706ae248442988ff12520f9448f8bbd154611845bd80bd0ee624940938b2f022e151403c8c451926100455c860b04960d7437b8c4f0b3e06546528d05001e09bc1768679068217ac1da8d35198e043431387b3059e1d8c3358183078a3454468855110123174227873918ca0b92167ccc7177a2a8c2308b7b017a245c49389210ee60d5c42988ff12520f944928127165e045c2a28079188a324c2008ab90c16092c1ae86f70b3e065465285eb021a189c3d98c4f1a0a09bc176867906820ed469a8267050634542a888091a4a349c372844f0e7222740c580171952326416788f70e821b0a20ec921117e24943a2843d0ee6214c12784330c52026c2c54401925223fc00784bd123e248449388bf122e0d5c42983e5124a1d1421e877304be15240b487630066060c048836507b21f443e0862887cb12bc1a78084876b24843b9891710a6249c45f88ff1252102c17a89250e8a0b24127865286bb2cbc2318b7b04b50d5e27189271242246c48b852b06ae249442b831a86af24a447f84af069e02121a1c2710e061522167c91d06c22e445bd825508f2142c1a142bd9122247a111c91d098a088a12bc25904ad077649182bd059e077215dc923057605aa1a2cb7b165a045c5c1891b038a09543d682db16f61b8c3d685cf0b190d0e5bd88f7091600840d9812c82df3294622892118ba248c2a88cb5196e192c050882702de1eb41de42e59952005c0d0428b894a247a025c2cb009509be05e847284d3150c34a404b80960b92131c577062d095e131853284a32d0436342458ec6099a050c34d01422492113cb7b0c960ed405086e6833f128c17b84d70626249206fc19f122d028610c854d0e6500ce47f892b09c6241447f83e51246245c01980a1096a247449480871256247c25f80d2814300cc48283e5122e1bcc043403387ca245c050884f0066248c468877b013e132412886690399028648288ff125624a40448034806723fc495891d09820354019891b122e248c1f2892706ba1d4c42788d10ef6028406f840b1251037e48e836704a1028648d8657122e213c2cc8405082a0f6443c87dd049e15941198315074604dc08588850bee1912019c3e5122e0d74427891d11fe24ac482891f12461dec20e80330556105c20c83430b3e091443582830a821f5c3ed85d88067245c49188ff120a24741ae83e5109e1dec20e8415198e247c49584c101aa324c62d8aa308c22dec05e87070a8a2ef403c8b8317222e641b087ad032612c4214870b124e341469a803316822a8c493892306ba1dec468891711fe241448e83e5109e107420a8599165e11446528c5b08c22dec05e87070a8a2ef403c8b8317222e641b087ad032612c4214870b1256130406a8c93068a152c6828cc70a7a15f43d98929001e104c3be82691572126c305831310d6167c06f88fb11fa1f5c3ed80a1039e089c29384010eca342412b871704de145c1dd876105160d5c2968d2e8067248401986990a7e344c331800f0826073412245d9820219da20ec36704a10d7647f89051256247448f85d91252) (ReplayFast.packedGroup 6 0x2e3c1028b408077245c1268005124a24a425e80190582213c5978721025e16cc1218d05010a0fbc01d8493055a15bc04a890503ae05941a382cf039e2ef40be853b0a3a311c29385950cfe072c06680990df217f427c88fb11fa18242e186810c6e209427f874302f618cc30f86d10da60662066caa308c2245c002860b157207242c480d900f211cc1f086790e4214ec33f851d0dca24a412684bd194a324c492812f024e006424a8d150696039c38a8c5d10da1be40498777171e23ec120810b05d20eec0d4403b825e24a448b824d000a249425e8019035a02141f78d050b66213c6638aa308c2182c55c81c90b122cbc06c8255123632943908c93024e12542398d1516f600ec04c85790aea1be407a80cd042209ac37287d7039e07d42938aa308c2245c002860b157207242c48b2f01b211cc1358cc704aa329468a890510221a645de8607188e23ec47e808b077619e420081aa83eb317431f8905177a022c20080ef0a7a06342c081a1023219440ff8c47060222fc3a2816b0be20ed201dcaa3165e245c002860b15722dec0978929049a249425e8019058206b46828243109e331c23081c90b12036412a8ca51926049c24a8d150696317401d824d025e16cc41981ad124a1f6c3eb81cf0a4e001448b834b18ba2dec0978d05198e2a8c230860b157207242c48b2f01b2095448d8ca50e42324c2398d15019a0c5c33a86e50c0e03d4135863f120a2ef4045848701de14f42c0811903fe0c040b588fb03e900ee10883250d6600ec4828bbd00f2022c258863f090e03bc29e81f700922d04241802e80b324940bd874300b106ae19881aa83ef2084492404988c207242c48b2f01b201e4243891b091201240c641f591fa20241dd8624835714f40d541eb920a247a0d6c929049a04bc01a841308221954482891e83531ddc120862704ba160408c81ff060205ac4048299195224140d08bbd11e504de2c2873e811f04dc12086270f660a6c47381a119521c8c09e85850232023c0ff4031922e167c126841b12520b042418127054a00c408d412f89c6093207ac255038a0ec41e48430811f0c0433d816e809b241448f40498e920682023cb7b00920d12018c04d0159006602380191252093401884af069e129a023c4e3049900664928929049a00c42058923122e006449485df00610066435859f109e006410884d7097a090a00cc24d09be0062018c24d125212f401884e301a900c64938917011e24942b7824d11de00c44928917011e03d412689051252248c25e854111a21c84093825f008e245c04780f5049a24a425e835f09c21274044404790d6167c0eb83f90ef6213c04a88450b6e140c2718499039e135c0b485b307da011c23781fd033500c648d83bd0cae18d4460870909c6107c13d8499089a0c3c20386d10fba16cc018408f811e24a412684bd09c60352047c927006624a41268917000a248c25a84bd0e42049c492808f049a24a448281ea811f2414435859f003204c43bd834b0b5e079442788451022033429b850309c61a8c04c82c3025e080426b86090c0e23ec47e87c1010a0cf448d85b305160e6c1cb81cf0eaa187c2ea84ad035206b413c828700ee149c14b842f126a023c3e641eb923e138404481b48357160431381190f6607fc404816b0601063665485610f6620243b0811903fe0c040b5816f00060db4324418382da21920bcc46108921c1a0b8c6b9035e1b6a0b7cd2f070505ae6968382826f314435741199a6a116a085c42b0a95041e1ee854a81df0d042a540df87ba157a06cc4630471033e478823881970a0c0d582688093012412d40c781be247a048c24b1255022e1ae891a809f137c0b840498392151a022c905123e138c12f8204803b01e425884288033241448f400591fe09340028019125212f406a401989c60932006c3e5122d00164938929049a0014482891f019616540634005800a0114494824d097a249448b80cf109e10cc48288ff13b2093c06c870d0c5e090c007836501de037c0c2891b0bee191431888710de20d0c37f805d0b5a166443b8885051a11643ff811a800b249c494824d000a248c04881270582003420a84110816104c2ca82cb07a624144ec8275123e037c085400d925209340028923012201145518461024e013c3838589168212f413f8925122e033c48288ff11f623f44ec8433049e003c5de862f0a1e341406f84ad12362cb4267845111e208e403c80ef00321ab41de800c803306146498005154611844948127009e1c1c2c48b41165a114448d84cf11e208e4239826b0c7e0d0449188c1036a331c492824f049a12f42198917109e329416083f518ba3454243801905a6264c69a801d04ea11dc24085990092022c083816f0aa2311c106852b08120ce43e4810c809332dc1478458803b246c49481b5198e248c16083f5097a34541ed8571063e0174024834310fe1bc43ab4019800a248c494811904ea11dc240847b000a31746498487194a249468a89171a6a166409b818d003200743ce816f0aa2311c106810d0f92102209bcca5000a248c49482c107ea093425e8d15024e245c2e685511a4a349c222888307d2022c22c4119922e249442780051252049c49182c107ea093425e8571063a12dc1948543062a169c3a8410b8b32246a083cd270006220c32140ef801e)) (q (ReplayFast.packedGroup 6 0x34e01282a4819b09c4102404591fe033447f80450c3a324a022c24d11a224a448b800500ee167c006891d11fe00d4435811b04e6311c55184610c162ae40e485890dfa10544828bbd00f2249c3fb88c112362cbc0a284ed08e60f8433c88bb11fa23ec6828cc7194a2e4468a80d3049a0034022891c81a72d04053803707761c5c41740cd8c3a249203bc0770ddd029e19881170a7a189c3d988090b0a04640ff830102d605bc1aa864902c2028e3918475041232a203bc24d11fe24a40da8413001e195202ac92308ee0cbc19340498f6620242c2811903fe0c040b5816f089e08dc3244033849a24a447f800f006606d42098655120a247a019c917049a003448e8005009223fc02988d10a8200d449484bf0966324c4928d05154611843058ab90392162437e847317222dec3008361086209ac4938ca51a2a049c6638045120a167c427877b10d600cc1bc8bbd111a067c47d811b092a0b0411f88010fb6135c256841504e6154c20085030a4e311c07784750a7a06840c680d10182180c08085a3062e0a0c38b82d70132099c10980a30e220acc3758397034e0f4403b821f037a1ada029cb7b124e0154494824d001e014c0da84130ca9014e12f8127124612540068b911546245c002860b1572072430084610b121bf448e8361086211cc135863f18ba00d4494824d097e12cc64989251a0a329468a8cc7120a07243008bbd040a1eb41bc8487100203bc473808f0a7a06840298cb480ab241448f4053996e0136413818c8093249c48d88c1049a23fc026835f0b66134401a824d124e0d7c2d988c1001a247449484bf024e248c16883eb0fee012413a82830296079a026c929049a003448e84bf0966324c4928d05124e246c46089170b3e0134268886b082a046a026c91b122e00142cf884f078e331c55184610c162ae40e48589001a1bf42398b9116f6180448e8361086209ac5968357047e154c12a84cf124e00d46528d15024e248c62e84950326121c085853d031a24140d08bbd025a239a01dc91d04fa054a01ac905001a247447f824d125200d448f84bf01a500d647f8917010e18744924019853604da006c8ff001a24a412681eb0bf2249c492803b122e213c006824d0032174c494812f0816049c0f583c512361c842cf82d3006a093c16482110cae0c94436886303f60154345403b801a04bc00c8929049a102c0184029920a247a006c00d025e24a412684bd01a900364938917124a0034043804d049a24a425e80d2801b0064097803b0052230449289170cae1c84427804900a61f74108886d10c600342bc85ef05c60f643fb80a7122e249400c812f007600a442787210cae012412680530fba084400685790bde0b8c1ec88c10fee09d449482c106ca009a053c24f00ab245c47d8925003204bc01d884f078e195c494824d097a1c8401885ad0cbe055434a869d0bee0bcc3a18358801b00640978721007600a432b8925122e012442780530fba08440068657003204bc01d80050e42249448b84150062093c02a853b0bca08cc1ec4055924a213c17185ff0cbe0f643028440801b015404a800c80ab2a8c2308917000a182c55c81c90b122dec2a28019025e1c8401d80290cae2494024884f049a014c3ee821110da0c9444689290582341466383c7118232946498d15024e149c3fb8275120a02b45de854300f212c438a85ff0c7e181447d86e507760cc429e8581023207fc180816b10121ecc3138401008e1cac0178031168100360eb800d014d014e4928917003204bc01d8029049a001449484bd05821c8432b8049109e23042d980850a4e1fdc1f788cf00a6026437c821100aa14ec2f081cd058e18ac307405591f6230417185fd039a1a04315813907f622641e74053922e23ec32b88c10fee233c13a8527124a001442783c70e42049c02988fb0cae23043fb88cf0a4e20cc18b82eb0d0214ec0e6862b02720fec44c83cc80a7084443186b3015a150c17187150bfe24dc41284fd08b216f418a85bf0e8618ac2c84049918224a4160824d097a0014093891705a20d7c1f585b3072e1fdc04c81f110720baa01dc59f122d00a60d68917124a213c126803b0fba08441928005111a0d944948019058207ac097812700920ab4477809503ae08a40b2800702fa00bc05682a301ae00c4014805500a50126494812f122e0934002892500320b040d681eb1a0a246c12f884f00761f744468c5d04220c946638aa308c2182c55c81c90b122cbc06c8255194a324c093849508e634545bd80cd013215d41cc80f504d618fc4828bbd0116121c077853d031a01240d086270ca21ecc62388090b0a04640ff830102d6000c3c683b90dad03365518b2f122e00143058ab916f604bc1268925003206b40f58d051236097c427803b0fba223462e821110c621b41b183650ec6331c23081c90b12036412a8ca51926049c24a8d15120a2ef41338079011612c431f848701de14f447d80cd1546118448b80050c162ae40e4858901b201e4431886d124a213c4948019058232943908c93025e049c24a8d1501a203041c8856b0cfe04341d38543011e208c05688010c3203ac21d40cd8092189c3d988090b0a04640ff830102d61b9427785350e2901265978255177a022c65284610392162406c8079090e06340d088e716f6246c32582270092) (q (ReplayFast.packedGroup 6 0x4de4148764822b10541c540f199261bdc3288c93124a189c283855d021903662128038811b0a1400c4073819e03642d586410245008601086411191002e493807300160234083800b11fe24ac1a7830c811b2484492884b06361d1447788ff125622fc3b9891b020e016c494800f017e030c1df87630b2a100c1b38147011a0bc2071c0bf018608ac26b8348812721ac184400b92421dcc0058093124a212c3e880d6810b24ac2578084812723fc30e400b9242249c45f805b001618cc04988ff020e04f44944093924a23bc42587450636023649289210ee6193c46382530cd2039445581148017038c492892110961dcc49388bf097604346528c93188a016c5a0891d09262e3c0058905177a0bb43a282ad11de0bc40e6843d154a024c383865b00f219e41988073165e114418d80e5107a20cc47e88fb11fe041c68a808d1252249408382c8811b341405c80210bfa1c840f483f101e2085c04640e391fe24ac0838929097a0352039c9210ee616c4327807311fe24ac0838929097e0352039c05b026e23fc495865711fa23ec4908773124e231431a891d0c7613cc156889f125201cc47f8929020e04f2039c92503b223bc42584fb00e60734289836b02920b0c0ad861f01c609d425e84f0827b24ac25e80d4826f23fc49089270c6a041c09e8137028a23fc09e8107125224ac25f84b2828b231c492413792421dcc20a88791252168409b413d9242249c3b988ff123a0ab409b89291256041c25e80d4809319442008627009104de49088c5124a23bc4258745064504be141866e824f24a423d83a8814708bc05141178e420872083c4e311fe24aa07ac1b708a103ae05a80c681c71c4c18340df8d722d0448d8b2d099e0a1446440d78b6a131a010cab9038608ea00bc02101c6005c26640d38f5a199c00c40cd8462161a04bc5d10b0d024e0bc85d0812305c42e8402f91fe027449540198e5a1c3c35f86a4802f008400b8234801b324c0178ca90ac200343d9813d00310036649800c811b31740d440558b06165c02a40898342114c328407b8b0201de3d9880900ab04640b580538602011648381fe807311d4104403581be1fac083402785960aea006c02701a20032019c92b0b2a046a018c6191046115a017cc5b0d95009e64989250e460ebc006cc5b0886248a002c929049a003448e80050952009c482891e804f245c0938005049a2494494840b001a247447f84df056e1f74013884f05b2167c25f850f111a08444918325001e0d9423d84370582015437f845f0942025c19383a508ca0a7c31e808c804f24a4126800d123a001420588ff054d001612684e312520934002800d123a23fc25f80d4804b0734189400989020022002c00d123a093401386650cae246c3318669125212fc48b892511fe00c4493824d09c6324c01a8ca5001a2a8c48b80050c162ae40e48461004e19945de86a10b121bf403c8657165e05142a9802f124a198c33481cd0b3e213c4468c5d090e03bc0938923092a0aa46238651034232a42838cc70f660a6c1088929058223bc1148007049a247419288ff097e34540128ca5074234140fb818c806300c42cf81cd109e223427180528063247c1af84e101121272017c8ff001a247412680270cca247c49484bf06be1384044849c804f09342718917049a003448e8005125212fc01988ff0b3e009c48d8709005e0cdc1a78927082a1ba4460863503a21fdc2f481e30d0e1a241e685ff038e0f3a017c0451546118448b80050c162ae40e48589001a1bf423980271236133c59682550d7a09ac31f81271246125462e8077198e23fc0198035194a2494649807b188e1ddc12080ef005e24145de402f9926049c24a8aa308c2245c002860b157207242c4800d0dfa246c2678b2d04aa1af4492807b188e1ddc120859f0e12213c2d18035194a345438c8651034232a428387b30536249c682818c804f23fc126800d123a009c492834f061900261408008804f24a401a804512460b040198077122e167c47f824d001a247425f8127109e009c19b834f05ee0dd41b98377124e104c35982b30422024c3f38091059605f401c82df117e1412013c927006623bc649891700ee213c2b780450b3e23fc126800d123a24a425f84f9004e09d446588cf004a127420a802f165e230431a88fb058e17a427286090c3500be1268005001a247448b859f0dde213c01284f90e52182c0a28035194a00345518917000a182c55c81c908c2248c39486a10b121bf403c863f18ba064c36c80ef024e12542cf8cc71252093448e84bf1722345424e802f1a0a0c9429e88fb0776023c31387b31012161408c81ff060205ac1aa81e902c20c5c06b8b40804f245c42780330ade0114491859f11fe24a401388c10bae0b1c33987f7082a046c01885e6804f00cc4778c93122e01dc4278929008a248c160859f11fe0934006891d165e033426b8365045208440098325004e177406940cd806a3294022800d1546245c002860b1572072423089230e521a842c486fd00f218fc62e8033028a064c36c80ef00ee213c27c8905024e12542cf8cc711fe093448e8929097e2e4468a849d082a34143fb85270a7a22f445f8c4711fa19441dd81a1014e06345a080cd0b45009649489230582135c1b28211064a009c01280e78bba0a8a06bc0990075) (ReplayFast.packedGroup 6 0x2d0404886fd00f2154c652892511de2474649800b198e18d44608d15007e248c62e8495090e03bc29e8059188e014e32881a1195206342b080d101821ecc08688090e461614324811902de014a02cc635124a07642d88290807f041c4958929001e195c4ec84c1124a23444358541080a04f426b836502721d8c09d828305c2062c0df8435015e17da019c00f017e0efc3b1833a804b04ec02e821280432e4448e80df0e1d00064928bbd1256016c5a08493013e246c59781d5124e23bc156802511fa03d41ce872103ae021c0d28aa5022a02e455c80a509320f64286800112521cf402c87ad00422e3c25f807311de2d0440a880f1026115c01f88fb006501ce27f80bf0b6a030c1df856d0b2a1d8c34d85c5080501664938925004a016c02781d7034a027c05c8d15177a2d0459781d501ea0e7404b85d1010e2a9455c807300f20f8c005830b18ba1f4408a84950afe21a424888fd1926154c24385b501ae065418b884d188e07a46828651019d00ce26d80bb0c3e1bec4494025820e016c493809f165e124c5de892b16820094491803315721ae4142808f0f5a24a425e82c1001e01645c7891b017e030c1df859508e1016649281d70e420ab447788c9004219043238aa5012a213c2b7859f068e126407285c70cfe1c942fe805909ae1aca047c05b168200cc55c8091013e246c5de892b1252023c03c8639001e04fa047c00b124a027c493805b009e0ab401289231252341468a88fd11f62d040198ab90d72025c24a8c5d03ae3294597891b19262ef44958cc707c618fc24380ef01b203b402d804f124e009462e800b1246125447d88fd1a2a249404f8929058234145de8b4100662ae435c809707c603646528c930c7e121c077892b097a02d439088ef12362cbc6638001012a21dc39e8aa50c4202fc06183bf0ec6165403287330246023c2128471171d03b61a3849902fa03b4026810f154a10945c7800f017e04ca09fc0bf018604ce1df87630b2a2402087c92503ae1264156834701ca1a7c39082cf0a3a311c0a98144809b324c047804d196d03b6649892515a22b3c22380ed025213a403d40d9994a324c4928b5506aa00dc03d404d8a7a324c243892511ce023c0d0804d196902d6027805b168200cc55c86b9012e027c59782850122002c0128923092a3174493892503ae069465282ad11de324c5de892b198e19ac33488b1114e073c0e68001012a02dc39e8aa5058601cc03c83e30c7e121c07789291a2a12f4682827b09ba17c40a38133017602fc06183bf0b2a01942018733171e01ec0478355084900ce04f891b016a24a2012c05b124e24940eb872111de027c597891b09262ef44958b4111a221ac2a0892902ca2ae435c8285033200945a08ab9050a024435c892503ae1c8431c8073154a025417586d50f0d009603c80250f5a003c03180bf0b6a030c1df87630ece2044019810f154a229c0e7802104f618345c74025809e027c493805b055a24940eb81a5033223f447d8b4102ca2ae435c80971a2a24a42a0886b11a21c84477800b123601041328bbd07c6154c05f85b501861d9c080881103d2043c33586691162073c01281cd0e7a16ec5c781590daa2222012c5b510d62cbc48d8c93124a24ac33586691162229c0e781cd004a000405b873d0e9611fc55283bf08ae311c09f86f71a0a17c4399812301b20492031c0630125043e04c89291256165416084bd0a822344390891b0be6043c42f81550cb205ec21686c10e860c6414a82bf02da13d20ccc05b02ca027c493892503ae069435181310a8221ac4688721055a23bc005891b008209940c5866b0cd222c40e781cd0e7a06fc0ac86a70d1a18ec07b85b483171d942dc8063907a018a0b2c929013e246c05ac92b016a003c0634139801e02c203dccc70aae121c03d411592460c2a03dc0ef0c4e01ea067c1a1024901de3138076813f249405c81d7124e23bc31a88c1013e029413d8498813f013c02d89271a2a24a449280b903ae06944608635055a23bc5a08ab901221ae4390800b013e125447d8657099e324c5de892b198e329425e82c11a0a09ec34f82dd068e126406787210cae234441785f3012604f42fb80af0cb1033e2d883c301ca31746238aa50cbe054c054810d0aae0cc429e858102320114180816b10121ecc31382410eee01e406782850e562cb405d8673027202bc08a868e82a71b942ba81010bfe21b40f44125998e1ad4246807a813f016c32b892512461dec46880b90e42027c0f2813110d6150408b84f701ee15640ef83f70d3e1f5c092882d0a0105166528c93198e121c32880ef026e01ee29e807a827b10542cc8926826f329464989250c4e141c17284e8809f24ac027841708321a5a071c9250fa207b2030c9230a8223443bd81370ab1013e30e800b01c624ac027892b09be01840c0817f054a24a2027c91b009e24a2030c05b001624ac26f80e3125210dc493863505a61b34234892511de02bc1b8806102aa0b0432b813b050604f409d828300b6195c46887b0827b22b4169869305ce17dc2a1818b053e0c4209bc86b0a8206fa071c92b09be0bd4071891b02e6099449289231256137c02d877b11a224a41648549027608ac2da8283116e04da071c9231256137c02d8929097a1dec32b88d1023e003c1b286ff02760a0c05c85b501c6)))) (q (q (ReplayFast.packedGroup 6 0x102c152401d803a249400684df1246001401a892908160b14341802b001a137c0028035125212fc205850f07de00744928683058a00ec00684df000a00d449484bf0816143c1f7801d124a02bc34182c51246034402182830e3a1c840a5813b0b6a1bfc3bd86a3111a230422e844b00d222cc428884b060a0292021c9230a8221ac08085b4807700ec491854109be0a0c38e813b02ea1bfc468813108aa01ac2fb81a7085900ee45b80608057246c015877b120a02c4115806900da163a01ac00d1252137c4828923123a1c842d780050a8221ac0078697030a16d41e0810111a20cd200ec00d0bf224a2006c10711fe00344928929069e0212006c043165a246c49480bb015e23f447f88fb020e2414002800116f6248c3bd8cc7017216d4115884b1052211c4278921188e2a94006801d11a21a8c098854101260d4c07b85f7013200ec31d84d8803b02bc66389230ef600140008b7b120a041c47d88ff11fa010c48d8b2d017216d405d822b1052211c4258921188e213c552800d1252030c2ca8283027605dc152400d98b62ef40ea80bd1572070c2a280790eee007468a800512462d0404688d10cae18742a084cf050a19440538c9303760ecc39084ef006a04b4025800d1a0a017a021c92911fe041c482800504c2248c3bd800f018e02543b183bf0b6a0a0c0b381430826060c43580a7090a05544e686570262150404980430d1a1a9c0d140c5800a12f4007849d08260efa05dc8ff020e241400284d7125212f4007849d08261a5a021c0430082103a05ac91b0bee0f52057c0050189028e1988d050c4e09743d980a31251013e5a08285011a133c0d080390ca204b41178c5d022e048a00bc1a1002e013a051c8090ec2046402c830102d605bc1aa844701461922053c92311a21d92052c9210ee6023a04fc921188e12540548556812f247c04b408d83862d04267808c811f2494425808e812f24a423e8005017e030c1df840d029d024655c8b7b00321eb439582190a21023e49389210e8a18a203bc8191036115a039c41b02c500865a0802080c70004482891e808b0d34022405f994a124402dc6b5091a14f43d98581101204640b5830100b3041c0ff40538c32234c4238438808b19446528044809f239c01c88af0341000648280010d51012e55c8b91123a06840e08208800323fc000404581e2032409b403f83d2098c372403390960d42000c9050001008648d8b2d0e09004e16a86ec8003041c495892900020d3c042400b8d3a109a000c92b00b62ef449280010026002c0438aa50e0e008448e81071252003c09f40219682246c59684cf01ea1c62005c92b009e0004009891d177a002c02d8b41098200840008013123a2ef4005805b168202e455c86b9020e00cc02d800b009e000448e892b124e004c0838d05177a2d0405c8ab901221ae437e8079035e1a840208ca5124a23bc6498cc7099e18d446080590e3224a468a803f188e003c4918c5d0c7e1ddc24a824101de14f4022872b0096104c1df404b924a2a944278929058224ac2608433027208a40b684030a6203740cb82fa80672cbc142871916a624a4495800f00660efc0c481908043246c5968021099e075455c84e70e3224a4308805f08a2086c0a88aa50096167c3bd88d110d6138c09e811a808b32946638ad1159e111c09486170b0213a403b4013924a004c2488c93177a018c59681d50002016c5a0891b099e139c35085d10dfa013c07a8b9111921cec2a9807318ba121c35a800b1246125449388ef0cae23040718aa5123a24a468a8cc71a0a014c29e8c470ca2068424681250f66111c404858502320114180816f0c921c8c28c811302c22ae405c4073809e018c48d88d10cae150400980011256247449484bf020e1dec09e849d0a1e0e4c0f9821480c724ac000891d020e24a40078095017e030c12483bf0b2a2402029c9250fa223bc45f884b03b2159c0a4858b07b2200c3f1862d0a25004e492892711de0004649804f177a002c663805b16823294009891b165a133c47d8635118207542738d150ba21bf435080790aa6041c47e89d91a0a016413d8c470dee03bc29e80491246317424a8052809334544608657125624742608cc711a215042688405037621e426b869f111a211c277858102320114180816b10121ecc3138cb5006e0e14170888f06dd004e4958001123a13046528925124e23bc5c88c93009e2ef40058cc700b62d0405c8ab9035e1ae404886fd0d4201e42a98d05020e01cc59780631246317424a8487032603bc29e89291a2a003c1608013009224ac0078095124a023c20a813902da2402047c8c7028e023c1244049988e19440d0818d01a203042ed810d028a029c0248d27154a105444184330cf9023e20180b0802724a433586690cc622c445380b1039a104c2018531028e0e54009406380b62d04495804f0002249c05c8ab911fa23ec0838d05177a06bc35c86a101221bf403c8553123a1304652892511de324c66388d110d615044948d15001e018c000892b123a19ac05884131201018e0478c470dee03bc29e809505060b842f98063006e055431387b31012161408c8045060205ac1118002812b04ec0b6854e811f21ac46889251096076434c836910ee21e426b87de80e7041c6828bbd00b6013c000892701722ae40d786b90d42) (q (ReplayFast.packedGroup 6 0x3a029c8ff0c39013e47f811e809723fc1db404991fe12ca01ec8ff087d00d647f8348806723fc3b5403191fe090a017c8ff0549007e47f850e803b249c49088bf0149006e26a819c802f0a7c190401580c60012008c13b02fe0efa006c651002d00064828000800f0fbc257858b02120522000c92711fe24ac0088001000e24843b98415001a1904083861d124a212c3a282f109ae16ca008c007117e2482000c007124223fc4958001095e24943a280150972133c48d8005020e1dcc47e88fb014a13ec419883d02ae115c01884ff1252041407d800f01d60c5a000c015099e246c5aa8b530d561ac40038921000a098400088bf11fa23ec00889250e8a1fc4101803d0102156c1ff401591fe24ac002800d1252104420980b0802323fc30e400d87de23fc083876a800f001c2678032800f001c267891a800f001400888ff125602bc1308107017e030c0068927003a16d447d88fd13b20104267801509ae0d3c151802b124a050c2c9803505720cac00d8c4710960bbc17c8211000e0eb200dcb5516a6001400888ff125602bc47e88fb04c2041c48280c3001a02fc493801509ae0d3c1518143006a007c1ff85cf198e341465285ab003621fc6498bbd0f8a00045bd8231005e2ae40b884b10a8a01e44ec802b0c7e0cc429e8c5d06c6007424a83550eee090431387b300aa24a4391859503de32a45c78088806b24943238b5516a615540028261000206cc469807d007a1d0c10583ef00ae014c0708358802b00145a98b55037a004447f892b120a098408380bf001a249c00e813b00ce000400a805f009e061c4944015820e001400888ff1256098448280c3017e249c2d98b5516a61aac26786b1003a04ec141802f0b6a23ec47e80010b5606cc1ff829f0572024c00a88a70cd2198c3428101105220cc4318619006a249c0a3814302be1a5c165814d00e616941d640358ad224942658573074e040c08285fe802b001447f890503660ae4083801502861a5c0078928802b00340838005002223fc4958261120a030c05f89270b660cf4267804116a62d540de801d0276019c2d5801b033611b4237803504ea24a439384bd00e9004647f8005099e246c0b68107077e003c494400d800a098400088ff1256012402580050002098403888ff125601b40578cc7120a2ef44ec801b0b5608f43e28b7b0462041c5aa8b5300ee004400a84cf12362cbc493800d0aaa05b41498143018e075407a8d0506aa125406b8c9305de2ae41ce884f188e048c2a284b1154a01e404586790dee00ac62e86510342345402d40778096001447f892b099e01dc05f4049924a0f7c1a7804880ef0b2c0068926809701c447f892b015e331c0028261000201b42678d05003616ac11e8905177a2dec3e2823101722ae40b8854500f212c42da80c313b221a41eb891b00ee06546238679017e249c00680870096324c59782850c82048c552808b0dee12541aa81070056317432881a11a2a016a03bc92500920a4c1504073924a0a841574071899e00ce48d8173000a119c19d8033077d01b63e884d7124a0f7c024406191fe24aa02fc7930f1a0acc25e8928809f12b425580348097010403f83df040e0ac41368057036500c603b803080932494257807f01560df4038878d0365010e05f803a806b0f9c2fd401796f6005a019c8ff020e00d2015c03b00921e8c3d2892900560dc40aa80331252106c021403391fe22dc482800f025e1a2a015c929097a098401d80490f461e943d08033005624a420d8042805723fc00784b30ec62494482813b018e02c42da82830056104c0a1861502021cf443b85bb0306093c39885f102aa03a2019c929007623fc00780730076012448d88ff0f46195c47d88fd0b3216cc43c88770f4a1e8428d80b9015e24145de800116f62cb40ea80bd123614842a2807909622d0449484bd0966324c4928d15198e2ae434f8313037602344228033154a154c4238c4709de1bdc0258929097a12cc649800116f62cb40ea80bd123614842a28079011a1bdc25885531a0a003c68a80af198e0a0c390814b077e013c0dc88f900b5012e2fa833f101a329405140498076146c0578cc700963294002800116f6017c0308ab910d606bc05e806d16821ae447f88d10a8215144948d15097a003c2598d05124a324c05b890506262ef455284b100f200ac48d8b2d0b32195c0dd808d10f223f447d85530d3e00cc62384ed0dee042c051853d067e1c84024402b8ec602c42da802b082611c42fa8183123a15e42e4406d800a23fc061806d0b2a24a2036c03b018601ae3a7892880c3001405c405f80c2017c002803b015e241409d82830b6a08ac019892100d6106c021892880d70b4c43585d30a8223443da82e706660bfc48d406182fe0604151892911fe047a02fc9250bf224a2025c0050096247426080af10ce017c492829d0172030c48285b501ae23f4423806107260a8c01280830506092430a809306a623442a087fb0af6073c41780f91252057408e874302ae100c2b9829480c323fc062892880bf130447f80d4809700141854043920a1a5c47f800e8077001400ec01d017100d60078928801b003400e891b120a0aaa00ec8ff003900ae141871d02750076482801d001a24a40158015097a025c161892310d61dec275402b801a137c00280c31252) (ReplayFast.packedGroup 6 0xc18582470a8600040b4828b02ce120c15e8287016214cc0ee4001800a029c482891f0172000c47e8927010a1f442da8869042221342bf831703d2002c021830b18ba027c1238543002a248400d8b7b157206bc05e8087154a24a406180bf0b2a12546828261000234545de8491188e331c5a080a30a8a01e402d808d008e1804567878b00462e3c06d812b0252125c2388221004d002e02989250006029c2da81948007000c49440078982247c09d80bf02fe060401a4003820e241400780051a2a005c08384bd00922494482891f11fa23ec4ec89270cae230400c8107000a241448f800f0006104c1df4003920a247c25e8107000a249c0188365007600b44938905123e12f400a810700620d9401d800513b201244928433005600cc256803d001634540078bbd16f62d040088231000601e42a286b90052031c55c4003801a00545bd8b41019a249c0838905123e00144ec84bd00620d940248925086600ac62e8c93177a0f8c31f8487012e249c08380a7120a247c00289d9097a0054018836500922494219802b18ba324c0068487177a2dec5a080cd07c600ec24a8033000e1d14425824f074612b4682800111fa23ec6528cc70a7a01340018927014e241448f84bd020e00c41b2803b058201244928433049e195c6828005001e23f447d808900be1d8c141886508e216d40aa801304ea32940538cc702aa10843498d25006e0242009c91d042202b443185430196197c34e871e80072cb4001880100262a941288b8f00121b7c55c822f15a22b3c26d8083025601440364019924213ec3a2884b0032041c0078905123e001420983be803300c4127843306ca0bc40458775007618c4455815b05820e7c44f861f02220dfc2e04017802e104c34b4017814e00545bd8b2f03aa02f448d8107097a012464989251a0a0014482891f04c200040078bbd13b232944938cc7006600c4127843300be0d94015816d028611c40b3803b018e31743988b8f16822ae427382850a8a01ec00c88eb00f2121c04b853d002e1cd424a80031002013200bc9251a0a029c4ec89271242311427d840f003a001c07988b30dca019a009c657124a10242e581350169000e16d8002801b2d0449380a7120a247c25e8015020e00c41b28049124a1d14127843310960e8c2d88657000a00040078bbd11fa23ec5bd800d00be031c2388ab90b6a24745c786b90422180443187ad011a123c552809b0a4d003600a8905123e2ef40028b7b00ee2ae405c400b924e345408380a7002a12f40248c93124a34140028905123e003c5de89d916f6331c623800b00360034083800f123e001420983be801b00f4018843300be0d94015847102ce00ec0638c5d171e2d0400884951572027c11881710a8a180403c87770482025c29e80590142000c3d6400b820e003c482891f000a002c20983be8017311c08384bd00922494482891f13b20014493803108660d94015803b18ba027c0168927014e241448f84bd002a041c018836500761254160800513b2012449284330056317401984ad049e00f45bd8b2d03aa02f468a8c931a0a003c5de8ca5198e14842a280790eee090404b8011001a002c39080b9123a2e4404a8ab906c2005a005c495020e029c00a84bd0092324c4828bbd16f6075405e85210a8a01e43bb82411682249c4608657124a341448f800111fa23ec4ec8005194a331c13a8477090222e400585090026349c24f86e511060834321884f01722a9455c81c5011a024a009c0a7198e249464980970a7a329400a8b7b00ea019c40480950f661d643ae400d920a2ef400a8b7b165a075405e85210a8a01e4493891f020e00c41b2803b092a00144ec8049124a10cc0158c5d04c20004652842d008a029c663853d124e247c01d849519262ef400a8b7b165a075405e85210a8a01e43bb82411682345408382cb0026017448e8b8f013a2ae403b82850042013400688010b9e015a022c07d014e331c29e8c9318ba1ddc1208b41165a34546528927002a2dec052842d157201dc1428651008a01340d087b3025a015c404820f018201d45c785e280fb04ec02e83be80b31ddc1208ca5124e029c6638651008a06843d98ca900ae202406880c100b204340a0402d818601aa00bc099009900461608107115a004409386c9044a11ec169828302aa0b9c2a181fb03c2005c1c083f3071a00b403e822d0165000e6528927014e331c00140a1923e2ef400a8b7b05b61eb434b8601082611c45c740038b9e02840018090806b0a8c01a400d96f61804069800c814f02bc482891e80b316140b7805880ef01dc48d40a581fe03f2014cb2d03aa139c000802880b719440d0848700b5028e04281b70e0d02660108800812f03bc3f586b4812b24745c8871a810b0184083892512520d3c04240938dee01ca048c7ab00e9005e49182d3002d023e0e9891c80e7249c039800480bf23fc09c405980be0162046c1790121022e04789208027004c49440118022247a044c095123d021647f80848107111c0024081923e02fc015407b8a8a12c43674077965a0232023cb410e56011a03ac58100be05ac02cc05911fe0c02039c8ff014501ae47f806a80b723fc02d407191fe0492026c8ff009901b647f807a80cf23fc0a2406391fe0ada02fc8ff0231015e47f818c80ab23fc166400f91fe))) (q (ReplayFast.packedGroup 4 0xc493801516f600140428905015212443e8891f177a3454682800912362cbc0ea80bd001e2ae40e1854500f219e40298c93008602fc24a8001014e021400187d1001e21a42da8211108e213449383ab093e01bc47e800c8003004404a8107000100460538cc7120a247c002892700b631743bd84e30055003e0028905123e02e2004c053020e0022006c03f03d217b2004cc93014e24a46828905123e34545de8003010a1f44248800b188e248400280a9124e00545bd8cc70b6a02e402180c3017e2ae424a859510d2021c0d78211154a02f44268009010a000c05387d10b6a0014482891f10d208444288929018602fc2ca803d124e010c005892100360104000891d00c611c41df82cb00d20c0c17e846b065a063c31e82668013108c2a280790cf2002418588fd0afe317418b81e900b601ac03b40098016311c49080050152029c4828bbd002a2dec48f80b9157206bc05e8003010a021c55284230a8a01e433c8b2d0fa216d4434821110a224a406180bf0b2a00f449380431a0a34542488cc7123a2e440478095097e018c0108b410dee01cc00f866d0f1e1dbc256803900120b0401780e7070e009403881db08ee092413b8d2707fa019437a873702410006482891f00162484002801b1252030c05f8595007a249c02180b90b6a) (q (ReplayFast.packedGroup 2 0x24a4205847b0582018c025838f0a660c9c3bd80808023021c48b400d923e002c0008921001e0b4c48e89290002137c0068003009e0e3c0fd85b5048d003e0008927120a247c26f803b06ca013c494400d800a241448f80b88013249403f834f0002002c4908003124a0dec257838900a900060058c471242) (ReplayFast.packedGroup 1 0x61000a002448280a700060044000891f09be002c490800f05a6000c3e889270362003400382770502))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084008000000000080008000000000000010008000000024000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084008000000000080008000000000000010008000000024000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084008000000000080008000000000000010008000000024000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 50, 53, 87, 100, 159, 175, 219, 230, 235, 251] 0x800084008000000000080008000000000000010008000000024000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x105e04406)) (leaf 0x1101a1)) (.fork (leaf 0xc21642b849) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1776e72a2)) (leaf 0x19a31442845)) (.fork (leaf 0x1fa2043e87b) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12f6574ac)) (leaf 0x1762d459833)) (.fork (leaf 0xf61ac3182b) (leaf 0x60040))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x11b62f26e)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x10815f) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x14624c42883) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1468dc)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1d2394648a9)) (.fork (leaf 0x1b22644b895) (leaf 0xf15db3b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1348b8)) (leaf 0x15229c51827)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x18ff182b0)) (leaf 0x1ba3346584d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x13b66f280)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x108a0f) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2644a885) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x126645488)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xd219c31827) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f236464899)) (.fork (leaf 0x15222443885) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x161ebc296)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xf21dc34839) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1da394668ad)) (.fork (leaf 0x11419b) (leaf 0xfadee25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 36 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 30 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 63 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 39 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 33 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x10a60d418)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1b21e42c849) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x181efc5f6)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13466127c)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1c2374688a1)) (.fork (leaf 0x1622844888f) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x139842)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18a25442805) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x156ea6290)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21dc33837) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x114e2226a)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xc217c2b84f) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc30841) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x145683286)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe21b434831) (leaf 0x620b414825))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13225c49817) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13c848)) (leaf 0x1622b454831)) (.fork (leaf 0xe21a432829) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x115189) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x16ced229c)) (leaf 0x1822f4588a1)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1822f45c8b5))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(prev h 25 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 44 [36, 60, 108] (by decide)),(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 59 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 37 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 47 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 28 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 42 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x108609264)) (leaf 0x1c62cc558a3)) (.fork (leaf 0xc21642a819) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17d6f32a6)) (leaf 0x1ce32463847)) (.fork (leaf 0x1021f43685d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13165b4b4)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xfa1c43684d) (leaf 0x7f07e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11e635270)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1c21842e859) (leaf 0x1fa3745e87d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18a22442883) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15369f28e)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x108175) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1422644a819) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1358ba)) (leaf 0x1ce2a453827)) (.fork (leaf 0xfa1742681d) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2bf)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3e879) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1428d4)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe21bc34851) (leaf 0x14226410819))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2744a885) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x128e4a276)) (leaf 0x1622bc568a9)) (.fork (leaf 0xf21c434867) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f636c698cb)) (.fork (leaf 0x15222442809) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x14d8ea)) (leaf 0x1171bf)) (.fork (leaf 0x1021e42c839) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 25 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 58 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 36 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 31 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 46 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 34 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x10ce12266)) (leaf 0x16a2b452885)) (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x188f0a612)) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1ec3785f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x13766727e)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xfe1c43782f) (leaf 0xd212414809))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x202384688a1)) (.fork (leaf 0x1a62cc4b893) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a8c4)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xea1b432863) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0x1721e420839) (leaf 0x1b235464899)) (.fork (leaf 0x14e23c44887) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14a864)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x15229444885))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d81b) (leaf 0xf85e925a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x117e2826c)) (leaf 0x1d22c454889)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1e2384688c9)) (.fork (leaf 0x1021e438861) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x149e8c288)) (leaf 0x1722d44c839)) (.fork (leaf 0x1021c428831) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0xb212423845) (leaf 0x1f23c4748e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12ce524a2)) (leaf 0x1e230458831)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x118201))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15626c4788b) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1508f0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x104a07) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23bc74871)) (.fork (leaf 0x1c23045089d) (leaf 0x1035ff260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 26 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 61 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 38 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [32, 60, 92] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 43 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 35 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(bitC h 63 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x106e0640a)) (leaf 0x1c62cc528a3)) (.fork (leaf 0xb215c24819) (leaf 0x2023c458871))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x17a6ed2a4)) (leaf 0x1131c5)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1306594b0)) (leaf 0x1762dc59833)) (.fork (leaf 0xda1ac2682d) (leaf 0x6604c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x19a2b446885) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1388c0)) (leaf 0x15e2b45582b)) (.fork (leaf 0xc217c2e821) (leaf 0x2023f45e87d))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x150e9a28c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1e43a855) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1b22644b889) (leaf 0x12c828)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x110e1a268)) (leaf 0x16e2a453887)) (.fork (leaf 0xc21742681d) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2b7)) (leaf 0x1da3746684d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13e6754e8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21bc36851) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d639471863)) (.fork (leaf 0x16a2644a885) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x13b8c6)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xee19c31847) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15226444885) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0x164ec2298)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1f21e43a869) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1422744681d) (leaf 0xfbdf025c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 24 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 57 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 36 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 45 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 27 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(start h 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 40 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(inc h 51 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1338b6)) (leaf 0x16a2a452885)) (.fork (leaf 0x10c159) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1857032aa)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13f84e)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe21bc3384f) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1c2364688a1)) (.fork (leaf 0x1a625449883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x12263d272)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1c61ac31823) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1f23646b899)) (.fork (leaf 0x3105208c11021441004) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x157ea854e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1dc33837) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a26c4988b) (leaf 0xf75e725a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13683c)) (leaf 0x1d22a453889)) (.fork (leaf 0xfe1842f84f) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f438861) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1448d8)) (leaf 0x1722d454899)) (.fork (leaf 0x1e21c436831) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1de39c718c7)) (.fork (leaf 0x16e2644b817) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x12be5049e)) (leaf 0x1e2304588a9)) (.fork (leaf 0xf21c434829) (leaf 0x20238460881))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19623c4688b) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x16fed829e)) (leaf 0x2023045e841)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114a27)) (.fork (leaf 0x1c23045089f) (leaf 0x1015fb260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 47 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 35 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x10960b414)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xf21842c849) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1548f8)) (leaf 0x1d2324638c5)) (.fork (leaf 0x1fa1f43685d) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x13365f27c)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfa1b43282d) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023846f8a1)) (.fork (leaf 0x1422444788d) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x11f637270)) (leaf 0x1d62b45582b)) (.fork (leaf 0x1c21842c821) (leaf 0x2023fc7b87f))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x14a23444885) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1546a128e)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xfe1e43b857) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0x10714b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x113e2026a)) (leaf 0x16e29c43827)) (.fork (leaf 0x10315d) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021fc3c871) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x142e7e284)) (leaf 0x1722dc54899)) (.fork (leaf 0x1021c437831) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10f195) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x129e4c276)) (leaf 0x1e2304588af)) (.fork (leaf 0xf21a433829) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14e86c)) (leaf 0x2023045f8bd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1be2844f88f) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 25 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 31 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 46 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 41 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 34 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x10de14266)) (leaf 0x1ca2d452885)) (.fork (leaf 0xf616c2981b) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x18c7112ae)) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1dc3785f) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1408d0)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1de1fc3786b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x13225449885) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x125643274)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1c236464859)) (.fork (leaf 0x18e23c43883) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x15eeb6294)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x106a0b) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17626c4981b) (leaf 0xf95eb3d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1378be)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b635469853)) (.fork (leaf 0x14621c42883) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14c69128a)) (leaf 0x1722a44c839)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23c4748e5)) (.fork (leaf 0x110197) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x12de544a6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xda1ac3182b) (leaf 0x54028))) (.fork (.fork (leaf 0x17a1f41e81d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x173ee05be)) (leaf 0x19231442845)) (.fork (leaf 0x10c17b) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c230450899) (leaf 0x104e02262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(inc h 26 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 33 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 49 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 35 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 30 [14, 62, 94] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(prev h 55 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x106605408)) (leaf 0x1141a1)) (.fork (leaf 0xc21642b819) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1528f4)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12fe584ae)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe21b43582d) (leaf 0xc3))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x116a2b)) (.fork (leaf 0x19a27446885) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11c63126e)) (leaf 0x15e2b4558a3)) (.fork (leaf 0x10aa13) (leaf 0x1fa3ec5e87d))) (.fork (.fork (leaf 0x105133) (leaf 0x1ba354698c5)) (.fork (leaf 0x14621441803) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14fe9828c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xa213424845))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22844c897) (leaf 0xf1ddc3b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x10fe18268)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0xc21742a81d) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2b3)) (leaf 0x1a23346288d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x13be704de)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe21bc36869) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1aa2744c895) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x126e4648a)) (leaf 0x1622bc5388f)) (.fork (leaf 0xde19c31847) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x13224444885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x14c868)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1f21e43b839) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744d88d) (leaf 0xfb5ef25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 24 5 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 36 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 126 [125, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 45 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 27 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(start h 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(prev h 39 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 33 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x10ae0e41a)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x1b21e42c819) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1558fa)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x134e6227c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1de1c43786b) (leaf 0x11221404805))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x2023846e861)) (.fork (leaf 0x1a625c4a893) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x12163b272)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c23646b899)) (.fork (leaf 0x3105209411821441004) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1576a754c)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2744d893) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11562326a)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xc217c2b81f) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021f43c861) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x146685286)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xe21b428831) (leaf 0x15229c14827))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1d239c718c7)) (.fork (leaf 0x16e2644b887) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x12b64f278)) (leaf 0x1822c456831)) (.fork (leaf 0xd219424829) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x14f8ee)) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1fa3d45e8b5))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x130830)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(prev h 25 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 44 [60, 12, 108] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 32 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 47 6 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 42 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 35 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x108e0a412)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb215424819) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x17e6f52a6)) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfa1d43685d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x13e8cc)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1da1f43886d) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c237c688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x11ee36270)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1c21842e821) (leaf 0x2023fc7d87f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c69897)) (.fork (leaf 0x18a29442883) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x153ea028e)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x10c175) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1161e9)) (.fork (leaf 0x13225444819) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x11361f26a)) (leaf 0x16e29c51827)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc3e861) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x141e7c284)) (leaf 0x1822e45b899)) (.fork (leaf 0x1e21c437869) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x12964b276)) (leaf 0x1822c4578a9)) (.fork (leaf 0xe21a433829) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1922a448889) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x168eca29a)) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x1f21e434839) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14227c4b88f) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 25 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 58 7 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 31 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 46 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 41 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 34 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 52 6 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10d613266)) (leaf 0x1ca2b452885)) (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1578fe)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13866927e)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1de1c43784f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1c234450861)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x124e42274)) (leaf 0x1622b44682d)) (.fork (leaf 0xea19431825) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1f23846c8c9)) (.fork (leaf 0x12e23c43883) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x15deb4294)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x104177) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x17627c4d81b) (leaf 0xf8dea25a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x118e2a26c)) (leaf 0x1d22c454829)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e238468851)) (.fork (leaf 0x20220438841) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1458da)) (leaf 0x1f23045c8a9)) (.fork (leaf 0x1e220438831) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x12d6534a4)) (leaf 0x1131b1)) (.fork (leaf 0xde1b435863) (leaf 0x4c018))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1736df2a0)) (leaf 0x19a32462885)) (.fork (leaf 0x10817b) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023c477871)) (.fork (leaf 0x1c22844e821) (leaf 0x131832)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 26 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 38 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 33 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 49 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 29 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(prev h 35 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 55 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 120 [119, 128, 56] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x10760740c)) (leaf 0x1c62cc538a3)) (.fork (leaf 0xc21642a849) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x153876)) (leaf 0x19e32463847)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x130e5a4b2)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xe21b43284d) (leaf 0xf3))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11de34270)) (leaf 0x15a2ac5188b)) (.fork (leaf 0x1c21842f821) (leaf 0x1fa3d45e87d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea35469895)) (.fork (leaf 0x110a1f) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1478de)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1d432855) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644a889) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x111e1c268)) (leaf 0x16e2a453827)) (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2bb)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13f6774ec)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e21c43786d) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1d639c71863)) (.fork (leaf 0x13225442815) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x128649276)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xce18c23827) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13222442809) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x165ec4298)) (leaf 0x10d1bf)) (.fork (leaf 0x1f21e43a859) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x10c151) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ba2f44e88d) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 24 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 36 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(start h 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 40 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 34 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 51 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10c611266)) (leaf 0x16a2a452825)) (.fork (leaf 0xf61742d853) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1887092ac)) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x13666527e)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1de1c437867) (leaf 0x720a40c809))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x2023846c861)) (.fork (leaf 0x1a626c4b893) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x12363f272)) (leaf 0x17a2b45582d)) (.fork (leaf 0xd219431845) (leaf 0x1fe3dc6f87f))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3105209411822042882) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x15aeae55a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xf7de825a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x116e2626c)) (leaf 0x1d22a452889)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1c234466891)) (.fork (leaf 0x2022043e871) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x148e8a288)) (leaf 0x1722d454839)) (.fork (leaf 0x1e220438869) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e25c49887) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12c6514a0)) (leaf 0x1e22c454891)) (.fork (leaf 0xe21a424829) (leaf 0x10e201))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15623c45883) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x1706d929e)) (leaf 0x20230450841)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x1025fd260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 26 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 38 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 32 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 48 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 29 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 43 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 35 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(bitC h 63 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c03803) (leaf 0x109e0c416)) (leaf 0x15229451885)) (.fork (leaf 0xf21842c819) (leaf 0x1111f5))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1816fb5f4)) (leaf 0x1d232462849)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x133e6027c)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xfa1b42682d) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1c23746c8a1)) (.fork (leaf 0x14224447889) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11fe38270)) (leaf 0x1762ac5188b)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ae34c63897)) (.fork (leaf 0x12a22442805) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x148860)) (leaf 0x1822f45683d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11462126a)) (leaf 0x1622a4538a5)) (.fork (leaf 0xc217c2d81f) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021fc38861) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1438d6)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1e21c437851) (leaf 0x1c228430821))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225c49887) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x12a64d276)) (leaf 0x1622b454891)) (.fork (leaf 0xf21c434865) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a444809) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x16bed029c)) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 65] (by decide)),(prev h 25 5 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(bitC h 57 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(prev h 59 6 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 31 7 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 28 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 34 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 53 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x10e615266)) (leaf 0x15e2a4538a3)) (.fork (leaf 0xc21742d81d) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x158880)) (leaf 0x1da344668cb)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x13a66d280)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1de1fc37867) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x18220420821) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a2744a893) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x125e44486)) (leaf 0x17a2b44682d)) (.fork (leaf 0xee1a433863) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23846c859)) (.fork (leaf 0x18e29c47887) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x14b8e6)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21dc3a839) (leaf 0x1422744c895))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12e8ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11a62d26e)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x1141fb))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c42883) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14d69328a)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422644b895) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13d8ca)) (leaf 0x16e2d459893)) (.fork (leaf 0xde1ac3182b) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6785f)) (.fork (leaf 0x19a24446885) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1766e52a2)) (leaf 0x1aa33462885)) (.fork (leaf 0x1021f43d86d) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1e23b474871)) (.fork (leaf 0x1c230450891) (leaf 0x105603404)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 39 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 33 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 30 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(inc h 56 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x106605262)) (leaf 0x1121a1)) (.fork (leaf 0xf21842c857) (leaf 0x2023c474871))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x152874)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12fe5827a)) (leaf 0x16a2cc51893)) (.fork (leaf 0xfa1c43686b) (leaf 0x43))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x15a27446885) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x11be3026e)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0x10915f) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0x103133) (leaf 0x1b235469895)) (.fork (leaf 0x12621441803) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x14f69728c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1422644b889) (leaf 0xf1ddc256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x10f617268)) (leaf 0x16e2bc548a7)) (.fork (leaf 0xfa1842e855) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18ff1862e)) (leaf 0x1da344668c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x13be70280)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x10a16f) (leaf 0x420740c815))) (.fork (.fork (leaf 0xca13424845) (leaf 0x400708de1b836068060)) (.fork (leaf 0x16a2744c895) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x126e46274)) (leaf 0x1622bc5588f)) (.fork (leaf 0xee1bc33863) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15226444887) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1626bd296)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1f21e43b859) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744d895) (leaf 0xfadee3da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 30 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 45 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 27 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 39 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 33 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10ae0e264)) (leaf 0x15a2a452885)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x15587a)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1346614c0)) (leaf 0x1722dc53897)) (.fork (leaf 0xe21bc3582f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023846e8a1)) (.fork (leaf 0x340580a012223044010) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x120e3a272)) (leaf 0x1762ac4582b)) (.fork (leaf 0x1c619431823) (leaf 0x1fe3ec778df))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3105209411822042804) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1576a7290)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x114e22442)) (leaf 0x1622a453889)) (.fork (leaf 0xfe1842f857) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43c871) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x145e84286)) (leaf 0x1822e45a899)) (.fork (leaf 0x1e21c436869) (leaf 0x720dc14827))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13c8c8)) (leaf 0x1e2304588ad)) (.fork (leaf 0xf21a432849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x14f86e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 25 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 32 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 47 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 28 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 42 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x108e0a264)) (leaf 0x1c62ac51883)) (.fork (leaf 0xf21642a849) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17def42a6)) (leaf 0x19231c43847)) (.fork (leaf 0x1fa2043e86d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x13e84c)) (leaf 0x17a2d459895)) (.fork (leaf 0xfa1c43682d) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c237c6c861)) (.fork (leaf 0x11318d) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11e635468)) (leaf 0x1762b45582b)) (.fork (leaf 0xc217428821) (leaf 0x2023fc7d8f7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x11221441805) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x15369f53c)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x10a175) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1101e9)) (.fork (leaf 0x1b22644a889) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x112e1e26a)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1ba1f42e84d) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x63e)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc3e871) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x14167b284)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe21bc34831) (leaf 0xf21641c819))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a25442815) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x128e4a492)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe21a433849) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x15226448889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1686c929a)) (leaf 0x118a2f)) (.fork (leaf 0x1f22043c839) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x14227c4d88f) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 25 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 58 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 31 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 66 [65, 68, 2] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 46 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 28 2 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(finish h)⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 41 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 34 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 52 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x10ce12422)) (leaf 0x16a2b452825)) (.fork (leaf 0xf617c2d853) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x15787e)) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1ec3783f) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x137e6827e)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1de1fc3886f) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x820e418821) (leaf 0x20238468861)) (.fork (leaf 0x1a62cc49883) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x124641274)) (leaf 0x17a2c45682d)) (.fork (leaf 0xea19431845) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1f23646a899)) (.fork (leaf 0x18e23c44887) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14a8e4)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x19231444885))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0xf85e93d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11862926c)) (leaf 0x1622a444829)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1c234464851)) (.fork (leaf 0x1021e438841) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x14585a)) (leaf 0x1822e454899)) (.fork (leaf 0x1e220438851) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x12d653278)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0x107169) (leaf 0x42004))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1962ac4788b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x172ede2a0)) (leaf 0x1ca334648c5)) (.fork (leaf 0x10617b) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e821) (leaf 0x103e00260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 26 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 38 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 33 2 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 35 6 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 55 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x107607262)) (leaf 0x1c62ac538a3)) (.fork (leaf 0xf21642b819) (leaf 0x1e234458871))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x17aeee2a4)) (leaf 0x1151c5)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x130e5a27a)) (leaf 0x16e2cc51893)) (.fork (leaf 0xfa1c436865) (leaf 0x73))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1c237c6e861)) (.fork (leaf 0x15a2344280d) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x11d633270)) (leaf 0x1762b4558a3)) (.fork (leaf 0xc217c2c821) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea354698c5)) (.fork (leaf 0x10ea1b) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x14785e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1f23a464869)) (.fork (leaf 0x13225c44819) (leaf 0x12c8a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x11161b268)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2b9)) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x13ee764ea)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe21bc36831) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1ca38c51863)) (.fork (leaf 0x1aa2644a885) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x127e48276)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xee19c31827) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1be36c698cb)) (.fork (leaf 0x19226444885) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1656c3298)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (leaf 0xf21d42c839) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x107151) (leaf 0x10f1ed)) (.fork (leaf 0x17a2844e81d) (leaf 0xfbdf03de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 24 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 36 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 31 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 27 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(start h 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 40 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 34 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x10be10266)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xbe1742d853) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1568fc)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13f8ce)) (leaf 0x16e2cc53897)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1c236468861)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x122e3e272)) (leaf 0x1da2f4568ab)) (.fork (leaf 0xea1a432863) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1721041c829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15a6ad558)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4981b) (leaf 0xf75e73cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11662526c)) (leaf 0x1d22a453829)) (.fork (leaf 0xfe1842f81f) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1e2384688cd)) (.fork (leaf 0x1021f438841) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x148689288)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021c434831) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2644b817) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x12c651278)) (leaf 0x1822c454831)) (.fork (leaf 0x1d21e438869) (leaf 0x4004047f0fc1f03c060080))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x16fed85ae)) (leaf 0x1822c450841)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1822844e899) (leaf 0x101dfc260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 26 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 32 6 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 48 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 29 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 43 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 35 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(low h 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 54 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x109e0c264)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1b21842c849) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1816fb2a8)) (leaf 0x1d2344648c5)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x13365f4bc)) (leaf 0x17a2d452895)) (.fork (leaf 0xda1942682d) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1c237c50861)) (.fork (leaf 0x1622444788d) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11f63746c)) (leaf 0x1762bc5582b)) (.fork (leaf 0x1c218428821) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c69897)) (.fork (leaf 0x18a25444885) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1546a1540)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0xfe1e43b837) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x113e2043e)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xfe1842f85b) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021fc3c841) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x143856)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21bc28831) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x107145) (leaf 0x1da394718c5)) (.fork (leaf 0x111195) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x129e4c496)) (leaf 0x1822c4568a9)) (.fork (leaf 0xd219c24829) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x14e8ec)) (leaf 0x1822fc5e841)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 31 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(prev h 46 7 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 34 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x10de14426)) (leaf 0x16a29442825)) (.fork (leaf 0xfa1842e85b) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x18c711620)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x139e6c280)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x18210418821) (leaf 0x400708de1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x125e44274)) (leaf 0x17a2b45282d)) (.fork (leaf 0xde1a433863) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23846c899)) (.fork (leaf 0x14e25c47887) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14b866)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21dc3a869) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12e82c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x119e2c26e)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x110a1f))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1aa34c49853)) (.fork (leaf 0x10e21441803) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14ce9228a)) (leaf 0x1f22e44c839)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x114197) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x13d84a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf61bc35863) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x151872)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021f43d875) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1822844c821) (leaf 0x105603262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 82 [90, 66, 18] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 39 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 33 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 30 2 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x106e06262)) (leaf 0x1c629c528a3)) (.fork (leaf 0xf21642b849) (leaf 0x1e23a458871))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x179eec2a4)) (leaf 0x10e1c5)) (.fork (leaf 0xfa1ec3685d) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x13065927a)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1b43582d) (leaf 0x64048))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13a2344280d) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x138840)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xc217c2e859) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x14624c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15069928c)) (leaf 0x1822f45d83d)) (.fork (leaf 0xfa1e43a865) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1422644b819) (leaf 0xf25dd3b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x110619268)) (leaf 0x15e2a453827)) (.fork (leaf 0xfa1842e84d) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2b5)) (leaf 0x1da3346284d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13de744e6)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021c43786d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2644a815) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13b846)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xde19c31827) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15224444885) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x14c8e8)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xf21d434839) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1da3345686d)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfb5ef3dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 24 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 57 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(inc h 36 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 45 6 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 27 4 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(start h 2 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 40 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x133836)) (leaf 0x15a2a452825)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x184f022aa)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x134e624c2)) (leaf 0x17e2dc59897)) (.fork (leaf 0xfe1c437867) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1c237450861)) (.fork (leaf 0x1a626c4a893) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x121e3c272)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1c619c31823) (leaf 0x1fe3dc778df))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1b235c64899)) (.fork (leaf 0x3105209411021441004) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x157ea8290)) (leaf 0x10f1bd)) (.fork (leaf 0xfe1dc33857) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf6de625a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x115623444)) (leaf 0x1622a453829)) (.fork (leaf 0x1be1842f857) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021f43c841) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x144858)) (leaf 0x1822e45a839)) (.fork (leaf 0x1e21c436851) (leaf 0x820e418829))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x12be50278)) (leaf 0x1822c454891)) (.fork (leaf 0xf21c434849) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x16f6d729e)) (leaf 0x1822f450841)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x1308b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 60 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 32 4 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 47 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x10960b264)) (leaf 0x2c8550a614828c41022)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x154878)) (leaf 0x1131c7)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x132e5e27c)) (leaf 0x1ea2d459895)) (.fork (leaf 0xe21b42682d) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c237c68861)) (.fork (leaf 0x12223c46889) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11ee3646a)) (leaf 0x15a2ac4582b)) (.fork (leaf 0x1c21842c851) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be35c698c7)) (.fork (leaf 0x12a23444885) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x153ea053e)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x10614b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x11361f43c)) (leaf 0x16e2bc53827)) (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3e841) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x14267d284)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1021c437851) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1d2394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x12964b494)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf21a433849) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1922a44c889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1696cb29a)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1f21e42c839) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 25 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 37 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 31 5 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 46 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 28 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 41 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(prev h 34 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 52 7 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10d613424)) (leaf 0x15a29442825)) (.fork (leaf 0xb614c2581b) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18bf102ae)) (leaf 0x1d63346584b)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x140850)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1de1c43782f) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238450861)) (.fork (leaf 0x13a2644a893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x124e42482)) (leaf 0x1da2c45682d)) (.fork (leaf 0xca18c22825) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1c236464899)) (.fork (leaf 0x14e23c43883) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x15e6b5294)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x105177) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17626c4988b) (leaf 0xf8dea3d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x13783e)) (leaf 0x1d22a444829)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ae35469853)) (.fork (leaf 0x12621c42883) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x14be9028a)) (leaf 0x1f22e454899)) (.fork (leaf 0x1e21c428831) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1d239c648a9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12de54278)) (leaf 0x1171b1)) (.fork (leaf 0xf61b435863) (leaf 0x4e01c))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x173ee02a0)) (leaf 0x19a32462845)) (.fork (leaf 0x10a17b) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1e23bc58871)) (.fork (leaf 0x1c22844c891) (leaf 0x1318b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 26 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 33 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 49 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 44 4 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(inc h 55 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x132834)) (leaf 0x1c629c51883)) (.fork (leaf 0xf21842c855) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1538f6)) (leaf 0x1ae32463847)) (.fork (leaf 0x1021f43a85d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13165b27a)) (leaf 0x10f1b3)) (.fork (leaf 0xe21b43282d) (leaf 0x7c078))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11de34466)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xc21742c821) (leaf 0x1fa3b45e87d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12a22442883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x152e9e28e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1b22844c895) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x13583a)) (leaf 0x1ce2a453887)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2bd)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x142854)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021c437869) (leaf 0x820e410819))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x128649490)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1922a444885) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14d86a)) (leaf 0x1101bf)) (.fork (leaf 0x1f21e43a839) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 31 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 46 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(start h 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 34 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 52 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10c611420)) (leaf 0x1ca2a452885)) (.fork (leaf 0xba16c2981b) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x188f0a2ac)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x136e6627e)) (leaf 0x16e2cc53837)) (.fork (leaf 0xfe1c43784f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1c236450861)) (.fork (leaf 0x1a625c49883) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x13a844)) (leaf 0x17a2c45688d)) (.fork (leaf 0xd219431825) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x1721041c819) (leaf 0x1c23646a899)) (.fork (leaf 0x12e23c44887) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15b6af55c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xee19c2b837) (leaf 0x13225444885))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf7de83ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x11762726c)) (leaf 0x1d22e4588a9)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1c234466851)) (.fork (leaf 0x1021f430841) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14968b288)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1e21c434831) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xa212423845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e25c49817) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12ce52278)) (leaf 0x1e230458891)) (.fork (leaf 0x1d21c434849) (leaf 0x112201))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414827) (leaf 0x1706d95b0)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x10317b) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1422744c821) (leaf 0x102dfe260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 26 3 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 38 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 92] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 48 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 29 4 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 35 5 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(bitC h 63 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 84] (by decide)),(prev h 54 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x10a60d264)) (leaf 0x16a29451885)) (.fork (leaf 0xf216424819) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x181efc2a8)) (leaf 0x1d234464849)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x133e604be)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xfe1c43786b) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x10413f) (leaf 0x1c23746c861)) (.fork (leaf 0x16224447889) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x11fe3846e)) (leaf 0x1762ac5182b)) (.fork (leaf 0x1c619c32863) (leaf 0x2023fc5f87f))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1ee35c69897)) (.fork (leaf 0x18a29444885) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1566a5290)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21dc33857) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3605009912c25044018) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x114621440)) (leaf 0x15229c52889)) (.fork (leaf 0x1be1842f85b) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021fc38841) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x144e82286)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1e21c437831) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12a64d498)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xe21a432849) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3103205409812022443008) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x16c6d129c)) (leaf 0x2023045f841)) (.fork (leaf 0xfe1f43d83b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be27c4b88f) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 25 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 37 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(prev h 31 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 47 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 42 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 34 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 53 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x10e615428)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xba16c2681d) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x158900)) (leaf 0x19a32c6284d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x13ae6e280)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x400708de1b836050060)) (.fork (leaf 0x16a25449885) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x126645274)) (leaf 0x1da2f45682d)) (.fork (leaf 0xd219c31847) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23644c859)) (.fork (leaf 0x13222443885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1616bb296)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1f22043c877) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0xfa5ed25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x11ae2e26e)) (leaf 0x3a0580a914c29044028)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1b634c49853)) (.fork (leaf 0x14622c42883) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14685c)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x12f65727a)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61ac3184b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19a2744888d) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x176ee62a2)) (leaf 0x1ca33462885)) (.fork (leaf 0x1021f43d85d) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023c4768b1)) (.fork (leaf 0x3403005089e13826048020) (leaf 0x105e04262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 39 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 33 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 30 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 36 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 56 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5360a681a182ea39720a6c1a1029b06ac0a6c19d029b391c0a6ce49029b38f40a6ce3f029b38bc0a6ce1b029b38540a6cd251c2d003e007814d834a05360d4814d803205360d3814d83460536785814d820a0536775814d9e12053677a814d9de60536738814d9d060536749814d9d46053675c814d9da60536759814d9d6a0536754814d9d560536750814d9d220536740814d9cde0536733814d9cd205360a681ad8f8e33da082c019020b0684082c175020b0694082c1a9020b068c082c1a7020b008c082c105035b067c0d6ceb7035b391c0d6ced1035b39740d6ceed035b39c40d6cecd035b3a0c0d6ceb3035b3a4c7514019803206b60d38ea4803300640d6c1a31d2900660d4801980323a120d4c1a5035306a473a41a5834a06b60ba8e5e834b06840d2c1a51c9906860d581a1834238c20d5ce29035705cc715419f9db6067e0cf8ed8801f003c0d5c1a70357068c0d5c019035706a40d5c175035706940d5ceef03573bc40d5ced903573b6c0d5c02303573b440d5c10503573adc0d5cea503573a540d5ce85035739d40d5ce5f0357392c0cfce3d033f34bc71f41059db6041676c81059d5204166a28eaa80473b6c011ced900473afc011cd4b1d81003e011800f8352003e00c800f834e003e0d1800f82ea003e0d0800f9daa003e76b800f9d7e003e760800f833e003e72f800f9cea003e742800f9d2a003e752800f9d6e003e75c800f9d52003e755800f9d46003e749800f9d06003e738800f9cba003e00781059c62041672381059c7a041671f8105820a06ae3bf8cf4801f38a4007c00f1c55067e0d2819f8342067e725819f9c9a067e71f819f9c62067e0478e2a8047067c011c1a70047068c011c019004706a4011c17500470694011c1a100470674011cebb00473af4011cea900473a94011ce9500473a14011ce73004739d4011ce670047397c011ce4b00473934011ce3d004738cc011c0230357385470d41a982ea06a60d48e6082eb39540bac1751cad067e0d3819f833e3a9a0d3ce99034f000c74d419f8346067e0cf8e9683473a240d1c1771d15067e00c819f833e3a1a00cc1ad003306a400cce77003339e400cce670033398400cce550033006472b419f833e068e0d68e7a833f068c0cfc19f1cc9068e0d381a38346394a0d3c1ab034f069c71d41ab835e06ae0d58e26835f49440d7d24f1c2506b60cf81ad8352398a0cfc1a3033f067c72841a3834e068e0d18e38834f06ac0d3c1a71c4906ae92781aba49a38420d4c19f03530694727419f8346067e0cf8e368347069c0d1c1a31c45069e92681a7a496383a0d2c19f034b068471a419f8346067e0cf8e208347492c0d1d2491c1906860cf81a1833a387a0cfd249033f491c705419da48e06769228e0883330664900419ba3fe066668591fa8017002c8564197801642aa0c9c00b2151063600590a683174294005cd0321410026004800b9b3e002a0c4c0090313367400540078012001e6cd800a800b0014003cd97000d061e00281879b2a001a0c1c0050307364c003417f801205fe6af800a80070014001cd41000d000600080039a7a000a0bdc00102f734ec0014179800205e669c800282ef00040bbcd37000505d600081759a66000a0b9c00102e734ac00141719a1a05c66828d1c82df342c0b7cd031a3505ae682816b9a1a34620b0cd0302c3342c68b415f9752002a0aecba3001505665cf800a82af2e7400541519732002a0a7cb97001505165b5800a82872d94005413d96ba002a09dcb59001504ce5ab800a82572d54005412596a6002a091c00b02472d440044121801604865a78008823f002c08fcb4d00110476005811d9696002208dc00b02372d2400441178016045e5a38008822b2b4c0034113959e001a088cacd000d043e5658006821b2b24003410b958a001a083cac3000d03fe54f800681fb2a6c00340fb9532001a07cca95000d03d6548800681e72a2c00340ef9512001a076ca87000d03ae541800681d32a0400340e7800e039e53f800481cb001c072ca7d0009038e00380e394f6001206fc00701bf29e400240dd800e037653b800481b7296c00140d9918e000a06bc8c300050336406800a818f202c00540c58fbe000a061c7db000503063ec8002817f1f5400140bd8fa6000a05dc731000d02e63978006816f1cb400340b58e56001a059c725000d02be38e8002815b1c6c00140ab8e32000a054c6ef0005029e3748002814b1b9c00140a38dca000a050c6e30005027e35d8002812b1ad4001408f8d5e000a046c5010011022e27f8008811313f4004408789f60022042c4f90011020e263800881031314004407f8986002203ec4c1001101ee25d800880f312d400440778966002203ac4af001101ce255800880e30024038c4a9001501be004806f894e002a036c00900db129400540678012019e250800a80cb0024032c49f0015017e219800480b310b4002405387f20012027c3f3000901361f1800480930eb40004047849a0002022c2470001010e0d680088083069c004403f8342002201ec177000100ee0ba8000807302fc002403381720012018c0b7000900be05a8004805702a400040278002009e053800280430004010c0a30005007e000801f813e000a00ec0810001006e03e8000803301d4000401580e60002007c0470001) (q (ReplayFast.packedGroup 6 0x148ba4245913e091214ac4e309710a4e6308d0e85232be40b5428f95ba0a3e573816a839b23e40e6ccff039b0c040e6428d819e0a363a4828d8e860a2e0b18289812233ca13bcc5f04ef380462d4261998e098655d8c6084b7001c12dcbb704ed03e617d80f9860603e612d80f984c203e2143c08302dd09ee02e827b8da233ca13bc9ff16bd099e1358cf884c3046c130ccc104c3303c130ccfd04c3309c130c26704c33184130cabb04c3098467a42679982099e607826799fa099e613826784ee099e1338c6684ef046c13bccc104ef303c13bccfd04ef309c13bcabb04ef098467a426796fe099e1548cf881f3096c07cc30301f30bec07cc30101f30ca407cccc101f333f407ccc2701f309dc07cc32501f30aa407cccf901f303e4133cda104cf2e14133c27b04cf31a4133ccbb04cf2f84133c5130b0103e667e80f9984e03e667c80f9846a03e666080f9981e03e663380f981f2099e0b8826798d2099e65d8267979a099e5f08267956a099e683826789ce099e2c0851281f3330407ccc0f01f333f407ccc2701f3319c07cccf901f3212c07cc0f904cf2524133c8fd04cf3304133caad04cd03e667e80f981f20a1e07a828792860a1e0a28cb4810b0214143c0890b010a160c882858fde33da141c0b302d509fe07e816a84ef0ca413bccc104ef303c13bccfd04ef309c13bcc6104ef318c13bc27704ff09fc131428191f60a06063894884ff09fc140ccf905030a9c140cabb19e909fe660827f99fa09fe613827f997609fe5c2827f971a09fe13d827f97c209fe2c0851284fb2bb40b5427799fa09de6138277981e09de660827798c209de635827798d209de13b827d84c233d213dc23504f72dd40b8427799fa09de5598277955209c60b5827191fa09c63af894684df08d4136c84b02e1099e0b5826795da099e6358cb884c30a9c130c2ad04c333e4130cc6304c308d412fcb7504bf2dfc0b8425b92a6096e680825b85f633f212cc51304b309742bc425795da095e56d8b3e84ab299c684425389d2094e275825399f2094636b8878849f114c127cae50c3507160e28236849b08fc125c205049708340b74249819e2482123ccf5048f1d7c123c73b0f3909164528245841209160b88245831205ba11ec7490f2d08d667e8235907e08d647d89488467343c119cc61046737f462f422d8712341a115c2a91a0108a69219252844f49049294001800244d2111c0012265087e0009130843b00048974105820a3f8a10cc1051fc1085e0828fde842b04147ee4213820a3f6a007c00f1edd040e0818f5a840f040c7ac420182063d5a0ffc1031ea907f60818f5282f305e479941fb82f23cc20fcc1791e5d07de0bc8f2c83eb05e4795401980323c820f9c0191e3d035606a8f0283e30354780414d829a3b2a0f7c14d1d9103460688eae83db034475641a7834e3a7a0f5c1a71d39068e0d18e8e83d3068c7464147828e39fa04ec09d1cd9079e04e8e6a82eb05d472d41e582ea39620d5c1ab1c5d078e0d58e2c833b067470e41e1833a386a0efd2451c0d07766868c1883b3341450141d79a1617b20eacd0b0b61074e681839481df03bc0e9cad902d5074659c81d19676074607781d19bf205aa0e7c6c9039f1b6401bc03719e5073667f81cd8bbe073610281cd84fa0b720e5c4e703930f0c0e4c5130393098c2bc41c78602071e4c58cfe8383303c63141bf96fe318a0dacd0f036b25740d4cc2718b9069612c8236834314940d0c52d02dd00068948001800244aa082cfd5020b05ec7eb401981aa006678380198032041206ac14d01ab03540d0401981aa006600c8ed2829b03440a6c14d1d6103560a680d5834a3ad2068cea901a33aac067c0cf01a333dc068c74701a31d4c068ccf501a3034467940cf81aa033e06781a999e606a63a68cf483433b3c0d0cee703433ba40d0c0231d9105360a681a1834e3a820a6c14d0343068c748414d828e05360d08e80828f02740a3c14d1cdd0276733809d9cd2026604e809999ee0266383809999e60262007c103001f003c7ae41039e9e040e0bf8f50801f003c081c01902070694081cf4b02073cdc081cf39020706c4081c14702073bac081ced102073b4c081cebf02073b04081ceb302073aa4081ceab0207040c0d4c77d19e9051e0bc8147801e051e0a681478342051e0d18147834a051e0d381479e96051e0d881479e9a051e7998147835e051e78f81479e0a051e0d481479cde051e7408147828e06d674881b59d423ad20d8cf3903633cdc0d8ced90363354476d41af9e7206be79b81af9e1a06be6ad8f0e828f05340a3c1a1028f068c0a3c1a7028f3ce40a3cf37028f3c140a3cf07028f3bcc0a3cef5028f3b9c0a3cecf028f06a40a3ce6f028f3a040a3ce91028f3a840a3ceb1028f3aa40a3ceab028f051c0d7c7c319ed06a677a81a99de606a679c81a99e6e06a673381a99cd206a60a481a98f8a33da007c179001f003c79a41799e4e05e60bc8f28801f003c0d4c1a5035300640d4cf2303533c940d4cf0d03533c3c0d4c1a9035f3acc0d7ced3035f04140d7cf05035b3bcc0d6cd571de904160828eea83533c3c0d4cf0d03533aa40d4cd471d5500660d2801980323ae20d2c1a50353069c75141a5834a06a60d18e92834b06840d2c1a91d05003e0a6800e834305340d0c1a51ce1) (ReplayFast.packedGroup 6 0xd020d7c6a719e506ae18381ab938e33f20cfc2a91a1d06460c8819f8fea33da0cecc11068105d667a81758f3605d63cc8175819e05d614281759b7a0d5209cccf502731fb409cc95902731e5c09cc3a502731d141df410994de0426535832a820704e40b0409d84da2522011c0231dc5003e0078019820600660ce8019829a00660688019834e00660d18019828e006604e801982ea00660bc80199c86006671f80198212006667c80198032067e679819f80c238f200cc19d0033053400cc0d10033069c00cc1a30033051c00cc09d003305d400cc1790033390c00cce3f003300640cfccf5033f1b3471e4109833a04260a6810981a204260d38109834604260a38109813a04260ba810982f2042672181099c7e042671e81098032042636c8cf48033067400cc14d0033034400cc1a70033068c00cc1470033027400cc175003305e400cce43003338f400cc01902133d1c084cf37021307bc084c1091d7d06760ce819f81aa067e00c819f9e8e067e0d88ee2833b00640cecf49033b07ec0cecf47033b06bc78d4023833a008e011819f83de3b920cec19f033b05e40cece43033b05d40cec09d033b051c0cec1a3033b069c0cec0d1033b008c7624179835605e60ce817983be05e670281799c0605e60f081799c2a05e66908e16803305e400cc01903e707c40f9cef503e73bcc0f9c1f3083f3c3420fcd571e1d09967f2826584ca3f9a20dc41b083f33d420fc9712081106e157904085ef0bdc8344417882e106e67f841b9a02106e83c841b860641da20bd079082f270483b4415a29e10560c191508823104420accf7082b45fc20ac455230110468c08411857a45fa207d1b1081f001c8d9440da38e10361f091c48817473c205c00923a110169128405870a488a201d20d0807483c0b643ef81360fba1fcc36f07f11006857840193ee42c21ffcc2705250ff64a38cfc87f71b3c67943f99916186a1fbc33f1a010fce1d683f284f323fc13cc27919f90fd60db83f583860b1a1f9c51307410f3667b83cd9a120f360b383cd82d20f3604c83cd9a4e0f321f8d20307e30dbc90242dd85ba33fa1dbc79b19e902e667980b98d5602e63cd80b981720eda1f7c51d04750fb61b48d1287d733f41f5cc4507d71e144a343e984c60fa6289823e87cf3afc1f3c7691d8101ee2be807b80f615e21f2cf7107cb21347b943e3909234521d0c3a1047d0f8627583e189de0f8668783e19716341a1efcd0907bf29441efcded149d0f763518cf287b70c041edc2fb07b70c0c1edccfd07b3309c65d43d799f20f5e5c28d0e87ab31ec4d3422d870208b6691822c87a705d404e436da15e0db650090b086c3431c1b0d0c906c30d841b6c36d1a250f4668783cf971209da1e6ca53079b27d467942e585ca3402018ccf7006333fc018c12f006305a4018c2d900630b7c018c5e5006300c40b043af875e0ea21e0c44b0783144c30f43bf8ebe0ede3b3816a87630ec41d443b584720ed66b88240876702641d9c09b075109961328d0087630ebc679426984d20ec6289823a875f34241d7cdb514ad0eb645283ad841e33fa1d5ccb7075737a465e43a994a234221d2c79919e90e8e2be83a38af20e8e04383a380f605ba1d0cd2904750e7e5c6839f970a16021ceccfd073b25241cecdc312810e6e048839b836e08da1cbc36f072f172413b4395853a33d2129ccf904a71b5c129cb8910f104d6273813584a6341a097c12f026b04d40b0439394560e4e51a8d1482c7026c0b14391954e0e46558816a81eb2cf407ac0f516710e3e67b838f82ca0e3e6a1816682db05b41c7cc3519f90e36535838d94ea0e2e1d18d08871333d41c4c6d707132b043cb438781220e1e2258162852b161c14ac34d05290e1663983858bce33fa0e7cc631a1d05b6614816d8b4a343a02ec16d19ed00de3d08cf4805f33cc017c02f006f00e401bc03700bb073c02ec05d19e90e0e62d8d0e86ff23e41bfc8ff05b70b6c67f41a5837206921bcc45506f3112c1bcc45106f32ce41bbca6b1a110dd617983758896186a1b7c58b06df3054687436599ee0d960b38365857e08ea1aec1b906b7024418d4359868a0e8a1abcd0f06af2e0c62d435582c633da1a8c517046d0d2667e834991f20d264df89488383343c0e0c96b03810d0e1bf8d0686832f4c1a0cbcd02e10cf65f0833d97c605c2136c83f04d90cee538833b94e615e219ccb39067337ec5a0433593ea1a8a198c65706630b8c198c5df065f188c197cd910c410cb61de8578837b06f4196c82d19f10cae131832b8a260cae335857886530b1c2c0426f99fa09be1378948864b343c192cc0f064b334c62d431b85e20c6e131831b8a2608da18ccd0f063333140da41a99a1e06a666381a886230c448b041898312470218bc31122c50c561889164862706248e14311a2b60c460c3915c831346ec0c4c18923790c3e2f2830f85c6188214bc29722f10c3614b917a85f30a5c8be42eda3160bb6236918c85d7478c175c53323c901ce2bc80738afa01ce03982c685ab0c0419f42d38a26188a165c00709710b1e29382c78a3e05ba15ecae9057b114c68442bb83060aee2c483e8857319ac15bc5110c3d0abe1578d00856b19ac159cc0f0567305430d42ab8bbe187a152cd07054b0e0c152cd89070d0a8620a82a18812058214bd173052f))) (q (ReplayFast.packedGroup 6 0x3f1c0f241e39f8a07920a3c14703c50fc67e081e2828f3f0c0a3c1471f4d0f4e7d58147828e3e3218bcf91028f051c7ba43159ef2051e0a38f628627051c7b342079e8a081a188cf43040d08067a0820083ff0c440ff41a79e7a07fa0a3c147034d0c460a38f3e83f73c740fd430d9e3607ea0fccf1903f10be678b81f883ef0be40fb41a39e2607da0a3c1a3028d0be678a81a383463bda0a6c1a31df5008e0a6802283df07bc01141a39dba068e0d18ec282f305e41e94227a47a089a17bd23f044d077e70181de852f38140ef4199833210d20cdc19b080506660cc84368337066c1f8426584ca110a0c4c189081509961328444831306242064265852e0c4a0c4c26503110a5e8d7844c84cb46b420742198432115a10bc21708b1085610a84108433086417c4217842e0c3210ac215052d086610c9170842f085c8b74215842a45b210cc2190629085e10b8316842b08541884219a29a116a10bd14b08b908568a484148427118c21d41fd88ca117a0fac46708c107b623a847283d70bdc20b4105820a10fa0f4c21908dd079e10b847083cb085423c41e3842609920d3cf3b03f9051e78881f481a3051c06841a3834607b20a3c147034d068e0f181ea828f051c0d141e383d2078e73e81e383ce078e72081e483bf078c0efc1df1c310b9655c8d06845348ec114c22905cb48dc172d23305cb089c172d23f05cb36b491e42af85ca0abe67f82af93260abe67b82af85e63402151c2af054733d4151c95f054733f4151c97b0547343c151c97905470a8c67c40b9817233d21f5cdc707d5073617881cc867f208419f42b186020ac214ac00705290e5e1f0839684c3098468744c1819e1d5a0e4c66f0391072e33381ca82e70f845c8404b82e6012a16fc2df19fd0b6616c8cfe85330a6467e417b82f6233a25fc98319fd0e061c08d06897b250c67e44bb98ba343a25ccc651a1d12de4a58cfc896b252467e44b3928a33f20eac16d03a912c652a8d08800b001456b44af949e3422004c009175512b60bf88168957000c39a42d785ae33fa254ca531a11129e52b8d0882ef001c5af40b182ee02c2252c88119f1128e2ec8d0e84ef09dc68744a190f633e224fc88319f1126e43c8cf8893321f467c44978fa233da248c6ab19e5059e0b38cf6824f049c67a448d8f2e33d2245c79f19e9122643f8cf882d305a467b43a7874e34220b2c16519ed121e3ce8cf4806b00d4679402d805a33ca242c1770e45031e0ae80c6848b0844122448384c6120e2878236890308ec240c23709030834240c205090301d40b7406980d212063668cf488ff2934684447d970211f65bb81708307060c547414597ce05165f28d14818f0514063447b99f211ee4a7847b84da22020bcc1791c8509961328fea88f309947f6441b8836411223bc41b208d0bde17b906c88eb0bdc8374417882e41f2239c41720fd105620a9154882310448c2440f881e46da206c40d2395102e20591d487e30fc490444038806484a202c405244d11c61328fee88df09947f8446d88364122235c41b209511a620d904c88cf0bdc838446585ee41ca231c2f720e9118620b908088bf105c841445d882a455a22dc41522b11166208918688af10448c4444d881e46e2222c40d2399110e20591d6887f09947f9443b882e421221cc4052451006600c8f6c886f0fc4905443588064852007c00f1f0d094667c825192d20942219c5df0867144c219c6530c4510c66878431957610c64ae8c60885f19fc217c6791a29108e6618422838333040e041c59052071641081c599e6071604881c4885b3234490442b830a10ae55b8cf483830ab40e0c29d03830a9c0e0ccfd038333e40e0cc2703810cfe416833f90520cfe144831a83e7268c0f9ccf703e707cc19fc601067f183419fc98d067f33fc19fc0f9067f2aec19fccf5067f061419fc263067d10a661381ce884f1b4c213c6c31a2907860f08cf286072e14181cb8d0af10ac617d82b186060ac667e82b1984e32e2063c0c702e107ce4d181f39a1e07ce0f982b189ce0ac614f82b199fa0ac615682b199ea0ac615884278c02109e0cf842799f2109e30484278c16109e3068427991a109e64884279912109e4d08427931a109e67f84278392109e19584278852109e1e384279b8a109e5528427955e109e59e842795da109e0b5842791fa109e39d892083e7343c0f9c29f03e733f40f9c2ad03e733d40f9c2b103e718040f9c19f03e733e40f9c60903e736ac0f9c60b03e718340f9cc9103e7335c0f9cdc503e72a940f9caaf03e732340f9c9a103e7268c0f9c98d03e733dc0f9ccff03e7177c0f9c42703e710a40f9c92103e723f40f9c8fb03e705ac0f9caed03e70eac0f9c34103e72dec0f9c1f3085733cc215c6c908571e84215c92b10f907ce67b81f383e610ae048842b967a10ae0c7842b82ce10ae161842b84c60cfa214ccf7085320a4214c239085333cc214c2cd08530244214c16708530ccc0e2442799ae109e3a484278e76109e146842799e6109e0b58427831e109e0f98422847320a411cc821047320b411cccf30473024411c44258476109611b842583860912211caed1679107e47d8920871b09cc441430799fa0c1e48383078ebe0c1e4ac894683e729ac0f9cd0903e7024c0f0ca6b03c30e340f0c3451a1106c641581b19036) (q (ReplayFast.packedGroup 6 0x145e28b8578865b139c19645ada33a16b20bfc17f034114a61a485288b6b43242dacd87218d0d4e857835386a642c22d9d0eb0b6744fc2d9d10908bd16c677a85b18f623bca2d7cfff202d09167d28245848a3e8a2d6c57f09e516ae87e85ab9b1a43ea2d4caff0b531f9459e45a782022cf22d2d0af0b4b27e485845a396e6168e5bd817086cf43241b3c367218d16864a78cfc8b3b33e42cec94f0b3b11ec2cec26d0b3736ec24f459599f2165624485959ba6126a2c9c08902dd164624f85919baa1262070c0e102c1163655a858c8b1f26f42c7cc270969162e80b858a8b1b2e240d4458b8822162e221818c88f307ac23cd0f108f3443423cc46108f3103c23cd0ed08f3442423c4589830e05aa2c1c4ed065915fe8c5857f960246322bbc101197109fe42d85768227044c13f457790aa05c22baca670aeb2ad459c4529860233fa290c5290a4314840b745738f6615ce3d5816a8ad315a4680428b8e7e0a2a2b8c5171a1115b63d2856c8adf12f42b7c0bb09690d1e8578347868e42c2107cfa5041f083c7d1456d8f5234522b5cd4f07ed15a613185698cbe0fda05ac0b50ad10f8e42183e28ad302cc1fe428d851a15a63a18cf68acb22942b2c89f02e1158e55d8378845b08b468345619a1215861de854a8abf04042a1455d82022cfa2adc25d0ab713b42c2455999ee156637c8559892e15663d485598f5a05aa08cc1190ab31b6424641d181fa07422abcd070aaf0ef41a145558c0615562fd85808aa713b4683455199ee154656e85518226125a12cc66904b313b412cc3c304b10a263a182898e920a261448cf68a9f38f42a7c0611c7d15167fa854584f23fda248c513092319a4248c3c300f50fb68f283ed8342478a16fd0fd05bf43ec16fc54505bf28b468a409599e6025635f8095806e025604a849083b73dcc0edc1db1ee109d667f8275840a09d613a82de86bf0d7c1f6427d8e9209f6365848c82032bd413e40f7820203de07b81608a7f0dbc29f417f82fe0cf22a6c07f02dd14965c485258a4a0c0a2a5cd090a97025c1ac45498e02152653684848a8f3bd42a3c1371de5151687e8545947243ea1b5d0c906d70dac8634543967e150e6f98b3a86b30d64684427f816e09fa0a0c14103ad12466798491835e12466da84908a83309c1fe453f991a186a29ecc110a7b2df429dc9f302ed14e6268853989ba05ba29bccf90a6f2e1c1284535975a05c2299d1e50a670cf48f14531813214c604d8531812214c219ac33519e514c61ee853193ea3422292c3c31a0d0cd636583348a034794280cbdb23c513fe5b8817084b7304412dcb7904b513f61a682ca8283050418f44fb810e160227cd13f09f3117c27cd10709ef43f427bca3321f513ce86d84f3a1ae13ce23b84f289eb308c0e744f3a1e613ce87784f3a21613ce88384f388c211e622f8479a28211e689f847988f213ce23684f3a346119a278c2cd02cd13be2ef84ef868232ea275c5df197101a660983be80c30184034c06919e513a606484e981a6058207dcb3b01f703ec0e844e5855e13964d0823a88431084272cabd1a1d138619d84db878e341a26cc6ff1a2910568739104881f42d486641eba16a434a0c5c1eb03150fc6809841487a7404c2074147828e3fea18bc3f11ff50c567c78fa8829b05347d743139f1e3eba0ffcf651eed069e7b28f7c8347068c0d34147828e07de1e9814d862e053618a814d862605360a681fe82f30abc4d2414d829a07da068c17901a107be0bc81ee804705e401144c582f213120a3c179028d0f4e0bc83d2862f05e418b431582f20c52189c179062507fe0bc81fe83ef05e40fb414d82f20532267cb05141513365f488f4899730f43ad44c998f6306a191c3230bf10f2e2a083ca873315041cc42218a820882263c5b90b6d05062f885ee81ab17c40a0402380460352262c0231df907be0f784c481a3034477c44c581a23bfa0a6c0d1029910e621c9230898710e49174199a3da0662234d1ef08d111be8f6846884cb09948f0446788ce478210cc21908dd11e610c919888cb11948cc4001a2220002231d11108c511de887846288eb437c87b4473a1ba43da22ed0df21f1002e00590c488af002c861443f88ba430a109c43f042510ee21d845688e3402c811440da0164092082cfb902090c367dc840c801f003c7d041fb801e3e7a0f8c1f103f5035606a830c81a3034476f446ba46648e20efce1703bd0a5e70b8296831306248ef4217842e11aa237c217233511b610b9194842b08548c8446b842a465a068c0d11d89008e06880228873487c21c4405a43610120ccd1f9033111a68fb8198833747d40cd4265a3520992233d1a704c908668a2821888cb450c10c4001a24e0002231d1250001088e891822288c34484111421fa23e087a22fd11d043d087688c821c8017427c005445da13a002a0cbd09b032d116e84c81968327425c0c94459a12a064a0c6d0910319062e846818a8427419c1094457a0ca084a0fed06303f9113683081fc83eb417c0fa4445a0ba07d20f6d05b03d9110e82c81ec83d741540f5443fa07e11a221dd03d08d110de81d846a886b40e4235441ba06e11b220bd03508d910568198476882340c423b440fa05a106a082cfd1020910367e9810483d33f3c0f4440b9f9a07a20f3cfcb03cd100e7e481e683cb) (ReplayFast.packedGroup 6 0xbb68d182eda34a0bb68ce82ed85da08520cdc19b0bff46842ffc18923d1005e679801783be005e00b8296840308042ff45b3a1a216ce2d984668c1b3e94306c8931f45119e8a084678432119e23684668c071d140b544a18942180e6e784988bcb2a8c2f2caad02d5122e687848b8536122e153848b99fa122e2188cf486a7370c245434786a60d1e1a38cf288cf468c233427f9ee609fe13f8f7081131234044c0890749169624685a581660e922a2cff50a8b3fdc2a2c5450b4b240467f41919e7206460c88f36896733f4259c4b7096737a425944f3867a32ca23cca6709e50f4628e861a874f11a41d3d1a1031102f667a80bd8ec602f605e8036871b210c1c6c849071b0e4c136438b838a0bba0e8d1f103a30bac237417599fa05d647c84b6819b06dc066c205048500c601880cd99ea03364b480cd94e6033617980cd8cd6033653880cd94ce033668480cd8a2203366f280cd9342033664480cd88f2033613181d080eb33d403ac74300eb1fb4246404d931a33fa018c66b006307ec018c2f3006329cc018ca710063299c018cd0900630ae4018c511006300c4026c09b009b0cac026c263009b0c6c026c075009b08ec026c03f074500c617980318cd600c60fd803194ce00c668480318a2200c630d80318a7e00c615c803199ea00c655b803192d200c64cf8031931200c6018804d87a20136199804d94ce0136684804d8a22013633585a4806329c4018ca6700633424018c51100630cfc018ccf500632adc018c66b006325a4018ca7300631b5c018c031009b0264026c093009b33cc026c27d009b1d24026cb31009b0f74026c479009b286c026c38d009b171c2bc403199fe00c61c2803194ce00c668480318a2200c619f803199ea00c655b80318cd600c60fd803185e600c64b4803194e600c636b803182ea00c60b38031871600c61d3803186aa00c61618031859a00c60268031819e00c61fb80318062033624680cd9242033613580cd871a03360c380cd9662033659080cd962a033605d80cd9436033623c80cd83060336066816a8b5b0edc2d6c91707f90e36139838d84d6126a066c137019b0014066ca3b019b16b4066c3e1019b11f4066c33b019b03341c645ad893216b649585ad853e33f22d2c5c7067514c6048853199e614c641485308147028c00241d1813607422a7c26d09311436224835489e7144468444799a1e11e65c4847995820e0a13dc57b04f715e413dc50d058d025e04b8cf283a30d440e8c23b03a300fc13d4089816602260e88b3a80830104044427d84fa33d210bc5a5042f179423c42078bca081e2d285ac83ef16940fbc5e509e504162f2821680d701ac082c54f03ed008e0118206801f003c082430d801e0c32068c06b01a107be03581ee829b01ac0a6c54f0299069e2a781a68623008c18844c580d6131210cc5e5043109962d2826483ff153c0ff44678b4a119a0c4c5a5031111962f2846488db179423642158bca08520a3c06b028f153c0a345ff8a9e3da22fec54f1ed5006600c8f848b4300647c1410d816e0436086816a84f716842bc406184f601860308cf88a9b021c2a645fb86de17ee64085fb870a18822fcc1010bf305ac2fccc71197117de4b585f799fa17de613823480bf299c5a0403d807a017e02f814182820c722f8c0930be311441aa45ef830a17be0c785ef99ea17be55d85ef8e9e15722f6c3e10bdb301427045eb875e17a651885e994523452143ccf5050f25dc2a94083984e32d203ec08300fb01f42c2408981120a1a2f3c2c70b8115c667b85719b92125a2a9ccf50aa71d042a9c6c90919149e04c85278e1a08da27eca6709fb154c08444d58a4e135626a8580821f0644087c185037502c687e80b1946e43ea02bc3c500af015c05840fd968203f61d480fd81fa043e087816a818b03f4062c0c509fb05ac27ecaeb1a2908f626f84fc837733d40ddc6c9047906ce0d981bb837605ba2b0c9f1030509561c28255990a187a0fdc45104a907c633581f18a220fe20d6c5710ac1003e00c800f83f6003e7c5800f9f12003e00781ad9ee206b66b28f72804701ac011c023035b3c3c0d6cf0d035b06b40f845aba22616ae2d591148bcb459c2f2c5e50bcf341c2f3c42122d117968b385e5957245a22d2d1db0b4b14548ec40198032153e7af854f837a3d82035ce3f00d701ac2a7cd070a9f153c2d2ccf90b4b1b7471e406b9c7e01ae2d2806b99ea01ae0358e3c8b4b38fc2d2ce3d0b4b153c2d2c6d919f1003e7c1800e83e313140f84347868e16962d28d068bc31b5c2464245841e09161228cfe8bb7309425d4431984e10c22ecc3850bb3114430f40f79d7e03de07b8ec08baf0e1431145d59a1217562288359877a0d661ac8d088aaf42bc2abc34f21610d1668383458db20d1636483458aae0d161a28cf286b3024c1ac45cd878617361e38b388b93114430d45938356164e31983d88afb01ec2bec5930af9171661881708b870f0c2bc45c18afa17066c4858089c313842bc45bf9dea16fe3dc8ef28aef15bc2bb45bd877e0eda2ddc1cf0b7737c4149452584da149648284b486070f84181416388a2058a181c3030a4b1494270c4e116711426284820d841a08ea2dcc50502dd16de03d84808b3733e42cdc59b0949168603d85a18afa168626e859284df16841374517877a)))) (q (q (ReplayFast.packedGroup 6 0xd4619f86a280bf0aa402fccf900bf2e1c02fc2ad00bf33d402fc6d700bf0a8c02fc05f06a323b41a8c25106a3246c052ccf5014b2adc052c7f70919017e154805f855a017e67a805f80be0296604853680bf1a9402fc2a900bf0ab402fccf500bf1a4c02fc05f014b026c052c2af014b06f41a8405f8552017e67c805f853e017e67e805f8d4e017e156805f99ea017e352805f8062017e004805f8d26017e151805f80be02960de80a5905202961ad8cf280bf33e402fc83f00bf212c02fcd0900bf14d402fc92b00bf210c02fc76500bf1d8c02fc75f00bf1d9c02fc53700bf248402fcbf300bf1d3c02fc77d00bf1e0402fc3bf00bf17a402fc6a900bf03bc02fc3df00bf129c02fc05f014b27cc052c111014b0314052c0a504d91aa615786a9831e1aa6225828c81473424051ccf501472adc051c48d01472c8c051cb1901471584051c3df0147028c1df46a7855a1a9e67a86a785521a9e67c86a78d4a1a9e5c386a78dae1a9e15186a7867e1262352c2a90d4b0ab4352ccf90d4b10c467b46a399f21a8e36b86a38a6e1a862c8868990ba1a222ffc46d0bff08542ffd1a30bfd1a7e0ca86a080130aa4004c2ad00130a8c004c0090d3f33d434fccf90d3f1b5c34fc91f0d3f2adc1db469d832a1a7621583a481db0b0c0b34009855a002667a8009853e002667e8009801203b6076869d877e1a7634e869f95b2342234ec0090d3b0af434ec69f0d3b33dc34ec2ef0d3b0dbc34ecd7d0d3b37941e840098552002667c8009855a002634f800999ee0026018800985de002634e800986de002614f800999fa00266be80099bca002600483b18a3a1722004ccf7001333e4004c84b001320fc004cd09001314d4004ccf500131a4c004c2ef00131d8c004c36f00130cfc004c537001309cc004c8ed00130fcc004c38d001300241d843f39a120fce3b183f3827a0fce60b83f3894e0fce1df83f394620fce51483e28013212c004c83f00133424004c535001309b4004c38d00130d04004c51300130fcc004c5d700111a860c786a18856022234fc2a90d3f33e434fc2ad0861029605280088d3b0ab434eccf50d3b0aa434eccf90d3b2e1c34ec6d70d3b0a8c34ec91d09311a660ca86998856123234acbcf001110c667a8431956e10c228dc51b04951a4e67c8693970e1a4e46f869390420942348c5030d23142c0b7407180e21a46033869188d61a46261869187da11ba346d1390d1b136c89b468b832a0fda344c92b12411a1e28a86879906175a133cb8904cd0a2e67b828b819e0a2a342c29b0d0b0aa4342c1b519f91a0e868868388be1a0e87891068d03177c340c2e30c4519fe67b867f819619fe17983548a530c1429444fb8a0613ee27d861e8c9b3744490411f99fa047e08f864c8b0709ac2c1c5110b0519f60ca867d99b619ee5358b388cf3061433ccabb19e910a666284288cef331c2af467585f619d66138cfc8ce3343c338ccc70ccb2aec1c146638772344a2ddc5bb1a1d01ee03d824a88f3144c2e0433b88f20cea1e0c669078117463a7856089b729cc26d44d98ba213662e5861a883b106420ec41d09b3341c26cc6d719e9127637c84d884f709ec24ec2c7093b363c2c04455831e12721a8c26306a1054665c81519bfe32ca0a7c14f02a3054465942bd857a115622a8cf68cc333d4330c3bf090d197e12582408cbb438c32ec5b521c1196e28885c88cab145432acc7f0bad18c6223861a873b17ec1cecd910bad0b3e1ce82cf8c621262142c05d050b0b3c11d4195832a0a161428cf48ca3177c1ec464d985609ba325ccfd0c971504325cc270c97044c65c464782b232e231ac1ab07ed17b62eb8cb8856b144415a43758cde0dd22a7ccf50a9f2aa42a7c767090d0f1e53583c7878e15f2258ccf909630ea4258c4b10a9f2edc2a7cbad0a9f1a6c2a745b994d616e632f85b984c616e61e385b9858e16e62bd85b98b8216e626985b888d317b459c4189831211a200cc0191f3917f600c8f9a8b4316847cd4023804617f2188c3110bf906560ca8d00850b0a14680403d8c6a00f22f3c6570bcd17c64ad8646812b025467a448b8552122a229c5f119ed07c622981f0868b1b5c1a2458f8b1e33f20b1c2f502c5192614d8d00897312e46874255855e095229fc2af0a7d096e41c825a8c8733cc321c7410c85179e13185e78a26179a16ec27905b9191e60986479566191e6628647970a191e6138c668c8b24ac2c846438d92190a2c8c59119f1190e67986438e0a0f72320c5e30c4518f6533863d8c72341a317c7ed0c5d18ee5c282768a6b2edc29a463989ce0422098d0eb026343b4098c13121c518c60b6863187c2128a317c2ad19e90a4657882908c5706e46794401868e10062008d0888e711cc0fb427384e63402313c215234910c667a84318dae10c64b4807486a70d4c24642838862343a07fc0ff05070a0c25b44a1894233e2098d0e1026316d420741038262040a111c2230c4f119c313d13f043f117c10fc21f0c4f16ac88145418a8233f230cc2a91a1d03fe25a80ff81fe12da308c2a719e9183e67a860f92ee123225cc4b90c1f378c25d430f88820c3a176ccf705db0d54176c05d05db113c097421988ee0866885821988c208668a08219a20e086622f8219a27e086610c82eda2060bb610e82eda27a0bb608282ed84ca) (q (ReplayFast.packedGroup 6 0x33cc085c0910217098c085d00f02171514085c2a902173e24085ccf902170f94085c5a102173b64085c3e7021707bc085c74302173c3c085c2f90217008c085cf7f02173e5c085cfb702170644085c20102173dec085cf9302173ecc085c1e90217401c085d01f02170c34085c4710217409c085c4350217084c085cab702170cfc085c2f3021748ac085c73b0217033c085c031021747c4085c6d7021735f4085c22702170a8c085c40102172624085ccff02174144085c5470217083c085c32302171134085c0d102173eb4085d0030217115c085c1a30217406c085c1ff0217105c085c31502171114085c1e50217065c085cfff021742fc085d01702171044085c4430217064c085d0bb0217436c085c45d02170954085c65b02171144085c2b902170884085c32d0217161c085c1650217177c085d0e102170b34085c46b02174224085c24302170ce4085c4c302170634085c1b702172b64085c10b06fb42e41bec3ed06fb44541bed0fd06fb081c23742558522095667c82559a120956077825585c209561be8255916a095646e825486fb34241bec2e106fb0a441bec54906fb17a41bec8bd07bd0b865d982e1916e0b865e0859c852333e4148c8430523234424f42558bd20ea2110c2ef0443063c110c449051903068c580c18522463205ec7bd19fd028e2cc84a280b3167c251401f803e098a024ccf500932adc024c65b00930edc024c36f009324ac326401f803e01261518049855a0126154804999f2012667a80498dae012634c80498012012614f804999fa01266be80498092016602c80a391f2028e47d80a399fe028e17080a38c6a028e1fb80a38602028e66180a3867e028e05180bd956e02f622880bd8a2202f632d80bd876e02f615c80bd84aa02f62e380bd925602f649880bd8aaa02f624c80bd963202f65c084f281470a8c051c2a901470ab4051c29f014735f4051c0090147007c051c049014733e4051c33f014733f4051c031014733d4051c6d701471a64051c059014723e4051ccff01470b84051c63501470fdc051c30101472454051c8fb014723f4051cd0901470d44051c0a3017b28bc05ec391017b088405ecb230ba1028e47d80a399f2028e67a80a38dae028e68480a386a2028e3e580a387ee028e47c80a399fe028e47e80a3814602f61c880bd844202f61db80bd8ba202f64f880bd925602f615e80bd895202f624f80bd879a02f604c80bd915e02f615f826881472c8c051c3df014702ac051ccf9014733d4051c6d7014731b4051c0bd01471f2c051ccff01472adc051cb1901470edc051c005014724ac051c9310147028c060c13701831efc060c49f018332cc060c7c1018322bc060cbdf0183133447940bd817a0306060800486a333e41a8c47d06a312641a8c53b04d90c8e0f38321841e3eb2167d0db059f43cc167d0f5059f4384167c5b521a9088667a8221872216f202cc04900b333e402cccfd00b333d402cc6d700b31a6402cc03100b30abc02cc63500b30fdc02ccab700b30edc02cc76300b30164110c36f04433794110c91d04430294110cb230443144c110c61b0443175c110c62304431724110c44104430224110c2cf044314c4110c31b044308ec110c03f04370b0410dccff0437011410dc08d043733f410dc6370437075c10dc5f504370c8c10dc22104370c8410dc31d0437008410dc21b06a30eb41a8c56506a330c413742cf855e0b3e2e482cf9a120b3e59182cf99f20b3e67e82cf917a0b3e45982cf87520b3e1c6859a811333e4044c12b01130fcc24c4059867e2482024ccf9009333d4024c6d700932adc246401f8546007e156801f8552007e67c801f99ea007e36b801f8d32007e004801f9afa007e14f801f84c6007e67c801f99ea007e36b801f803e012655b83b6803f33e400fc515003f017c00fc031003f33d400fc6d7003f33f400fc089003f0dbc00fcc87003f313c00fc13b003f0dd400fc2f3003f2adc00fc623003f172400fc61b003f123400fc059003f2c6400fc3f7003f06ac00fc01f00931264024c93b009309b4024c14f0c6d007e28a801f99fa007e67c801f87c2007e2c0801f8af2007e319801f810e007e023801f8092007e00f82cf92760b3e0a7826c803f33e400fcb77003f1a1c00fc515003f1b5c00fc49f003f22c400fccf9003f1b5c00fc49f003f33f400fc531003f09a400fc237003f0b0400fc03f003f33fc00fc1d7003f23e400fc565003f17d400fc2cf003f088400fc3cb003f0df400fc21b003f007c1e4408999f2022628a808980be02264908089855e022647d8089925602264938089926202261fb808989320226294808988fa02266fd814e80bf098c1c540098552002667c8009855a002667a80098dae002615180098d4a0026004805f80be02260448351956e0eda044ccf50113246c044cc090a6d017e67c805f99ea017e36b805f8d3a017e018805f855e017e02f80898e7602263a78089851a022615e808999ea02262258089956e02265a1810080bf33e402fccf500bf1b5c02fcab7076d0026154800999f2002615680098d4a002601880098012017e67a805f8dae017e14f805f99fa017e151805f80be022634f808981120d461a88693867e1a8a1a8c2af06a3112c146408999ea022667c80898062022636b8089956e022604483518efa) (ReplayFast.packedGroup 6 0x94e1f082538392094e28b82538af2094e684825389b6094e570825384a609de4c68cfe84a72ce4129c19504a7343c129c0f907ed042e304810b8112042e683810b84c6042e0f9810b8c16042e151810b8552042e156810b853e042e0e5810b865a042e67c810b99ea042e67e810b9a12042e31c810b95c2042e59c810b9686042e0ca810b8c5e042e146810b99ee042e4d0810b867e042e216810b931a042e576810b95ea042e47e810b99fe042e0b5810b8216094e0c1825393fa33ca128c3e104a32e1428b4221934608860768cf6835b0af40d6cae10359013607c804c819733dc065c0cb070d03b60c783f681130224076ccf501db0014076cd0f01db2b04076c2a301db09dc076cb8901db33e4076c29b01db33f4076cc2704c10296693816881130014044c2a7011333e4044c2a30113343c044cb8901132ad413b404986de01266078622804706541fb4009826e002600383ec800b0aa4002c2ad000b33e4002c431000b0ab4002c2a9000b33e4002ccf5000b1b5c002c00500130a8c004ccf7001300c4004c69f00130024011c74f00471cec011c2af00470a34011c19300470af4011cab700472d0c08040098546002615680098552002667c800999ea002636b800999ee002600280098062002634f80099afa002614f800999fa00261618009867e002615780098012008e67f802391f2008e4c480239242008e1b7802384c6008e28980238a62008e32d802387ee008e15c80238a7e008e2eb80238c46008e18d80238476008e15e80238882008e01f8023956e008e0528023876e008e10d802382760222004c2a9001333e4004c29f001333f4004c2ad001333d4004c2a300131b5c004ccf700130014004c03100131a7c004d02700130024011cd7d00470b0c011c2af004747c4011c22100471a34011c4010047403c011c54500473e24011ccf900470f94011c5a100473b64011ccf500470f9c011c1ef00473c3c011c2f90047008c024cf7f00933e5c024cfb700933cdc024c20100933dec024cf9300933ecc024c1e90093401c024d01f00930c34024c471009310d4024c21300930c8c024d0030093406c024c417009307f4024c45700934224024c45b009342fc024c98900934144024c44500931164024d0bb0093436c024c45d009333dc024c54700930344024c1a3009307fc024c31300930cfc024c031009348ac024c2af00931b5c024c2270093098c024c20f009314c4024c8b3009322f4024c8bf00930fdc024c3150093094c024c49f00930944024c30100930794024d219009320fc024c04901db2e04076c47d01db11ac076cfff01db130c076cd0901db444c076c53301db02c4076d01701db11bc076c41101db110c076c18d01db42e4076c0ed05c3081c170cab705c30294170d0e105c30edc170ca1d05c31d8c170c38d095103b667b80ed889603b607683c0844333d4110c6d7044333dc110c69f0443098c110c513044314c4110c23b04430884170c44b05c313c41e042218476088667b82218d3e088667a8221956e08861fb8221876e08861b28221858208863af8221857a088622882218c46088611082e19a120b861b7856085870abc161ccf9058733d4161c6d70587268c161cde505872684161c98d058733dc161ccff058700c4161c26305871a7c161c3f705870cfc161c51305873244161c2c305c310b4170c53105c323f4170c36505c31144170c44b05c33424170c22105c32adc2b042c399ea0b0e39d82c38e9e0b0e0c98220857306ac1fb427b9902175a110ccf504432adc110cb43020105d613181758a2605d62db832a800b0aa4002ccf9000b0ab4002c00502eb10c467b4137a3ca04de2998137992e04de64e823482170e84085c2c107ed007e4c58cfe800b0a7c002ccfd000b0ab4002ccf5000b0aa4002ccf9000b1b5c002cd7d000b0a8c002c01f000b033c002c73b000b1d0c002c74f000b1d24002ccf3000b3224002c2f3000b0cfc002cab7000b098c002c091000b144c002c10b000b1a74002c3a5000b114c002c635000b0174002c7e7000b2c64002c7f7000b2c8c002cd09000b0fdc002c221000b30cc002cc93000b05ac002c137000b33fc002c175000b1ef4002c843000b2124002c5e9000904de67e813799f204de09b827b857e09ee161827b800a09ee1d0827b8c4609ee517827b945209ee518827b85c209ee1b7827b87c609ee1a8825591f612ca110c91307f9042e156810b99ea042e00f810b8326042e55b810b8e76042e154810b99f2042e018810b853e042e67e810b8ece042e3be810b82160886684822181de0ce20c9c2f30327063c0c9c44b0519042e156810b99ea042e00f810b8e92042e679810b9912042e179810b8012042e289810b84c6042e048810b998e042e90c810b8216064e11b81938386064e1d081938736064e3a78193853e064e67e8193877e064e154819399f2064e19f81938e86064e06781938dae064e6be81938546064e32d819388a2064e15c81938bb2064e2e3819382ca064e27d81938aaa064e13d8193859a064e0d0819399fe064e6fd8193937a064e47c81938f7a064e25f81939966064e21281939276064e5c0849882171a34085c2ad021733d4085c74f02170a7c085ccfd02170efc085c77d02171d94085c76302171d9c085c0090217144c085c7490217))) (q (q (ReplayFast.packedGroup 6 0x17e7c4805f8bfa017e67c805f99fa017e1f2805f9efe017e7cb805f9f6e017e107805f9f62017e0f4805fa00e017e80f805f886a017e226805f861a017e238805f8876017e844805f88b6017e005805fa226017e8f8805f8216017e915805fa432017e113805f88d6017e261805f855a017e76c805f99ea017e1f3805f83de017e871805f8546017e67b805f9e1e017e02f80b98a8e02e617c80b981a202e610080b9834602e67bd80b983fe02e67c980b9862602e618a80b9864602e60f280b9a00602e67ff80b9a03602e680b80b9882e02e620880b9888a02e622180b988b202e60c680b9a18202e685e80b988ea02e685c80b9821e02e604c80b9812202e614480b999e602e649080b98d9202e647d80b991fa02e61ee80b993fa02e64ff80b98a6602e623780b9840e02e627b80b9817205f6552816a821f1a34087c1c5021f331c087cd0f021f0224087cd07021f0784087ccff021f177c087cccb021f098c087c32d021f444c087d0e3021f4224087d051021f0a7c087d027021f403c087c545021f0644087c311021f0aa4087cf89021f17f4087ccf9021f33f4087c3e5021f3dfc087cf97021f3edc087c20f021f3ec4087c1e9021f401c087d01f021f10d4087c44d021f116c087c2ad021f3b64087ccf5021f0f9c087c1ef021f3c3c087c2f9021f0804087cf7b021f3e4c087c323021f400c087d01b021f105c087c445021f1164087d0c1021f33dc087c547021f0344087c1a3021f07fc087c313021f0c54087c1e5021f3ffc087d017021f1044087c443021f0634087d0bd021f436c087d0f3021f3424087c2d1021f42e4087d0d7021f43bc087d10d021f1184087c30d021f11c4087c43b021f002c087c475021f118c087c10b021f4674087c05f021f139c087c32b021f0f14087c4db021f1704087d1f1021f48ac087d219021f089c087c46b021f130c087c57f021f37ec087c5e3021f0e14087c2a3021f094c087c921021f043c0bec27702fb090c0bec29502fb08140bec1f30495043e67e810f91f6043e663810f9a1e043e665810f84c6043e196810fa226043e684810f8b82043e6fd810f99ea043e67c810f99e6043e364810f821e05f611d817d8e1205f6459817d87ba05f624f817d93fe05f6496817d924a13ca087c68d021f33d4087c6c9021f332c087c263021f47c4087c57f021f33f4087c2c1021f080c087c20b021f0814087c3f7021f0024087c195021f05f4087c10f05c311bc170c03705c30d84170caaf05c311cc170c4f7077d0b461b682d18aae33ca129cd0704a7343c129c4e704a715fc129c5e304a74674129d0e304a7033c129c74904a733cc129c55704a742e4129d0d704a743bc129d10d04a71184129c27704a7090c129c29504a70b04129c20504a70b34129c54d04a70594129c68b04a509de3468277a1c609de6838277836e09de0e1827782de07ce1f681f386d607ce2d9846e83c3331c0f0cd0f03c30a7c0f0ccfd03c30ab40f0ccf503c30aa40f0ccf903c30a8c0f0c8f903c3262c0f0ccf703c307840f9c2d103e708e40f9c98903e724840f9c28903e7098c11d41e1998e078668781e1853e078667e81e19316078647c81e18546078602f81e19312078649081e183e60782129c2bd04a71814129cb4104a7108425141f3998e07ce68781f3855a07ce67a81f38e9207ce67981f384c60e820f0c68d03c302240f0d0e303c3341c0f0c1c503c3331c0f0cd0f03c30ab40f0ccf503c30a8c0f0c29f03c333f40f0c8f903c3042c0f0d19d03c3262c0f0d04f03c3017c0f0c92103c31d240f0ccf303c3155c0f0d02703c3403c0f0c54503c306440f0c31103c30aa40f0cf8903c317f40f0ccf903c30f940f0cf7f03c33e5c0f0cfb703c33b640f0c3e703c307bc0f0cf0f03c30be40f0c20103c33dec0f0cf9303c33ecc0f0c1e903c3401c0f0d01f03c310d40f0c44d03c342240f0c45b03c342fc0f0c98903c33ef40f0c40303c3400c0f0d01b03c3105c0f0c44503c311640f0d0bb03c3436c0f0d0f303c30c340f0c47103c3084c0f0c00b03c311d40f0c73b03c31d3c0f0c0c103c30a240f0ccf703c348640f0d22b03c30e140f0c22703c302340f0c26303c308dc0f0c39b03c3070c0f0c16f03c30dac0f0d0d503c343bc0f0d10d03c300040f0c1e103e711ac0f9cccb03e737ec0f9c9bd03e7130c0f9d1f103e717040f9c32d03e706840f9c3ed03e711bc0f9cd0903e7444c0f9ccb303e711840f9cc3303e7119c0f9c4f902d5078668381e199e607860e181e18bce332a02fccc700bf343c02fc2a900bf33e402fc05f19ed071604481c59a0e071666381c59a1e07160e58cca82173224085c2630217182c085c60902170224085cd07021707cc085c10b038b094c0e2c98d038b33fc0e2c29f038b33f40e2c2ad038b33d40e2c2a9038b33e40e2c2a3038b09dc0e2c9a3038b33dc0e2c1c503c332440f0c91303c30784170c09105c333cc170c6c9058719141db41e189ca078616081e1844207861fb81e1832a078608781e183c20ce213bc2770587268c67b4277838a09de2168277851a09de0c982778e7609de3a78277992209de0ca855c84a70a8c129cd0f04a70e0c129c23304a72e14129ccf904a70a6c129ccfd184d042e044810b9a0e042e0f9810b8c12042e151810b84c6042e08582538706) (ReplayFast.packedGroup 6 0x4e2f484ae802333cc008c2970023077c008c0110027004c68944a983d612a687884a98262078688681e18002078205ecef3017b088c05ec0bd0b1111f68d1819a8403080467e4457800e05ba1efc09107bf0f7c22b4473843a0e2a20dc4170837106c239d02908e7405c239c3e508e70e44239c1ff08e70c4c0f1447188b20d82111cef50447040c7794217842e088e0f582238cba088e878822288cf078c1c8441388b2104e0c6841386c2104a232c0d10345115e1cd8328889306341c6416582ca017221fc24b087f109421fc1b7076905966ac8164884b092c212c16f084b141411d4413871a07da207d00f081f07bc207c2f9081f02e4207c10f081f3e5c207c387081f3dec207cf93081f3ecc207c1e9081f0db4207d01f081f003c207c435081f084c207c3ad081f33fc207d051081f151c207c20f081f1134207c0d1081f116c207c1a3081f0d5c207c1ff081f11d4044440d817a3bca200c3130803078c200c3910803405c200c411080307d4200c45908030d84200c1f708030e34200c18d03db110c0f6c1ed0803413c200c3d30803083c1f9c315062d0f7e0e1823682230abc088420182d608061df820087bb4794237420198660ff20c8cd0f03232e14338408983220222098c191026102e605c8200879b1a3423342198d1a086210bc191042f1a3410b42078d1a081a035c0b900d5053605c814c834702e40d143cb8322115a1e4c191081d07ae0c881ea87831a3423243ad832210fa0a3c0b9028f15140a343178a8a0c5a007c00f075b151423843a58a8a0e96007840c872315147ff438d832242e21c5c68d2279006600c8fb4821f043c7c0438780323eda1bec54520050db62a2900686c3064485d4357832242fa1a8c68d227d0d1e3469140865b043c7bf4223a21a088a188c039062300cc02542bb88260aea051c407014504460888cca817b3bd405ec54701790c362cb830d89ae128a165c5870597138c165c34d05971464165c1c305950a265d68289976e0a265ff828997f211ea0eec36f03b90446680811182220a260c7828988960a32088c28902231d0c088c74f02231cec088c30d0223065408842bb86960aea186ca6b061b033c186c355061b0af4186411194d6044608882aa81df2a94077411181de0446552855e81eb2cf407ac0f5022304440b5430d82020c3615582e18f1e2d0a168c18f05a319e433e42cd8b0e188a155cccb0b4d07de34681f7a1b607de86b81f7a1ea07de88581f788c207de00081f788ce07de0fb82aba27e0aae32e8682852b194c1554253956a0d5a111d0eb03c31a340f041f3821e07ce05c81f38a8a07ce0c881f38d1a07ce7bf81f39f2e07ce7d881f3880607ce80181f3a03607ce20b81f383de07ce17c81f3840207ce7bd81f39f2607ce7d681f383c607ce7ff81f3a02e07ce20881f383ea07ce22c81f3a17607ce67f81f3a0a207ce2a381f3888607ce06881f3831a07ce0d181f3a17207ce0ff81f3a1ae07ce18a81f3a1de07ce18b81f3a21a07ce1e981f3800207ce0c581f383d607ce87581e1a212088a0edcb1b03b7169408040f787ce03de07b8cfc813b027467e41239b32193a007c019001f048c007c1db001f33fc007c00f03c318347de41db8032076e091820e8033043c00cc01903b73dfc0edc1e103b733f40edc5fd03b7076c7c441e1821e078600c81e19efe07862fe81c587ca3e2a0c8c4010323341c0c8c34703230b4468441239f6a0c3208ec123023b04740c8ccf9032309b42c8417d846e05f611d817d807e15f2087c31101733ce405cc1951e6d022634680898a8a022680780899f5a02260f38089a006022680d8089882e0226222808988b2022685d808983ee022685c8089831a02262218089862a0226208808983ca16ba02fccf500bf05ac02fc3bf00bf2a941d2400b8d1a002e085800ba456002e1c2800b8112002e871800b9a0e002e151800b8a8a002e807800b844e002e0e2800b8322002e663800b8622002e687800ba432002e154800b855a002e14f800b99f2002e7c4800b99ea002e76c800b99fa002e813800b8bfa002e1f3800b87ca002e0f7800b9efe002e7cb800b9f6e002e186800b88e2002e0f0800b99fe002e828800b841e002e2ef800b8876002e7d8800b88d6002e0f4800b9996002e6fd800b8986002e803800ba112002e8f8800ba03e002e131800b89ce002e21a800b8b82002e196800b8656002e226800b9a12002e889800b89b6002e22d800b8016017e168805f80be02e685f80b9933e02e63a180b98c5e02e657180b988ea02e67de80b9867202e620180b9955e02e655280b9a00602e680d80b9882e02e622280b988b202e685d80b98172043e1d0810f840a043e166810f8012043e779810f88de043e068810f83f2043e100810f9ef6043e7c9810f9f5a043e0f1810f9ffe043e80b810f8822043e221810f831a043e85c810f840e043e27b810f877e043e0b5810f806e043e47e810f9242043e42f84b2817333d405cc743017333cc05cc82901731b2405cc9210173190c05cc037017323ec05cc9ff017324c405cc92709e5017e346805f8112017e683805f838a017e663805f9a1e017e0f0805f99fe017e2ef805f9996017e131805f865a017e684805f85a2017e828805f853e017e813805fa01e017e2a2805f8322017e188805f8552)) (q (ReplayFast.packedGroup 6 0x64c016c009005b343c020401180ee00b2004c01100130654004c00900a3064c028cd0100a319ac028c2f300a31d3c028c73b00a3144c028c63d00a303bc028ccc300a3187c028c61b00a30dbc0054041957619da00dc58b0719004600480119a020046179828c80133404004c26300130024008d0890023403c008c74300233c3c008c4410023113c008c0f700233404008c0110037061400dced9003707bc00dc2f9003702e400dc10f0037052c00dcef30037034400dc1a30037069c00dcf9900370e1c00dc98900373ef400dc40b00370db400dd01f0037044400dc749003733cc00dc35d00373e2400dcf9300373ecc00dc40300370df400dd01b003710dc00dccf90037106c00dc1fd0037116c00dc3570037003c00dc21300370eb400dc35b0037070c00dc1b700370fb400dc98d003748ac00dc9130037114400dd11300370af400dc74f00371cec00dc1930037030400dd19d003719ac00dc227003747c400dcdbf00370a7c00dc005003733f400dd0270037341c00dd0e300370f9400dc5e7003711d400dc1ff003711ac00dc14d003726f400dd2190037080400dc4c3003713dc00dc40108dd002600880099a02002619380098e7600263a78009822200266808009832600260088009832a00268448009830a002676c80098296002648f800988a20026889800988820026227800981ee002615e8009818200268ce80098cd60026113800985e600268f880098e86002678780099b7e00261158009853e0026002800999f200267c4800999fa002681380099a0e0026871800987ca00260a68009a432002628980098c7a00261708009867200260778009a456002600d80098f260026005800988d6002602f800980860026261800989ee00260048041881e11ba00dc4e7003733fc00dc2bd0037177c00dc0430037006c020c6150083161c194401b89ce006e311801b8a16006e348801b858e006e186801b8af6006e55f801b89b60ce2008c91300231104008c11100233404008c66b00230bcc008c749002333cc008cdbf00231d0c008c74f00231cec008c0cf00230a7c008c0050023341c008c4e70023004400dc98900370ae400dc3f700370d6c00dc0910037144c00dc32b00370b2c00dc479003706dc00dc05d0037015c00dc3df00370a1400dc3a100370ee400dc047003700ec00dc31d0037006c020c08500830104028cd1300a30804028c31f00a305bc028c05101ab0da406ac7bd01ab035409fc311027d004608880119a0200463a180118e920046679801185e6004600280119a0e004627380118552004667c8011853e004667e801187ca004615680119db2004681380119f1200468078011857a00460c980118cd600461138011a3e200463a780118e76004667f8011a11200461fb801186020046235801182b2004604880118a26004631e8011831a0046170801180223ef20c6d219031b0cb40c6cf97031b0e1c0c6c40b031b0db40c6d01f031b003c0c6c435031b084c0c6c3ad031b438c0c6cf0f031b11040c6c44f031b03dc0c6c1ef031b0be40c6c0b9031b3dec0c6cf93031b3ecc0c6c403031b0df40c6d01b031b105c0c6c1fd031b116c0c6c357031b11d40c6cd07031b11440c6d113031b0af40c6c0c1031b46740c6c0cf031b33fc0c6d051031b151c0c6c2ed031b11140c6c0d1031b061c0c6c407031b0d9c0c6c459031b068c0c6c16b031b43640c6c361031b07fc0c6c4f7031b43cc0c6d0d5031b0c4c0c6c477031b442c0c6d0ef031b078c0c6c461031b441c0c6c391031b0d1c0c6c45f031b405c0c6c351031b10440c6c46d031b0f340c6c443031b468c0c6c18d03cb0e340f2d0d103cb43ac0f2d10303cb08740f2c38b03cb08540f2d1a103cb06240f2c1e5042f130c10bc6172455079690c81e58946079626181e580a6079691581e5845a079626d82e0829b06540a6ccc70bdd010e16c804380860b6a008cd0100230bcc008c111002319ac008ccfd0023341c008c5c10023138c008c0470023139c008c57900230f14008c3b900230f94008ced90023409c008d22b00231144008d11300231104008c44f002303dc008c74f00231cec008c19300230304008d19d0023089c008d1f100231d24008ccf300231d0c008c0cf00230bfc008c159002300440a6d219029b05340f2c98920a10536196814d9f2e05361c3814d9e1e05360f7814d85f2053605c814d9ef605367c9814d9f6605360f4814d86da053680f814d801e053621a814d842605361d6814da1c60536191814d86fa053680d814d882e05360fe814d88b605361ab814d88ea05362a3814d829a079603581e583ca085e1c88217a02e085e208821783ea085e22c821786c2085e86d8217a1e6085e231821788d6085e26182178886085e0c68217871a085e86b8217a1de085e886821788c2085e0488217841e085e02e8217828e085e15f821787a6085e12182178316085e13b8217842e01c2271c30109c7262467f41598e7605660c981598e9e0566080815999fa05666808159835605666df81599576056666381598bee056661381598106056615881598abe05660ac84e38f1a138e3be84e384be138e2d68c6685c3330c170c0ef05c3040417041939a02064a266c1b7099b08141da40ef820203be2af80ef81de2cf20efc39103bf07940efc20f0629) (ReplayFast.packedGroup 6 0xaf41e2c451078b0ddc59e42e7870a194215dc0d305750906289824185ea186a106c3c50cc506ce0d9820d85ce08320d9c1b304810d760e1843e84ff024413fc3fb0a6109ce5318b3c847333d411ccab70bc105a611a833c82cb04bc0b2c16902cb349c0b241f789ce07de68381f78dae07de00481f78a6207de26e81f789a207de17381f7849607de24081f7847207de1398134832f10440cbc3f1032f40a40cbc317032f0f941ae41118032044680f8111886a04462268111865a04467d8811183f2044680d8111882e04462228111832e04460078111887604461e5811188e2044686d811188ba04460d181119f2604467d6811188ce044680b81118822044622181118892044686b811183ee044687a81118952044605881118316044613f811084830b9c1b6416582ce05960b28241887a13a204dc2e70137026c120c509048306cc120436d846e0db6287836c88b306dc22cc1c302dd0bbe173865e84830b9c120c09b04830904177c51b046d09c61388cfc84f309e467f404d9a1e0136680804d85de0136131804c88af026c22bc4810a2d114e680845387ee114e07c8453931a33fa026c04d1a010be668782f991fa0be622982f8809b01341fb4453985a114e47e816a886f087421bc19909850b763be82dc884f01fc213c5130b01108614684c2845f01b411742dd8f0a060a113c38d05b901c60388226883b11ac113422f8a0a0932112c22f044b08942be42f788ae1592113c22705ef19b417b410f9ef6043a205cd09081711fc205c9fd01f9100e22084038bba18820f1cb0f03c72abc0f1caa503c746340f1c1e302d50f662fd82b087530af41d4cae10c350d6667e8359984e0d665bf835996ea0d661c3835997c20d62191ccfd0647163c191c3230753241419e438799fa0e1e292817083d70af40f5c451075104c60f5813080a31b24028c6d700a333cc028c0511a0d017e0c2805f99ea017e364805f92b2017e0ca805f80be0e1e3a582ce80bf061402fccf500bf256402fc6c900bf065402fc18500bf0e1c02f42979a120a5e53585ea81431b24050c42701430a5c050c0a1015302a41d440a38146343a1e0c86918190ed668783b592ee19921c3c739059d0b9621082e484a32e24128c2511a0d0df6290837d9a260df629583d886db092c1da426788e6099e13384c284cb189c132c3c104c907a61c381e8803300641be4357870e0df2087c10f1f310cb60878f96834f0cb47cb41a38346069a0cbc19706ad07a60f4836c86fb102c1b641e783ce0df20fcc40306f902e60fc80b8883712c46844285850a343a005c66d001500c64b48030881f248c3444221855e08821a3c34719e90cee19d8d0e88130aa4680430d861a343a145c73d0515047e08b811e87ff195c3404119832a04621fcc1950ffd0e2e1c58cf4850719cc141423d8a1e08f20b2c16519ed0e761b7839c82c7058c67b43f3857a0fe21f7c36f0ca9087e80b821f9f26087a1efc08104950f66291816e86a3256416743479576183a0c8cd0f032325dc0c842cf99ea0b3e1c582cf891a0b3e55783be81e343cc078c2cf21c5038607880e085d704041e640f199ea03c620480f083a3441c0e8c45f03a30d440e8d10b03a311840e8c34703a30bac0e8d1f103a10f3661383cd8c8e020a1d3c195074f06143074319970a0c6655d8318851b14cc146c171051b0a34237439188c20d1a1c6c45b06ad078687581e086a70d4c67a438b876e0e2e6e2803686d31dac0b542838cda0a0a02ac05506850d860ca8361830a121a1aec09306290d666378322867725dc31d4323937a0f6218fc95307fd0c763358d008623133c610400188c6000600083118b56442a17cc5e50525087e7d68466843b07ac10ec131043b43c410ed109043b440c10ec21f043b087417cc35105f30e2c2ff40f181e2049a170cad905c32b7c0b542dd88ea100216dcd0f05b72aa42ed428d816207da142c171050b097c27a419ba33a066a13bc66b1a01099e10a83a6847b070c11e42298d2e08a634d847e8223068c088421995c219ea05ec5bf0179085e17c80b883a308640e8d10303a3074410bc21d042f130c10bc38b042f08a410bc105042f48b410bc57f042d094e570867c842f085410bc47d080908066d4861c83ff11940ff41e59f5a0796233901683c713dc0fb419385ea0fba0c6c2531a1d056609281598266129a0a6c2bd029b112c5a1413f81221332081c103031504460ff810387e60f4a07dc0b901f70be407dc1f901f73c3c06ac5b101a1030622f83508127068c0ff4009818200266878009819e00263a180098012024e68480938e92024e67980938126035615780d59a02035606a80fb957603ee48f80fb9b7e03ee39d80fb998e03ee14980fb870603ee1f080fb88a203ee22980fb8cd603ee28880fb80a203ee0ca80fb9a0e03ee07d810384ce0cea07bc7bd01ef162408140ef85ba33fa06ac18f0a19030668080c18e92030667980c18012030668480c188a2030628880c180a203060028d06810b09cc1fb4031830a00c601880858dae1a7a028c3591a1100b620e834480133404004c009005b00b4028c77d00a30144042c1ab010b35e4042ccfd010b343c042cdbf010b331c042c541010b245c14140519a0201461798051805a01460ca80518cd601461fb8262805b1cec016c74f005b))))) (q (q (q (ReplayFast.packedGroup 6 0x26e33c809b8666026e19b809b864a026e09f809b84a6026e0c8809b9a12026e04d8cf8827f000409fcd01027f0abc09fc273027f263409fccff027f334c09fc2a3027f268409fc50f027f006409fc469027f33cc09fcae1027f09f409fcd09027f115c683404d84e60136680804d8cd6013200cc0910031048e67a81239a02048e1398123830a048e335804c821709cc085cd0102170024085c277021733d4085c18502170ab402640ef9a0203be13180ef931a03be67f80ef934203be12580ef81de042e000810b84e6042e680810b81f2042e157810b85de042e126810b8216048e16c81238292048e30983f682173794085cd0102170abc085c601021503be00080ef854603be4c680ef99fe03be68080ef81f203be6f280ef855e03be0de80ef924203be07781238c02042a069c19119e9000668080019a1e000600080d3855a33d2000cd0f00033404000c00101a70a7c67e40019a1e000600080d3845633e2000cd0f00033404000c0050003341c000c27300032544000c9a10003144c000c98d000333fc000cd0f000307dc000c12300030004069ccf301a71b24069c82901a73404069c26301a70024069c66701a73244069cc8501a73224069cde501a70abc069c29f01a70ab4069c0d3027f10b409fc38b027f145c09fc579027f249c09fc92b027f24c409fcd09027f136c09fc13f02cf0fdc0b3c30102cf15dc0b3c0df02cf27f40b3c2dd059d04fe648813f800204fe679813f84e604fe680813f832a04fe211805e82473404091cd0f02470004091ccf3024709cc091cde502470014091cd070247034c0e4410592a2107a069c2a901a733e4069c82901a70a8c069c29f01a70ab4069ccfd01a733d4069c00901a71b24069c1a301a72484064c92b071500a60828338804b0bb4012c0d3004b13a4012c12f004b11040b340018a2600064d08001931a000667f80019a020006000802588c60096157802584e6009609f80258122009613180258032009621280259a1e0096002802593460096193802580ae009617e802585fe00962728025846e00961b280258416009615f802586be009602e802581a600960648025804a00a60148123854a048e203812388820582000cd0f0003118c000c00102473404091c9a10247098c091c6730247335c091c98d024733fc091c2af024709cc091c13f02470244091c01902473794091c22102471024091c3f7024733e4091c2a302470a7c091c2ad02470654091c1ad024733f4091ccf502470024091c51302470cfc091c4e502471754091c92102470f1c091c219024723f4082caaf055500660e184828003330c000cd0f0003118c000c4e700032684000cd01000319cc000c2630003145c000d1130003403c000c98d00034224000cfbd00030a7c000d02700030aa4000cf89000333e4000ccfd00030f94000c2730003268c000cf0f00030ab4000ced9000333fc000c547000333d4000c3e700030344000c0930003040c000d0510003083c000c4c50003085c000c1970003110c000c449000304c4000c0050003438c000c32d00033ec4000c1f90003406c000c41700031114000c4710003435c000d0ef00034424000c0c100030064000d01f000310d4000c44d00030e34000c0f100034434000c39100030e94000c43b00030eb4000c47500030004082c2af020b3794082c10b020b3424082c13f020b47c4082c091020b4864082c1ad020b0d6c082c1c3020b0d74082c3ed020b0dac082c3c9020b1054082c265020b11cc082c46f020b0414091c4270247048c0cdc41d033715fc0cdc439033708540cdc405033746940cdc1cb0335048e680812384c6048e4c6812399fe048e15781238602048e2b48123858e048e2dc81238442048e0ca812382462cf21adc9a106b709cc1adc35b1a01118e68784639a02118e0028d0680630614018c03119e909ce4d18cf6843f2bec13941a392b2068e3648590832f068c0cbc21f032d04e667a813986a204e609c8463954a118a1a8c35119e9122667c8489891212966db84a4896333cc258c82f096327fc321438999ea0e264bb838885ef33d417bc95d0a9d082610482f688670ba42194281850233f2254c2e905290b3628582cc885f0cf4217cbe5085d12066098481955a0c7a21fcef5087f15cc77940d583de035610b80d59ef603567c980d59f5a035618980d5841e035604980d581aa33fa0f2c44503cb07d40f2d04f03cb10440f2c20f03c9078686c81e1a1a2078687981e08827069c209c1ef0827085c209cf7b08273e4c209cfb3082707a4209d01f082710d4209c1e70827406c209c417082707f4209c38d0827119c209d01708271044209c1f5082710fc209447da1e211f6877847d8cba4342127c2bd049f093c23ecd7f0c4911de293846b8e0a18aa232c70d08fd117e26f824a820733fc081d0510207083c08142018402186a1ddcd0907770eec22f44638e6e180a230c51f08c3140c2c0445f9a12117e223854a88b717a425342658182099620a826588e6099608282658afe099221fc443087f07b421fd051087f035404943298cb20ca2078d0db01e105ee469817a819733fc065c98b0195089e1d6822680c71b24031c06319e510f614d8cf885930dbc326429985920a621e2c44b07890fee40d841e87e31d9c17043cb88fe0f2e07980fc878b) (q (ReplayFast.packedGroup 6 0x248402dc5cf00b70a2c02dc38300b72a8c170404799f2011e5c280478032011e23d804782ae011e452804782ba011e0c98047981a011e5358d08807b098c68040199122006201dccfd0077008401dc219007733fc01dc03b007b340401ec2f3007b304401ec953007b23e401ec989007b248401ec98b007b033c01ec163007b342401ec25b007b33cc01ec091007b098c01ec513047500ee608803b804200ee5bc803b822e00ee67e803b92a600ee10c803b99fe00ee47c803b85ea00ee077803b9a0200ee490803b931600ee067803b801200ee0b1803b99ea00ee684803b84b600ee5db803b99e600ee29e803b82ee00ee048803b8cfe00ee683803b869e00ee02e803b889e00ee220803b80b600ee01a803b807200ee0b0803b854200ee1b182a480433404010c2a30043008401dc91f0077144c01dc0210077002401dccf5007700ec01ec2ad1a1d00ee131803b804200ee004803b99ea00ee01d803d854e33e201dc2f3007708dc01dc2b90077008401dc009007733d401dc3f700770ab401dccc7007700ec01eccff007b0e7c01ec1c90c7d00ee67e803b839e309a010c2f3004308dc010c219004333f4010ccff004323e4010c2a30043098c010c2b900430fdc010c92100430004010ccff00432624010c5130043098c010c98b00433c3c010cfbd00434224010c2f3004347c4010d22b004333f4010c8f90043413c010d02700430dbc010c53f004304fc010c65b00430dd4010c6230043403c010c4410043444c010d19d0043003c010c43b00430eb4010c0c700430014010c2a900430ab4010cd070043438c010ccf900433e24010ccf500433b64010c4790043139c010c3e50043069c010c3e7004303ec010c047004318cc010c08700430cac010cf7b00430d5c010c03d00431074010c1410043075c010c3b900433e4c010d01f0043462c010c021007700ec0c4c5f5031317cc0c4cfb3031310d40c4cef303130e640c4c4c7031307e40c4c44d031303440c4c1d30313406c0c4c38d0313024c0c4d0fb0313105c0c4c47503130c4c0c4c401031311140c4c467031311c40c4d017031303c40c4c4110313442c0c4c44303130e440c4c449031307dc0c4d107031303040c4c46d0313468c0c4c24f031348640c4c4c3031311bc0c4c18903ab47940ead1a103ab14b40eac21503ab11cc0ead10303ab43ac0ead0d103ab431c0eac36703ab0dcc0eac1d50945093e67e824f9822093e627824f988e093e2c9824f97c209ba063c001018f0bcc063ccff018f2624063c513018f0dbc063c623018f04fc063c53f018f098c063ccfd018f23e4063cd0f018f3044063cc13018f331c063c24f018f12fc063c253018f047c063c565018f08ec063c27f018f341c063c479018f18cc063c593018f031c191425399fa094e67f82538002094e663825385e6094e32d82539a12094e67c82538422094e153825389fa094e0a6825399ea094e129825d8ebe0402129ccfd04a723e42a0424f99fe093e67e824f8002093e289824f9a1e093e609824f86de093e663824f85e6093e311824f827e093e47c824f8c9618da11bc66b1a0108be0028d0084330864117c33f1a01086611782198432331a117ccf9045f3404117c2a91a1d08960ca8225830a08961a98221801233d210cccf90433340410cc2110433247410cccfd04330aa40a4421195761842105c9510417002416442099ace0ae20fbd0d708f9076e0ca81db8cf21232070c0e1024d076622883768393375c1ac41c595ca093a0cbc1971a1d026e06f809a838733cc0e1cd0703870d3c0ec40e181c233d20d9c25d036507066ee82f8804b009467b41ad97ce10ba0d1c35d06d9067e58981da82eb0b8c0ba419b834633e20cbccc70901019e033822e832310a468741799576067a0b3c03f0449052618f8d0e81ef1ee407b413f86de09ea091c00102f103ee0f780fa8137039404d410f854e043e15683d682170cb4085c1c5021d0416004810481df084410440d39a12034e88980d389ee104a04dc40d013710fc67b404d99f2013641481a2803333e400cc8df0033208423d40098e8600260048cf680033404000c27300033794000c00100330064026ccd1009b013404dc185013719e404dccf50137026c069c19101a733e4245409b8546026e14f809b8552026e67e809b99f2026e5c2809b984e319a026c001009b3404026c2af009b013404dc26308a501366f2804d9a020136026809b99f2026e14d809b854e026e67e809b850633d2026c001009b0064026cb85009b174c026cd01009b3794026c1c101a500664c6801999fe006668080198002006607c8019855e006613180198032013633583f68033000400ccd010033334c00ccde500330064026ccf909150066680801984e600660c78019866e006600080198cf200660c28019832a0066131801999a6006600c804d85460136018804d83760136683804d99e60136269804d835a013628b804d967201360848d088033042c00cc001003309cc00cc9a10033340400cc2af003303bc00cc04d00330aa400ccd7d00330ab400cccf9003333d400cc2630033006404dc453013733cc04dc67901371b241d3404d82160136077804d85460136000804d84e601366f2804d931a013667f804d93420136680804d82460136026809b832a026e0c7809b830a) (ReplayFast.packedGroup 6 0x8dc030c03b00c30dbc030c03d00c33424030ccf900c31644030c84b00c314d4030c84900c3210c030ccf500c30024030ca6b00c30f84030cb7b00c3168c030c0610157128c055c2e501570edc055c35301571d7c055c76301571d9c055c7f7013f0b8404fc393013f0ebc04fc4a7013f03cc047c1c3011f0c440ee40618076018667e80618002018668080618032018668780618552018667c8061843201860108061846e01861b78061823a01862d1806185ea0186030808f87ee023e15c808f811e027e31682d2811f05b4047c021011f33fc047cc6f011f2f34047cccb197501861318d00808f0064023cd0f008f0ab4680403b803200ee687803b843200ee67e803b99fe00ee47c803b924200ee680803b801200ee1568cf4803308dc00cc219003333f400cccff0033254c00cc03b00330abc00cc0470033342400cc01900c33404030c2630571011e47c80478492011e4c58162803333f400cccff003323e400cc2190033254c00cc03b00330064023ccf5008f0024490401999fa006667f801991f2006610c801992a6006601d8019855e006600c80478042011e124804794d6011e03080479316011e02d80479a02011e0b1804799f2011e5c28047823e011e49080478012011e059804799b6011e047804799e6011e04880478196011e1aa804780ba011e15e8047889e011e023809f81ee027e260809f897e027e265809f81ea027e401809f817e027e1fc809f91da027e0578594811f336c047c0b3011f33e4047cb85011f0ab4047c1cf011f30b4047c93b011f0b84047c591011f08a4047c68f011f12b429a406199fa018667f806191f201864a98540808f037c023c0e3008f3404023ccdb008f1794023c10f008f0ab41c1403b800200ee11b803b86de00ee67e803b99fe00ee10c803b804200ee00c803b807a00ee684803b85ea00ee609803b982200ee4a9803b91f200ee680803b8076011e15c8047808e0186153806194d6018667c8061823e0186030808f8a2a023e144808f975a023e1f7808f8c36023e1c3808f84da023e25f808f988a023e25b808f82260532030c00100c333f4030ccff00c308dc030c02100c30064030c36f00c30bd4030c03b00c33404030c04700c30a9c030ccf900c30ab4030c03d00c33424030ca6b00c3043c030c2b900c30fdc030c98b00c3304c030cc1100c3254c030c8f900c3336c030c08f00c312ec030c34900c30274030c3fd00c32a8c030c061013f12fc04fc113013f02dc04fc0c3013f043404fc16b013f28bc04fc09f01571eec055c1eb01571a54055c3c5015702ac1f1409f85ea027e67f809f8bf6027e25f809f8f7a027e08a809f87660e3a047ccfd184d0186289813e808f33f4023ccff008f08dc023c019008f0bd4023cd01008f00ec023c2b9008f23e4023c04700c312fc030c513027d011e67a8047808e0186010806199b6018667f806199fa018611b8061982601864a98061957601860ec8061829a018617a80619a02018601d80618572018647c806182261502023c001008f08dc023c36f048100ee1318d00803333f400cc9530033086400cccff003323e400cc019007700ec023c921008f016c110403b846e00ee17a803b803200ee023803b804200ee66d803a808f0824680403b99fa00ee613803b803200ee023803a80b70a9c6804047854e340201dccfd007733fc01dc8f90077008401dccf5007700ec023c04700b7076402dc56300b70fac0a640478002011e11b804786de090201dc0010077340401dc01900770aa401dc2370077008401dc03b008f33d4023c36f008f0904023ccfd008f254c023ccff008f23e4023c3fd008f1d7c023c4b5008f027c023c0d9008f0a04023cc13008f158c023c3eb008f1fdc023c0c5008f12e4023c8a109fd00f617a83b08033008400cccdb003333f400cccff0033008400cc03b003333e400ccb850033006401ec219007b000401ec237007b00f4023c2f5008f254c023c8f9008f011c02dc0d700b7021402dcd0100b706ac02dc11f00b7159402dc19300b7342402dc05b00c305c4030c09d00c309b4030c89d00c30474030c4b700c329ac030c0c700c3113c030c44100c3023c030c92100c30414030c0cf00c333d4030c06101b70ab406dc38301b7063406dc2e501b70384683408f91da023e67e808f92a6023e67f808f91f2023e25b808f811e036e15e80db85ea036e62280db86f2036e0a680db817e036e68a80db81b603ae60080eb876609a2063c001018f08dc063c021018f33f4063c953018f0bd4063ccf9018f2e14063ccff018f0864063c03b018f00f4063c047018f0214063c019018f23e4063cd01018f06ac063c11f018f1594063c193018f3424063c05b018f05c4063ca6b018f09b4063c8ed018f035c063c0c701d70dbc12040c78356031e67e80c799fe031e47c80c7896e031e10c80c78042031e08e80c7811e031e68480c785ea031e49080c7820a031e4c580c7819e031e67a80c786aa031e03080c7855a031e04c80c78122031e1c180c799e6031e17280c781d6031e09380c781fe031e3b880c78bd2031e56c841a80b700f402dccf900b72e1402dc01900b7064c02dcd0900b70bd402dc04700b7254c02dc8f900b7055c02dc15f00b729ac02dc51300b709a402dc09900b70ecc02dc1eb00b70fcc02dc24100b7))) (q (q (ReplayFast.packedGroup 6 0x33e401eccfd007b23e401ec26d007b126401ec3e1007b128c01ec16d007b12d44de4019830a006667a801992a200660ca8019831e0066004801986c200661238019803203f201dcd090077063c01dc3a90077061401dccf50077002401dc9510077065401dc1a5007705e401dccf300770d8401dc247081500660c2801999ea0066004801992a2006655780198032248201ac01d006b144c01a4039830a00e667a8039801200e64a88039831e00e60ca803986c200e6123803987e22ce201accff006b340401ac027006b342401ac00d006b063c01ac001006b33f401ac033006b343c01ac63d006b199c01ac185006b33d401ac009006b254401ac195006b086401ac8f9006b0ea401acb39006b2cf401ac2e5006b05e401accf9006b00d401cc0e700731d7c01cc2cf007326f401cc4b300730ff401cc863007305b401cc135094500d60068035830a00d667a8035955e0402019c185006733d4019c00900672544019c18f00670654019c67900670bdc019ccc70067091c019c2e100672ce4019c67d006715d4019c4db00670424019cd07006719ac019c2410067144c019c2630041009e0068027830a009e67a80278012009e67e802792a2009e0ca80278002009e67f802791f2009e2288027807a009e28e80278402009e33680278cce009e6878027832e009e4de8027984e009e2a0802785ee009e3af85f88033342400cc185003333d400cc0090033254400cc19500330d8400cc24700330fc400c4017802e1982010c4df004305540be401d931233fa00cc185003333d400cc0090033254400cc18f0033065400cc3610033091c1e540179672005e0838b3a801b0a8c006c019001b343c006c22f001b341c006cd01001b0064006cd0f001b0014006c001001b0064006cd0f001b011c006cd01001b0aa4006ccf9001b33d4006c061001b1b24006ccf3001b00bc006c091001b018c006ccff001b2624006ced9001b00ec006c36f001b0bd4006c237001b005c006d0fb001b0084006c027001b100c006c513001b098c006c31b001b139c006c569001b0e84006c459001b0fd4006c0a3001b0c24006c30b001b0074006c30d001b1614006c4e9001b0584006c20d001b0dec006c00d0069009e01d802786de009e023802799ea009e76c802780c2009e00b8027a1f6009e00c80279a1e009e68080278552009e67c80278d92009e679802799fe009e4c480278a26009e0008027846e009e17a80278042009e6808027807a009e2eb80278c36009e31180278882009e131802783ae009e2fa80278732009e67f802799fa009e4de802787ee009e1d08027808a009e0a08027803a009e01381d28043141c010c08b0c45005e00080179a02005e00c80179a1e005e154801799f2005e364801799e6005e67f80179312005e11b801786de005e17a8017802e008628380218c460086046802184c60e8200bc001002f08dc00bccfd002f0f9c00bcd01002f006400bcd0f002f0aa400bccf9002f1b2400bc063002f00cc00bc441002f000400bc019002f343c00bccf3002f00bc00bd0e3002f422400bd04f002f409c00bccfd002f33fc00bc0fb002f042c00bcd01002f0aa400bcf89002f33e400bc3e5002f3dec00bcf93002f3ecc00bc1e9002f403c00bd01f002f10d400bc44d002f0e3400bc3a5002f10ec00bc3ad002f262400bcfbd002f07e400bd01b002f105c00bc445002f11c400bd0db002f117400bc98b002f3c3c00bc237002f0dbc00bc2f5002f008400bc8f9002f26f400bc501002f005c01cc4490073110c01cc2630073144c01cc41100730fdc01cc5d70073188c01cc3a100730e6c01cd0170073086c01cc4670073305c01cc313007302f40ff403386de0902017c44f0575005e00b802f8896090200bc03d002f444c00bccf3002f024400bcfbd002f0bd400bcd0f002f48ac00bc241002f113c00bc441002f00cc00bc017005f0c6c017c4e7005f016422c4017a33a005e86b801781e2005e88580178722005e67980178122005e7878017a432005e27480178446005e0b0801780ba005e00b802f805e00e6035803988b200e618b8039861a00e61e98039883a00e60c58039840e00e62bf8436806733cc019c2cb00670244019c2f50067101c019cd8b006713a4019c16100670174019c033007304a401cc12d007300bc01cc039009706dc025c459009700d4025c37b00970dc4025c2630097144c025c057009701f4025c5850097012c1be40618002018602380619a02018600c80619a1e0186154806199f2018667a8061801201860108061846e018601d806186de018601e80619a12018653580618432018667e8061823a01862c880619096018642180619092018629a806180c202ae2ca80ab91da02ae05580af813e09b2055c02101570004055c04701573404055c0190157343c055c2a9015733e4055c219015733f4055c06101571654055c8ed01570474055c237015700ec055c36f015700f4055cd0901571644055c84b015714d4055c8490157210c055ccf501570024055ca6b015704f4055cc1701570e2c055c75f01571d8c055c76701570efc055c2e108b5027e08d809f99ea027e684809f8716027e3af809f8ec6027e3b3809e80c30004030c04700c33404030c01900c3343c030c2a900c333f4030c21900c30084030c11d00c3) (ReplayFast.packedGroup 6 0x3424033ca6b00cf332c033ccf500cf0024033ccfd00cf1fb4033cae300cf16a4033c02900cf087c033c0e700cf23f4033c75f00cf0d44033c4b300cf1b0c033c6d300cf210c033c83f00cf212c033c3e300cf15b4033c49d00cf14d4033c0a90955013e67f804f801a013e4c58cf6809b0a7c026c04d009f33fc027c00d009f262c67b404d800a0136683804d8786013620c804d9a120136535804d89ce0136154804d99f20136156804d99ea0136333804d809a013e364804f80c6013e679804f8686013e1c0804f869a013e1a5804f869e013e033804f977a013e027808195c61192027c2e3009f33dc027c44b009f063c027c455009f013c0b2406785c6019e13180678a26019e1d0806787be1612026c2e3009b0014026cd07009b0f0c026c419009b199c026c001009b139c026c2a9009b33e4026c2ad009b33d4026c29f009b33f4026c2a3009b02bc026c04d00cf1644033ccf300cf06f4033c82100cf098c033c22d00cf0fa4033c06701030c6c040c205010308c4040c2cb010305bc040c0810b0902be53580af999602be41f80af909602be29a80af815e02ce0d880b390ba02ce4308c0c815f33d4057c009015f0e2c057c93b015f24dc057c92b015f0b8c057c01d015f2484057c0af016733dc059c7ed016704e4059caed0167144c059c4330bd902be17180af889602be22a80af8c4202be2fd80af960213aa055ccf501570024055c38b015724ac055c92101570074055c93b015724dc055c2e30157332c055c33101570cbc055c39d0157015c055c19f1971009667b802585c600960c38025954a009601c8024814729ac051c78301471d9c051c75f013b0b8401440979a12025e28e83ba812b340404ac2f10ad1023e0de808f9042023e414808f812e0c6a046c0c9093d022e19081e680ff1d841b4406f8b1a343a036c19500db0af4036c4db00db124c036cabb067101ae221806b83da01ae7de806b93124142032cf9300cb3e54032cf8b00cb0f94049406199ea0186004806192d208e202fc26308f101664fd805880bb267c67b4059982e060a02bc96900af002402bc92b00af20fc02bc93b00af24dc02bc92100af305c01b404b8756012e5f6804b8912012e49d804b926e0542023c3d11a110116171804584c60fda01fcabb0cf500f6037803d80da00f629c803d80ca00f6289803d84c60ca201dc90104f100de1c284ee806b14443184033860a00ce180800c804f17dc013ccfd004f309c013c953004f3164013c25f004f0e7c013c3cd004f2f84013caed004f0404013c2e7004f0704013c0b5004f00743114019982206fa006c513001b33f4006ccff001b003400cc1950033340400cc00100330abc00cc989003323e400cc2190033061400cccf50033002400cc9510033007400cc0270033342400cc0330033343c00cc6670033006401ac099006b175c01ac623006b0ea401ac035006f0b9401bc42b006f2abc01bc179006f341c01bccf9006f00ec01bccf3006f025401bc6fd006f36d401bc6c9006f017c01bc1af006f00dc01ec763007b00f401fc263007f139c01fc31b007f08ec01fc5c1007f128c01fc08d007f00fc022c629008b01fc022c16d008b05bc022c007008b26f4022c1ad008b2bb4659403d99f200f6364803d9a1200f60cd803d823a00f6425803d908600f629a8296807733e401dcd010077098c01dc001007733f401dc00d007733fc01dc2af0077065401dcd01007723e401dc2190077061401dccf50077002401dc9510077007401dc0270077342401dc0330077343c01dc2cb0077199c01dc18f00770ea401dc623007718f401dc0190077026401dc23b00770e6c01dc08d007705bc01dc4d70077128c01dc9bd007705b401dc54d00770c1c01dc2ab08f100d667f8035801a00d667e8035832a00d66808035830a00d667a8035800200d647c8035843200d6004803592a200d600e8035855e00d64c48035804e00d66848035806600d668780358cce00d60c78035875200d631e83388033003400cc219003333f400cccff003323e400ccd010033061400cccf50033254400cc0090033006400ec36f124100660068019803a006668080198002006667e8019804e006668480198066006668780198cce006601a80198a26006631180198752006600c803b855200ee006803b831e00ee687803b8c7a00ee333803b830a00ee67a803b801200ee67e803b92a200ee0ca803b843200ee67c803b851200ee11c803b9a0e00ee131803b8b8200ee19c803b9a1e00ee67e803b801a00ee0c2803b99ea00ee4a8803b832a00ee004803b847200ee683803b89ce00ee333803b843200ee67f803b91f200ee172803b961e00ee251803b924200ee0b6803b8c5200ee09d803b937a00ee0a7809c8033003400cc001003333fc00cc01d0033340400cccfd0033009c00ccd09003300cc00ccd0f0033199c00cc5130033186c00cc15500330ea400cc63d0033061400cccf50033002400cc9510033065400cc219003323e400cc1eb003311fc00cc03b003333e400cc2390033006401ecaaf007b00f4022c38b008b1b24022c921008b04f4047403d801a00f60c2803d99ea00f6557803d85ca00f667e803d92a200f6004803d9a1e00f6333803d843200f667f803d91f200f63c4803d877e00f6517803d807a011609e8920807b)) (q (ReplayFast.packedGroup 6 0x7f400dc38d003711d400dc2f300370e2c00dc7670037009400dcd0900371d7c00dc2e10037444c00dc003003747c400dcd070037199c00dc1cb0037083c00dc2630037144c00dc05f003718f400dd19d00373eb400dcb3d003700b400dc99f0037409c00dcfbd0037001c00dc4670037006c0f1402d860200b614a802d82b60fda003c41d000f01c4003c4c3000f11bc003d1e5000f04dc003c52d000f001c016c4b1005b11641264029853e00a667e8029855a00a667a8029801200a60128029a22600a66848029800600a68f880298afe00a676c802987ce00a60f78029a01e00a60078029855200a667c802987ca00a67c48029834e00a60028029a1c600a66838029a04e00a667b80299e1a00a63f68029931600a609c8029842e00a61a3802999fe00a68288029813600a627b80299ef600a690c8029887600a606880299f2600a61d68029812600a67d98029811600a6189802983be00a60f48029a04200a680d8029a02e00a621a8029882e00a62088029889a00a62228029888600a61c6802988e200a6224802988ea00a6078802983ee00a68858029a20e00a61c88029818200a6236802980ba00a67de8029839600a60818029a33a00a61038029826200a60e88029a34600a6881802984ce1072012c003004b0014012cd07004b139c012c3bd0655000e00280039a0e000e2738003855a000e67a80038012000e154800399f2000e14f800399fa000e15180038cce000e00080039996000e00180258a2200960478025804a00a667b80298fda00a64c5802999fe00a61718029809600a61a28029805a00a617280298b9600a6123802984ae00a62438029838a00a6311802980520136330804d980a0136605804d80ae1222025ccf90097023c025ccf500970024025c98b009733fc025c2e300971fb4025c5110097332c025c38b00971644025c13900971d7c025c92b009702ac025cadb00972bb4025c01d009700a4025c5d700970ffc025cc0b00950096154802599f2009604780258a22009633380258002009600280259a0e00962738025855a009667a80258012009614f802599fa0096151802585e600962e4802588a2009626c802586de009600e8025868a009604680258d420e2a001cccb0007199c001c00100070014001cd070007139c001c2ad000733d4001c00900070aa4001ccf900070a7c001ccfd00070a8c001cd09000729ac001c04d0007013c001c067000733dc001c33f00070164001c2bd00072b64001cadf00070efc001c38b00070214001c6c90007018c001ccf3000700bc001c02500070b84001c00300a723f4029c01d00a72484029c4b300a714fc029c30f00a7218c029c86900a7159c029c16100a7101c029c38100a7014c032c51500cb3034032c19d0945009667b802585c600960c38025954a00960128065825e019601c80a480b333e402cc06700b333dc02cc33f00b333d402ccd0900b3013c02cc54700b33c3c02cc2e300b329ac02cd22b00b3332c02cc00900b33e2402cd0e300b33b6402cccfd00b3020402cc19500b3371402cc7e700b31fdc02ccb4300b302a402cc10100b317c402cc05900cb4864032c08900cb019404fc38b013f164404fc2c3013f1d9404fc843013f09b404fc09f1241019657d80659a1201960278065a33a01965358065999601962bf806599fa01960518065810a0192044cbfd01133004044cbad08f5021667e8085907e0952032c6c300cb409c032ccfd00cb0f94032c1a700cb0f9c032c1ef00cb085c032cf7b00cb0344032c065010b3ecc042c1e9010b022c042d021010b10d4042d00f010b406c042c417010b07f4042c38d010b024c042c313010b077c042d017010b1044042c1f5010b11c4042c0f1010b003c042c213010b444c042cd09010b0d04042c0af010b12cc042c8f9010b4144042c443010b1124042c1f7010b435c042d10d010b0e44042c089010b237c042c8d7010b0214050cfbd01430b7c050c1ab0143083c050c227014312f4050c0a10b8902268898089a04e022667e808987ca02260d3808987ce02260f78089842e02267bd808981a2022603280899f6602260f48089811602268108089886a02268078089a036022620b808983fa02261c6808981260226189808983be022680b8089882202260fa808988e2022607880898682022605780898966022647c8089a0a202262218089889202260fb8089a21a02261c88089a1ae02260078089842602261d6808988ea02266848089981a02262d18089841e02260588089811202ce05080b3835602ce1fb8262814333f4050c3e501430f9c050c0d10143024c050c31501433424050c0b10143444c050c5010143409c050c4bd014332b4050c41d0143130c050c19901430874050c18b01430f4c050c3170143051c050cfbd01430284059c88702f502be43183c081532bb4054caf5015329ac054cccb015333d4054c009015333f4054c0e3015323f4054c75f01530e2c054c4b30153218c054c869015320fc054c84b015314d4054cc0d015332bc054cca704e1020653580819996020667a80818012020667e80818052020659e808196720206073808191fa02063af808185ca020655d808186a2020600e808189660206251808190c602064348081907e0206425808182da020629a808187fa02066578c0c80cf) (ReplayFast.packedGroup 6 0x20ac00dc33f0037098c00dc31b00373ef400dccf3003733dc00dcf0d003711e400dc09900370bc400dc1cb0037144c00dc63d00370b2c00dc7ed003704e400dc217003715c400dd19d0037091400dc3470037026c00dcaed003733fc00dd0510037486400dc0d100372cf400dc24d0037044400dc03d000d004e9158013804a004e88980139a12004e0018013a3e2004e00280139a0e004e2738013855a004e76c8013853e004e67e801399ea004e1f3801383de004e8078013801e004e154801399f2004e1f280139f12004e0d380138012004e8718013a04e004e15180138cce004e014801385e6004e00680138a8e004e06880138172004e7bd80139f26004e7d980138116004e0f48013a042004e80d8013886a004e20b80138426004e0fe8013875a004e1c6801388ea004e00d80139e1e004e04980138626004e0ef8013a02e004e208801383ea004e23880138396004e13180138a26004e02f80138c7a004e8ce8013805a004e0098045808a012e90c804b8986012e20e804b8bbe012e219804b807a012e230804b859a012e00e804b839a05ba022c2ad008b0a7c022c00d008b33d4022c009008b0aa4022ccf9008b33f4022c2a3008b173c022cc27008b331c022cabb008b076c022c5d7008b013c0254013a33a004e14f8013801a004e1078013a04e004e67e80138552004e67c801387ca004e7c48013834e004e15680139db2004e67a801387ce004e0f780138a8e004e06880138172004e7bd80139f26004e7d9801383d2004e0458013a042004e21a8013a01e004e80d8013882e004e0fe8013871a004e78780138126004e189801383be004e80b80138822004e0fa801388e2004e0788013800a004e8718013801e004e1098013875a004e23a80138546004e0048013a226004e6848013a3e2004e2bf80138026011602280538b9e014e6138053998e014e0ed80538bae012e1fb804b87b6012e0d58168802733d4009c00900270e2c009c76700273424009c75f00270b84009c76500271d8c009c57f002733e4009c3e500270f9c009d00f00273e24009ced90027004c025cfbd0097012c029c49900a70494029c15900a704ac029c13300a72484029c47f00a723e4029c0ad00a7029c029c1f300a705141ee404b8eca012e3b1804b9a12012e004804b9086012e207804b827a012e60b804b8276012e23f804b894e012e1df804b815a17a2022d19d008b409c022d00f008b0034022ccfd008b33e4022c3e5008b3e24022c1a7008b3b64022ccf5008b0f9c022c1ef008b151c022c0d1008b02e4022cf7b008b3e4c022cfb3008b022c022d01b008b105c022cf0f008b024c022c313008b077c022d017008b1044022c1f5008b11c4022d0e3008b07a4022d021008b003c022c435008b084c022c3ad008b07f4022c38d008b11d4022d1f1008b0114025c499009720fc025c84b00970a34025c06b089101168ce8045a04e01168078045801a011667e804599f201161f280459f1201160d380459db2011667a804587ce01160f780458a8e01160688045817201167bd80459f2601167d980458116011680d8045882e0116787804581260116189804583be011680b8045882201160fa804588e20116871804583d201168108045801e011621a8045842601161d6804583fa01161c6804588ea01168f8804580120116035804588920116025804587f601161b780458c4601168ce8045a04e0116006804599fa011667c804587ca01167c48045834e011676c804599ea01161f3804583de01162a3804581a2011605c80459ef601167c980459f6601160458045a036011620b80459e1e01160498045862601160ef8045a02e0116208804583ea01162388045a1c601160f48045a04201160078045886a01161098045875a01160fe8045871a011623a8045a3e20116459804580d60116224804580960116090804582e601165c98045899201161ea804583ba0116091804581d201161628045844a0112025c1f7009714cc025c28d009711bc025c143009743240f0402da45600b62bf802d99ea00b6004802da01e00b67c4802d99f200b624d802d811a00b624f802d803a00b6490802d907e00b6425802d80d600b6219802d98aa00b6095802d889200b6016841c80273424009ccf500270024009cbc10027004c025c49b00970234025c12b1241004e67a801399f2004e68480138096004e14880138012004e1c580138ece004e3af801385c2004e3b280138ec6004e02980138026015e0958057915e015e25780578bd2015e1a8805785ba0efa009c0090027014c009c29100271d94009c76300273424009c1770027305c009c3bf002722bc009405399f2014e09e80538266014e20784a0809f309c027ccc7009f3044027cb7f18cd013615880ec809729b4025c70100971fdc025c8dd090900b690c842080370a7c00dd0270037403c00dd22b003700a400dc00d003733f400dc2a9003733e400dc3e500373e2400dc1a700370ab400dced9003733d400dc3e7003707bc00dc5470037034400dc0b900373dec00dcf9300373ecc00dc08b0037406c00dc41700370a8c00dc0090037262c00dd0510037111400dc47100371fb400dc3470037486400dc13900372bb400dc0750037001400dd0e3003707a400dd0210037003c00dc4350037084c00dc3ad0037)))) (q (q (ReplayFast.packedGroup 6 0x137c0b34011800a00462ef8011801a1922002c005002300cc6804005854600166808005812a00160c2800599ea00160048005832a001600080058ca6001601480059a1200161578005800a004667c80118c920046115801184d6004667e8011801a0046687801185ee004633c8011848e0046170801185a2004628980118c46004630f801189aa00460aa8011829600460d9801186fe082a002cd01000b0014008c0031a1d00166808005812a00160ca8005830a001603080059a0e001600080058ca600160038005829600160a9800582aa001615e8005867e001667a80058012001601480059a12001615780058cf200161688005823200160dd80058022001601680058a26001631180058b820016002802f80860b1a016cd0104c500460008011855e004628580118c46004603c801080530004014c2af0053114415b4027830a006e014801b84c6006e157801b8006006e1fb801b801a006e67e801b998e006e289801b92d6006e157801b8356006e613801b8bee006e037801b8032006e683801b8036009e0e78027827e009e024802787b6009e01b8027867a017a00dc001003733f400dc0330037065c00dc1ab003717dc00dc00d0037098c00dc33f0037331c00dc51300370abc00dc39f0037006c013c13f004f009c0a4402984c600a615780299af20fda012ccc705d5001e1578007800e009668780258006340200bcd01002f0abc00bc007002f000c687400b90ee1a12003c513000f3404003c001000f186c003c96b000f0cfc003c00b000f0654003c185000f19e4003c18f000f33d4003c397000f0024003ccc7000f0d1c003c01d000f0d84003c051000f02ec003c55f000f001c00bcadf002f0ccc270400b9a02002e00b800b99fe002e005802585f600961fb826280170004005c017001733fc005c61b00170acc005c61f0015006e5bf801b867a006e66383da801733f4005cc2700173404005c385001725ac005c2630017173c005c00b00370fdc00dc1cf0037006400dc1ab00370f6c00dc39f003717dc19e40178002005e30f8017802e006e680801b830a006e00d8025801a0096162802584c60fda00dc01700370a7468040178002005e30d801792d6005e67a80178012005e6808017867e0012009ccf5002725bc009c29b002733f4009c24700270c74009c00d00270024009c2f30027122c009cc130027005c009c5fb0027040402640079996001e003801381ba157a007c3191a1d001e535809c800b377c00e4003a112000e2bf8003855a000e76c8003853e000e67e800399ea000e1f3800383de000e8078003801e000e154800399f2000e1f280039f12000e0d38003800a000e87180039a0e000e81380038546000e33380038006001e8f88007804a001e68480078026001e364800799e6001e0008007a456001e003801b85e6006e006801b8a8e006e19f801b805e006e068801b8172006e7bd801b9f26006e7d9801b8116006e0f4801ba042006e80d801b886a006e20b801b8426006e0fe801b875a006e1c6801b88ea006e0e5801b84c6006e289801b80be006e31e801b8596006e048801b841e006e8ce801b9f5a006e066801b87da006e0d0801b8052006e2f3801b88e2006e20e801b803600b686a802da1de00b6016803b889200ee0f0803b88de00ee261803ba43200ee2e7803b998e00ee55d803b8c4600ee2eb803b807200ee2c983f6805b33f4016c3e5005b403c016d027005b00b401dcfbd0077119c01dd0170077104401dc443007707b401dd0510077024c01dc98b1e1d00b6006802d99fa00b61f2802da01e00b6813802d931200b6828802d888600b6208802da02e00b60ef802d812600b64cf8f0e8037024400dc5130037002400dc36b0037092c00dc1a30037090c00dc989003500a68078029888a00a60f28029a0a200a64c48fbc80370dac00dc3670037116400dc12f0037021c00dc2d70037188c00dc03b0039001e8078007853e001e67e80078552001e67c800787ca001e7c48007834e001e15680079db2001e67a800787ce001e0f780079e1a001e10b80079ef6001e7c980079f66001e0f48007a03e001e0078007a04e001e21a80078426001e1d68007804a001e684800799ee001e57180078fda001e0008007a456001e00980078d92001e67980078da6001e0018007a3e2001e00280079a0e001e27380078afe001e0048007a1c6001e15180078cce001e17880078396001e13180078a26001e02f80078c7a001e06a80078596001e8ce80078672001e0f3800785ca001e55d8007955e001e55280078f12001e80d8007a432001e2ac8007882e001e0fe8007871a001e23a80078036001e014800791f2001e47e800799fe001e02e800782d6001e7de80078742001e0698007840a001e2f38006805312cc014c85f0053262c014c01d0053267c014ccff0053188c014c4a300530e84014c2050a99006e571801b99fa006e10f801b967a006e2d4801b87c6006e080801b91fa12ca009c00100270a7c009ccfd00270ab4009ccf500270a8c009c00900270e2c009c76700270094009cd0900271d7c009c2e10027444c009c003002747c4009c57f00273b64009c3e7002707bc009d00f00270aa4009cf89002733e4009c0050027341c009d0270027199c009d22b0027004c00dc1bd0037208400dc8290037) (q (ReplayFast.packedGroup 6 0xfda034cd0100d333e4034c06900d70a6c67e4069923a019e03180679a1e019e613806799ea019e4b7826080cb00dc032c1f11a11016e67c805b80b601960178cf4800f001c67f406399f2018e1548d00809b01343204059806e342201eccf5007b2aec01ec02f0079015e0018d00809b0b8c68040419a02010617182d480770a6c01dccfd184d00a6663802989160132005c00b00530a7c680400b9a02002e687800b801600a614e802999ea00e2005c00b00530a6c67c400b8cde002e00580299a1200a628e802985e200a66878029888e00a61598029805200ee679803b812e00ee683803b80760e52014cd0f005300a4020c29d008333d4020c6c900b100fe14e8d008077343c01dc97700772b041e74039957600e60178039998e00e2013c027002d002e005803b9a0200ee178803b808200ee67a803b853e00ee687803b998a00ee01f803b8076015e0ca805784c6018a01dc03b19e900fe017803e80830a74680400b8016010667c804185363402005c01b001700c4005ccff00170ba4005c2a30017144c005c0e70017037c005cd010017098c005c66b0017018c005c29d00170a7c005c195001733d4005cd0f00170024005c04100170e24005cd070017015c005c3a10017002c679403b998a00ee072803b81ce00ee01d806581be019653580658202019655d8b4480c735e41fb406184c6340202ec1ab00bb0bec02ec30100bb19d402eccfd00bb15bc02ec23500bb065c02ec02502e1016667a8059805e0d1a02bc51300af19a402bc49100af117c2e1405386de014e607843280a3144c028c6690c35013e2b58d00807f19bc01fc667007f343c01fc037007d0136151804d854e013614d804d99ea013667e804d80120136609804d805e013655d804d80721982003c98b000d012e2b98006808f11ac00340458862001a00fc01f000d010e4c58006807b0a1c0034005800a154201dc28f000d00e612b8006806f2b8c0034033838e001a018c98b000d00be3f68006805b1cf400340298ea2001a013cdc1000d00863e680068037267c0034017800a125a009c9510cc100460038011857a0046572801195c6011a006c477000d002e003800b99ea002e55d8552800f33dc002cd01000b0004002c2af000b0a8c002c66b000b002c002cd07000b0034002c011000b196c002cd09000b001c002c66b000b000c002cd0f000b0844002c29b000b33f4002c26b000b0abc002ca67000b331c002c1a9000b00e4002c3e1000b00141fb401186de00460038011800600462458011998e343a006c007001b0a9c67a400b80160036003800d84221862005c00700170abc005c0290017000c005c00b001b3424006c451001b0ad4006c027001b3314006c149001b0a6c67e400b8006002e014800b8036002e003800b89da002e135800b8cd6002e151800b855e002e005800d832a00361fb8005800a0036003800d8536003667e800d984e003600680118356004613580118cd600461578011998e00462458011832e00460d480119822004600880138562004e04180138bf6004e09f801397e2004e0a680138a16004e26d801382fe15ea005c02900170084005c007001709ac005c00b0027005c009c3390027331c009c2bd0025005e00580178052005e0108017800e005e13580178896005e66380128017006c005c021001700a4005c66b0017002c00bc017005b001c016c29b005b0034016c44b005b0abc016cb33005b2c5c016c3d90915002e151800b8012002e243800b800e002e663800b8a86002e576800b801600b621e802d891600b60348cfc8017331c005c2a300170024005c48d0017002c00340298006343a013c66b004f160c0034021800e016a00dc00700370a9c67a4017800e005e15780179ace03b2003c007002f331c00bcd01002f000c68740079a02001e00380178006343a003ccf9000f19ac003c01b000f33e4003c021000f005c003c027000f33d4003c3e1000f19ac003c007005301b419540218006008667c8021802e00860148021805a008667f8021931200863358021800e00860fd80219a0e008626d802188a200866848021855e008613180218a26008600d802180420422016ccf9005b00a4016c4db005b005c016c66b005b001c016c02d005f05d4017c155003500b6013802d99ea00b667c802d802e00b655d802d876a00b60da802d805200b61b7802d931200b667e802d85f600b667c802d800200b6335802d800e00b60fd802d9a0e00b626d802d88a200b6684802d855e00b6131802d8a2600b600d802d821200b6311802d829600b626f802d84ea0e8a014c027005333d4014ccf9005319ac014c007005300a4016cabb005b0af4016cb39005b065400d40178006005e6878017804e005e67a801799f2005e55d8017805a005e1bc80178cd6005a016c003005b33e4016cd0f005b0654016c66b003500a633780298896001a013c66b004f009c014c0031a1d009e67c802680232bd4008caed04e100166808005800a00460018d0e800b194c002c011000b33e4002c007000b1144002cd09000b112c002c0050053181c014c2bd0053177c014ccff00530abc014c98900533404014c033005315a4014c2630053331c014c19500530554014c2d1005319e4014c03100532ce4014c4e100530c6c014c23b0053341c014c4db0053) (ReplayFast.packedGroup 5 0xc000c001001700fc004c06f19f9000e022800280030004004c0030013343c004c2af001300c4004ccff0013331c004cd070013001c004cd010013343c004c96b001319ac004c0610013175c004c04f001306ac004c2fb001319d4004c3db001308d4004c0190681001e68080079a1e001e4b580078cd6001e03080078bae001e02f8007809e001e0d5800785f6001e33a800787b6001e11a800780320cf2001cd010007341c001ccf5000725a4001c02f00070024001c003000f343c003c03d000f2aec003ccc7000f33cc003c487000f0abc003c031000f006c003ccff000f001c005c66b00170184005c23d00170044005c3a10017173403d40079a02001e6878007998e001e4b480079576001e157800799e6001e0048007805e001e00780078676001e5c2800799fa001e609800785b6001e25d80078016001e0b5800782da001e03f8007816e001e003800d80ca005a003cd01000f00c4003ccff000f33f4003c2fb000f006c003c001000f0abc003ccc7000f0264003c021000f19ac003c31b000f0184003c5cd000f0124003c04d000f1164003c3a1000f01f414c400380063402002ccf9000b3404002c2a7000b3404002c66b000b018c002cd0f000b33e4002c26b000b33d4002c96f000b0004002c005000f001c006c1bd001b006c006c31b001b0bc4006c513001b08fc006c015001b00c4006c91d001b33fc006c4a9001b10cc006c041001b0814006c203001b00a4006c02b001b124c006c48f001b0604006c03b001b01cc006c233001b2b04006cd07001b13b4006c55b001b14bc006c2c7001b344c006c07700a9001e002800799f2001e031800780b6001e00080079a1e001e67a800792de001e00480079a02001e335800784d6001e17880078a26001e324800799fa001e17b80078086001e67f80078602001e25480078866001e2ef80078082001e0298007857a001e00e800786fe001e0e680078052001e2498007888e001e01d800780e6001e68480078466001e00680079566001e0258026800b33e4002cd01000b0014003c29b000f019c67e400580d20016031800599f2001602d8005800200166878005800e001615780059a020016609800586de001667a80058012001633580058536001667e80058a26001609f8005800a004e55d8012800b06e4002c513000b00e4002c035000b3424002c047000b0014028c33500a3341c028c3c300a30964028c55b00a33314028cbdb0755001e00d8007855e001e03180079a1e001e67c80079a02001e13580078cd6001e003805186de01460008051805201461f480518a260146028806b8c4601ae160806b892a))) (q (q (ReplayFast.packedGroup 3 0x26430801c80073404001cd0f00070004001c513000719ac001c96b00070184001ccc700070bc4001c36f0007303c001c0030013013c004c00d0013001c004c2fb00130024683400d806233fa005cd0f0017002c006c053003d002e680800b80160036687800d8a260036335800d92d60036030800d998e0036178800d87060036128800d9a12003601b800d86060036019802280173404005cd0f001719ac005c06100170bc4005cabb001733d4005c04f00170c04005c03119fd000628980019a1e00065c2800192d6000666380018002002e1b7800b876a002e0c8800b99ea002e01f8cfc8003343c000c96b0003) (ReplayFast.packedGroup 2 0xc0a003c03119fd000668080018356000600180018016000668780018002001e289800792d6001e663800785e2001e33a800785f6001e07c80078032001e0e7800784c2001e2dd8007846a001e149800799fa001e142800796ea001e67a80079a0e001e5568007804a001e02e8007800e0026016800991fa)) (q (ReplayFast.packedGroup 1 0x66878001998e000617880018cd6000603080018a2600060018001800e00060008009809e0026011800999ea002655d8009876a0026128800980b2) (ReplayFast.packedGroup 0 0xae000600280019a02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000200000001202000000000000020020000000000000210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000200000001202000000000000020020000000000000210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000200000001202000000000000020020000000000000210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 113, 125, 181, 189, 192, 225, 255] 0x8000000200000001202000000000000020020000000000000210200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x13766727e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xc217c2d81f) (leaf 0x7e07c))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021f43c841) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x2bd)) (leaf 0x1822c450841)) (.fork (leaf 0x1e21c437869) (leaf 0xb7567236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x15eeb6294)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe21a433849) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2b446885) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104a07) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844c891) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x149e8c288)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1c218428821) (leaf 0x820e410819))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18e29c47887) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1dc33857) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13a26c4a88d) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1c43682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2a453887) (leaf 0x12ce524a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(start h 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 43 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1428d4)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xc217c2e851) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x115183) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf61b435863) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625c4a893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa1f43685d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023fc7d87f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x15369f53c)) (leaf 0x1e230458831)) (.fork (leaf 0xd219431825) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1c237450861)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1d633c668cb)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xc958b240))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x14227c4b88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x188f0a2ac)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfe1c43784f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12689c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x114201)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b4b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 46 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(bitC h 63 1 3 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x13b66f280)) (leaf 0x3543a8570ac1562884502a)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c430841) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e21c434851) (leaf 0x11c808))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1e23bc74871)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x165ec4298)) (leaf 0x17e2dc59897)) (.fork (leaf 0xf21a432829) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19e23c4580f) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1de33c6388f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x126645488)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1468dc)) (leaf 0x1822c456891)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x116a2b)) (.fork (leaf 0x15226448889) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1b234464849)) (.fork (leaf 0xf21dc3a869) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1141f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x181efc5f6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12f6574ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x145683286)) (leaf 0x1da2b45282d)) (.fork (leaf 0xc21742c851) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1121dd)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae32463847)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x2023c458871)) (.fork (leaf 0x1b626c4581b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x173ee02a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe21b43582d) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1181e9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a29442825) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1576a754c)) (leaf 0x16e2d459893)) (.fork (leaf 0xee1a433863) (leaf 0x1021e420839))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d639471863)) (.fork (leaf 0x19a23445885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1ec3583b) (leaf 0xccd92242))) (.fork (.fork (leaf 0xe218428849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c22844f899) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x158900)) (leaf 0x118a2f)) (.fork (leaf 0x10716f) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b23244c859)) (.fork (leaf 0x1021fc3c861) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x60040)) (.fork (leaf 0x1622a444829) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 42 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 77 [69, 109, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 47 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 63 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1408d0)) (leaf 0x1762ac5182b)) (.fork (leaf 0xc217c2b81f) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021f430841) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21b428831) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1e23bc768b1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1626bd296)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xd219c24829) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11218d) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1be3446788f)) (.fork (leaf 0x10c17b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x10e1a1) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x14c69128a)) (leaf 0x1e2304588af)) (.fork (leaf 0x380400610bc17028020) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fe37c6785f)) (.fork (leaf 0x19226444885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b232462849)) (.fork (leaf 0x105177) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225442815) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea35469895)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12de544a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x142e7e284)) (leaf 0x1622b45282d)) (.fork (leaf 0xc217c2c821) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14a23442805) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1e23a468871)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1ac3182b) (leaf 0x15229444885))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234464851)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023fc778df)) (.fork (leaf 0x15229442825) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1546a1540)) (leaf 0x1161b1)) (.fork (leaf 0xea19431825) (leaf 0x1da2b43682d))) (.fork (.fork (leaf 0x105139) (leaf 0x1c234450861)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1b63346584b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11a804))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422644b895) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3e871) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x4e01c)) (.fork (leaf 0x1622a452829) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 41 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 46 7 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x13e6754e8)) (leaf 0x1622b4558a5)) (.fork (leaf 0x10915f) (leaf 0x11221404805))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746689d)) (.fork (leaf 0x3043085109211421841802) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x19231442845)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc58871)) (.fork (leaf 0x13a26c4988b) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1696cb29a)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1d21e438869) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16224447889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d43685d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c62cc51883) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x150e9a28c)) (leaf 0x1e2304588a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x820e418829))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846f861)) (.fork (leaf 0x15226444809) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf21dc2c839) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1857032aa)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1c437867) (leaf 0x119882))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1ae2644b887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c69897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4004047e0f81e038060080)) (.fork (leaf 0x15229c52829) (leaf 0x1306594b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 40 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(low h 128 [126, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1448d8)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1c21842e851) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c237c6d85f)) (.fork (leaf 0x12e23c43883) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1e43b857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1776e72a2)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1c436865) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744a893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1171a5) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x15b6af55c)) (leaf 0x1762dc59893)) (.fork (leaf 0xee19c31847) (leaf 0x19231c24847))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1d638c51863)) (.fork (leaf 0x19a2b44888d) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x19a3144684d)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1422744c821) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2b5)) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21bc36851) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1b22644b819) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2022043f871) (leaf 0x12781e))) (.fork (.fork (leaf 0x10615d) (leaf 0x6604c)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 48 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(start h 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(filled h 37 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x13866927e)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021f438841) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x63e)) (leaf 0x20230450841)) (.fork (leaf 0xe21b434851) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1b22844c819) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x14b8e6)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xf21a433849) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10817b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023f47687d)) (.fork (leaf 0x1822844c821) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1458da)) (leaf 0x1822c4578a9)) (.fork (leaf 0x380400610b816028020) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x15226444887) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b2344648c5)) (.fork (leaf 0x101177) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1538f6)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe21b42682d) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2644a885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12581a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16e2a453827) (leaf 0x12d6534a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 38 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(finish h)⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x141e7c284)) (leaf 0x1622b45288d)) (.fork (leaf 0x1c21842f85d) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746689d)) (.fork (leaf 0x14a23444885) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1181c5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762744d81b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x14f8ee)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf61bc35863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c4b893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1e234466851)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x153ea053e)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xda19431845) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x2023846c861)) (.fork (leaf 0x15623c4688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x15787e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1de1fc3886f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e25c43817) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b899)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x118201)) (.fork (leaf 0x1622a452889) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(prev h 46 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(bitC h 63 1 5 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x13be704de)) (leaf 0x10f1ab)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x12621441803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19a32462885)) (.fork (leaf 0x1e220438831) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc688b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x14d8ea)) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21c434849) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c718a7)) (.fork (leaf 0x1622444788d) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x123896))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c62cc538a3) (leaf 0x126e4648a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x14fe9828c)) (leaf 0x1822c456831)) (.fork (leaf 0x1c61ac32863) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1922a448889) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21dc3a839) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1558fa)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21bc3582f) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x2023c4708c1)) (.fork (leaf 0x15229c52889) (leaf 0x12fe584ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x146685286)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1c21842e859) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12e23c44887) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce32463847)) (.fork (leaf 0x10a175) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x151872)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225449885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x12b64f278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x157ea854e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xde19c31847) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3346588d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023f47d87d)) (.fork (leaf 0x1822844e899) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18ff1862e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x10a16f) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644b819) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1141d9)) (.fork (leaf 0x1021fc38861) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xc3)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 42 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(prev h 47 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x13a66d280)) (leaf 0x1762ac4582b)) (.fork (leaf 0xfe1842f84f) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1021e438841) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e21c436831) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14c8e8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe21a432849) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c718c7)) (.fork (leaf 0x11518d) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x125e44486)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x14d69328a)) (leaf 0x1622b454891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1922a444885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19231444849)) (.fork (leaf 0x108177) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1b42682d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a885) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023fc708c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1438d6)) (leaf 0x1da2c45682d)) (.fork (leaf 0xc217c28821) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x3105209411822042804) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21d432855) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1508f0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1c43686b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1ae35469853)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x124818))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023fc7787f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x156ea6290)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19626c4788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121812))) (.fork (.fork (leaf 0xc214426811) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x18c711620)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10416f) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22644b895) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x5a034)) (.fork (leaf 0x1d22a452829) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 62 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x13f6774ec)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x10c15f) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3846e85d)) (.fork (leaf 0x111183) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa33462845)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1e23b4748b1)) (.fork (leaf 0x13a26c4981b) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x14e8ec)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21a424829) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22844888f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a233464891)) (.fork (leaf 0xfa1d42e83d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1478de)) (leaf 0x1e22c454891)) (.fork (leaf 0x1c61ac31823) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237468861)) (.fork (leaf 0x3103205409011221842008) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d42c839) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1568fc)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21bc3382f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2644b817) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x1d22c4548a7) (leaf 0x130e5a4b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 40 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x148e8a288)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1c21842c851) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6b85f)) (.fork (leaf 0x14e25c47887) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1151c7)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1528f4)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21b43282d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13a2644a885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1ec3783f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x15229c51827) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14a8e4)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xce18c23827) (leaf 0xe21a428849))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a27446885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x102a03) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c23045089d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x2b9)) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc34851) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1b22844c895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43c871) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf3)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 43 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(start h 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x137e6827e)) (leaf 0x1762b45582b)) (.fork (leaf 0x1be1842f85b) (leaf 0x7f07e))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021f438861) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2bf)) (leaf 0x20230458841)) (.fork (leaf 0xe21bc28831) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x14226444819) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14b866)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe21a433829) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10617b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c230450899) (leaf 0x124641274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x14585a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1c220430821) (leaf 0xc216410819))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13222443885) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b2344648c7)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2744d895) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x153876)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1da1f43886d) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13a2644a815) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 38 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 7 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x14167b284)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xc217c2e821) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x117183) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1111c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1e23b458871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x14f86e)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1ac3182b) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a626c4a893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1e234466891)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16a2a452885) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x153ea028e)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0xea1b432863) (leaf 0x820f41882d))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c236468861)) (.fork (leaf 0x13623c4688b) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x188f0a612)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe1c43782f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x116201)) (.fork (leaf 0x1d22a453829) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 61 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x13be70280)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0x1be1842f81f) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12621c42883) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e21c434831) (leaf 0x11c888))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778b1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x14d86a)) (leaf 0x17e2dc59837)) (.fork (leaf 0xd219424829) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c718c7)) (.fork (leaf 0x1422444788d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x123816))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c62ac538a3) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x14f69728c)) (leaf 0x1e2304588ad)) (.fork (leaf 0x1c619c32863) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1181df)) (.fork (leaf 0x19226448889) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21dc3a859) (leaf 0xc6585308))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x15587a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x2023f4708c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 39 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x145e84286)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1021842e859) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1151dd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce32463887)) (.fork (leaf 0x105175) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1e234458871)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x173ee05be)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1b43584d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x157ea8290)) (leaf 0x16e2d459833)) (.fork (leaf 0xee1bc33863) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ca38c51863)) (.fork (leaf 0x19a2744688b) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc214424811) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1422744c891) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x18ff182b0)) (leaf 0x1822fc588a1)) (.fork (leaf 0x108a0f) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b22844c897) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3b03e0700d91ac35064058)) (.fork (leaf 0x1021fc3c841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 42 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 63 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x139e6c280)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1be1842f857) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e438861) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1e21c436851) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x2023c4778e9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x14c868)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21c434865) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11318d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x19e32c6388f)) (.fork (leaf 0x1fa2043e87b) (leaf 0xd259d244))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1141a1) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x14ce9228a)) (leaf 0x1822c4568a9)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13222442809) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1d232462849)) (.fork (leaf 0x106a0b) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1548f8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1942682d) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc788c1)) (.fork (leaf 0x16e29c51887) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 39 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x143856)) (leaf 0x1622b44682d)) (.fork (leaf 0x1c21842f859) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3744e85d)) (.fork (leaf 0x18a29442805) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19e32463847)) (.fork (leaf 0x1ea1f43c875) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1e23a458871)) (.fork (leaf 0x17626c4981b) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1706d95b0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf61ac3182b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a626c49883) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1e238468851)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2b452885) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1488e0)) (leaf 0x1171b1)) (.fork (leaf 0xca18c22825) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x108139) (leaf 0x20238450861)) (.fork (leaf 0x15626c4788b) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11a884))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e861) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x54028)) (.fork (leaf 0x1d22a452889) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 54 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x13ee764ea)) (leaf 0x1622b45588d)) (.fork (leaf 0x10aa13) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3846e89d)) (.fork (leaf 0x3043085109211421842083) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x14e86c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xe21a424829) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1622844888f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2a4528a3) (leaf 0x127e48276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x14785e)) (leaf 0x1822c454831)) (.fork (leaf 0x1c619c31823) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1c237c50861)) (.fork (leaf 0x19226444809) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21d434839) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x15687c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xe21bc3384f) (leaf 0xb0559232))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x4004047f0f81e038060080)) (.fork (leaf 0x1622a453889) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 40 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(low h 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x148689288)) (leaf 0x17e2c45788f)) (.fork (leaf 0xc216428821) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x18e23c43883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfe1e43b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1422744d88d) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x152874)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe21b43284d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a25449885) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1ec3785f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14a864)) (leaf 0x16a2cc52895)) (.fork (leaf 0xee19c31827) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15a27446885) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0x10117b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1822844e891) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2b7)) (leaf 0x1822fc50841)) (.fork (leaf 0xe21bc36831) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1422644a889) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021fc30841) (leaf 0x12789e))) (.fork (.fork (leaf 0x10915d) (leaf 0x73)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 43 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(start h 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x140850)) (leaf 0x1762bc5582b)) (.fork (leaf 0xfe1842f857) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b634c6589b)) (.fork (leaf 0x2022043e871) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1e21c436869) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x114a27)) (.fork (leaf 0x1b226444819) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x161ebc296)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a433829) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10a17b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023f46e87d)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x124e42482)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x14be9028a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x380400610bc16028020) (leaf 0xf21641c819))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226444885) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d2364648c5)) (.fork (leaf 0x104177) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x17def42a6)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1da1c43684d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a885) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1ce2a453827) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x14267d284)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xc217c2c851) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3746685d)) (.fork (leaf 0x18a29444885) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023c474871)) (.fork (leaf 0x1b62744d81b) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16fed829e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xde1ac3184b) (leaf 0x13225444885))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023fc7b87f)) (.fork (leaf 0x16a2a452825) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1546a128e)) (leaf 0x1101b1)) (.fork (leaf 0xea19431845) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0x2702e02003906c0d014018) (leaf 0x20238468861)) (.fork (leaf 0x13623c45883) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1578fe)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1de1c43782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c64899)) (.fork (leaf 0x1021fc3e879) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x42004)) (.fork (leaf 0x1d22c4548a5) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 41 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 12, 92] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x13de744e6)) (leaf 0x1161ab)) (.fork (leaf 0x10615f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12621c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19a32462845)) (.fork (leaf 0x1e21c428831) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x168eca29a)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xf21c434829) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x15069928c)) (leaf 0x1822c454891)) (.fork (leaf 0x1c619431823) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6c861)) (.fork (leaf 0x1922a44c889) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21dc34839) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x184f022aa)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1de1c43786b) (leaf 0x119802))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x16e2644b887) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x20238460881)) (.fork (leaf 0x1d22a4538a5) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 40 4 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [67, 73, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 52 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x144858)) (leaf 0x1622bc5588f)) (.fork (leaf 0xc217428821) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3846f8db)) (.fork (leaf 0x14e23c44887) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19231c43847)) (.fork (leaf 0xfe1e43b867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11219b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x176ee62a2)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16a2644a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xc216424819) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1161a5) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x15aeae55a)) (leaf 0x1762d459893)) (.fork (leaf 0xde19c31827) (leaf 0xa213424845))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2744888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3446688d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c22844e899) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b3)) (leaf 0x1822fc58841)) (.fork (leaf 0xe21bc36869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc38841) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10215d) (leaf 0x64048)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 48 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x13ae6e280)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xfe1842f81f) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e430841) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21a428831) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1656c3298)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21a432849) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x11718d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c62ac528a3) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x14685c)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10d1df)) (.fork (leaf 0x15222442809) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d2364688c9)) (.fork (leaf 0x10a177) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1da1f43682d) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023f4788e1)) (.fork (leaf 0x16e29c43827) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 39 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 51 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x144e82286)) (leaf 0x15a2944682d)) (.fork (leaf 0x1c21842f851) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x3105209411021441004) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1d432855) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x2023c468871)) (.fork (leaf 0x17626c4581b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21b43584d) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1161e9)) (.fork (leaf 0x1a62cc49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1b635469853)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1576a7290)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xde1a433863) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ce39471863)) (.fork (leaf 0x1962ac4788b) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f61f43d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1822844f899) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x158880)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x10616f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1e23bc758af)) (.fork (leaf 0x13225c4a819) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc3c871) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x5d03a)) (.fork (leaf 0x1d22c454889) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 42 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x142854)) (leaf 0x1622b45582d)) (.fork (leaf 0xc217c2e859) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x113183) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19a31442845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbc571238))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1e23b474871)) (.fork (leaf 0x1762744d88b) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x16c6d129c)) (leaf 0x17e2dc53897)) (.fork (leaf 0xde1b435863) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x340580a012223044010) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1a233464851)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16a29451885) (leaf 0x128649490)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x15369f28e)) (leaf 0x1e230458891)) (.fork (leaf 0xda1a432863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846e861)) (.fork (leaf 0x115189) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a42c839) (leaf 0x120890))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x1887092ac)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1c437867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2644b817) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee35c69897)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x110201)) (.fork (leaf 0x1622a453829) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(bitC h 63 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x14968b288)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1c21842c821) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x18e25c47887) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21dc33857) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744d81d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1c43684d) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235469895)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xf216424819) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x15e6b5294)) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21c434867) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a2344280d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10317b) (leaf 0x122894))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822844e821) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2bb)) (leaf 0x202304588a1)) (.fork (leaf 0xe21bc34831) (leaf 0x11b886))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422644a819) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43c861) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x7c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 43 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c66ab82719ace09c66bb82719b1a09c66d382719b0e09c66c482719afe09c66ba82719aca09c66aa82719a8609c669e874084ab00a412ac25704ab083412ac26704ab09ac12ac25904ab09a412ac02504ab0954138c26d04e3362c138cd1b04e33694138cd3104e336fc138cd4504e33684138cd5704e3361c138cd671aed00a6014827184d235e2014c02904e309646b4402984d600a60148d5884d7099c135c26b1a91099e1338271841a34ca133c25704cf099c690425784de095e12b8d0484df33f4137c20b19fd09b61368dac802b0054137c26904df0964137c02904df09ac137c20d04df099c137cdc104df370c137cdad04df0094137cda504df0954137cd8b04df35e4137cd6904df3564137cd4904df34cc137cd1f04db3444136cc231a2509566d682559afa095661c8d7e804b36b4012cd93004b30f46ca4015804a0056135801580520056134801584b20056106801584ae00566d480159b5600566c980159b2a005612a80159a6600566a480159ab200566b480159af200566c580159b1a00566bf80159aee00566b380159aae00566a280159a62005600a826d9a0a09b668d826d8dd6344a00accfd002b005467f425584ce095612b82559a3e095669082559a260956682825581ca33fa012c255004b09a4012c259004b00a4012c26b004b0834012c267004b095c012c251004b363c012cd91004b35f4012cd79004b35a4012cd59004b351c012cd49004b34ec012cd33004b347c012cd21004b3444012cd07004b0094136cce919dd09ae106826b84d634d2106cd29041b0834695425584d2095612a8d7a84d335b4134c0031add095612c825584aa35aa12ccd5d04b3083c6af42558052095612a8d5a805309bc014c26b0053352c014cd4d005334ec014cd35005334a4014c0291a55095612a825984de353a12ac25904ab095469c425984d2096612c8d2684d309b4134c2691a1d09b6138826d84da33ea138d10304e34404673426f84aa09be1358d3684ab096412ac2551a490966134825984b23432134c26d04d309a467c426da20209b687f8ce484d70954135c2671a45095612c825584aa342a12cc26904b3096467b4269a1fe09a687e8ce284cf0954133c2571a11095612c825584aa33d212cd0fd04b343ec670425784aa095e1288cf284ab43ec12ad0f919bd094687c8251a1ee3372127d0b9049f2fec85a400b80163df2126c00b1ef5092e0058f788487002c7bb422d80163dd2115cf7300172fcc7b840098012002e64b800a84530024114cc950015001e00480079926002a002c005000f32340034227800a089e6458006844b0014112cc89000d0856004821598a6002a001c005000730dc00340018002000e619800284270004109cc31000508460008211985e000a107c001041f30b4001420d80020836612800284170004105cc21000508165fe820597ea303a101cbfb04072fcc606420197ea08065fe8c0a83ff2fcc0ffcbfb181107f6562800a83f72b0c00541f7957e002a0facabd001507c655c800a83d72acc00541e79532002a0f0ca9700150766548800a83af2a1c00541d5950a002a0e8ca81001506de53d800a8363002c0d8ca79001106b600581ad94ea00220d5c00b035729cc00441a9801606a653880088347002c0d1ca6f0011068650480068337281c00341999406001a0cbca01000d064e4ff8006831f27f4003418793f6001a0bbc9f9000d05d64fb800682e7277c003417193ba001a0b7c9d9000d05b64eb800682d7274c003416993a2001a0b3c9cf000d05964e6800682c7271c0034153938a001a0a2c9c3000d050e4e08006828326f4003413f9376001a09ec9b9000d04e60038139936e001209bc007026f26d40024135800e04d64d980048267001c099c9b1000904c60038131935e0012097c007025f26b4002412d931a000a094c7930015049e3c8800a824b1e3400541238ed2000a090c765000504763b0800282331d7c00141178d5e001a089c6ad000d04463558006821f1aa4003410d8d4e001a083c6a5000d0416350800682031a5c00140fb8d26000a07cc66d000503c6334800281d3198c00140e78c72000a072c6350005038e255800881c312a400440df894e002206ec4a500110366251800881af11ec00440d588f20022069c4770011033e23a8008819711cc00440c988e2002205cc46f001102de2358008816b119400440b388c60022058c461001102be22f8008815b0024056c45b001502a600480a988b2002a053c009014f115c00540a58012029622a800a81470024051c453001502861e78004813f0f34002409d8796001204dc39d000902661cd8004812f0e640024095872a0012049c38f000902461c28004811f0014047c37f000d021e1ae800081070d4c000407f8456000203ec229000101de113800080eb05d4004407382e60022038c16f001101be0b6800880db05ac004406b82d20022034c1670011019e0a1800080cb04fc000405b816e001202cc0ad0009015e054800080ab0294000404f8002013e0508002809b0004026c09f0005010e0008043813a000a020c0010083026c001403f800200fe04b8002807b000401ec095000500ee000803b8126000a01cc00100730244001403780de0002014c06b0001009e0348000803f010c000401580820002009c03f0001) (ReplayFast.packedGroup 6 0x11ee20a847990da2fba23bc18108ef061423bcbe708eb1b344414473882e14821b6c36d115d11c636684718f46222a237c2a508df08fc237c4c1042d11b65f5846d8f7e11b642087f888d7105c291402f97ce00be60f802f805e2f9a234ca1908d31df43a8445f88be40c2233c45f205d117622e908688cb117c819446388be40d2230c45d2111117e815845f844e40b222ed08308bb08a4842445b8826116e100845b90e2222a22cc3ff08b30f542254457856a115e1588457856e115e5f7845790da22b222ac8d708ab21b422ac72308ab104c22ac16b08ab05a445643e187c24122229c3e1208d11461f0904a886b0f848264433a0b610ce208905c885b428c216c4e5214910ae1ea842b8bd610ae2b285ae884f0a7c213cbd7084f2f34213cc03084f1304213c5670b5910765f8841d97da10765f7841d90da107646b841d91121076486841d91a6107620a841d8f3610763d2841d8fa6107665e841d840a10765a588ae8837001c23644198982169220bc4d9082f13441014415919e2fba209c6b908271b3c10043f194520fc61f88bf887f708941fdc52907250e8e29c83a3844e0e8a081c7250207040c5f743f997e20fe63ba89068747101c1d143f78ace16a2194c32917ed0fd646b890a812f238448540959806025604a8097812e177a1f9c775120d0fae0e583eb896e08621f4ca0d07d3285410043e1a0860f86002904487bb1e0c48343db90120df21ecc48f08d90f4e51e820087a328441e8ca21040108ee11d83d190b62faa1e7cbbb18050f365f683cb90da22221e4c08517cd0f1e29485a4832f300c0cbcbb7032f065c5de43c58cfa25f21cfc495073d0f0e06c83c381c214821dfc521077f320c28d43bd820a08021d8c16f04010e8651b8200873f0dc428d436d86da0e763e18204873713041ccc2390a310e5e3188be6872b125c1cac499072b2fac1c8c6570fe50e3e1f1838d8d062fe21c5c3e50891062e0c58216871315a41c4cb6918050e1e10f838583860e160e58202870702345fc43818da20e0635b870e86ff1784601437d901e0df60e3837d840a0df6114820286f70ebc1bdc3a703fd018e02e806380c60dee5f3837b8d8a1c221bcc5df18050db63dd836d90de22ba1b0cbed06c31e8c1afc6c5110505560a8815582aa0d764838bf0865b0cb45fb435ba1e64412142c28520090d66142900286af0a148004355850a3ffa1a9c2851ff9095612a8eb486a30954759434f84aa3ac21a2c2551d5d0d0e12a8eac868309547554015802a3902138c2711c590cfe1388e2a867b09c4714433b84e2389a19bc2711c4908461088e04866b0844701433384223802198c2111bfd0cae1088dfc805300a46f94323805237c2135c26b1ba90c761358dd284cf099c6cf431b84ce3672144c2891b050c5e1448d8084d309a46b9431584d235c212cc2591ac50c4e12c8d6084af095c6a9427584ea3502188c2751a7d08361068d2e861f0834696426f84de340a186c26f1a0109461288cf0861709446774305a1ee336a17dcbfd16810bce5fd857685e32fec2a142e197e60cd216ecbe705bb00ac16ecc1100590b6e27c82db8b8a113a16ac90b17e100d601a8be684a72fbc129c56704a7070c129c25305250b1624a82c485932fb4163c7a111050b161b882c589820b1611f8518857b2fb415ec2b1057b2fbc15ec86d110d0aee0ac82bb8cae0aee35f87088573111415cc09508910ab65fb82ad85ea0ab61b3832485572fdc155c9a1055726ac155cbf905570bd4192428d89ae0a3626f8202850b3fe4142c0011ff50956753825584263aa2014c26b00533764014c02904a909ae133826b84d60a12014c26b005300a46d342678512099e1338d8484d7099c135c26b1b110a266be82899afe1b0a142cda3050b36e4142cdbb050b00946ce426784ce0a161348d7484cf099c142c2591ac9099e12b826784ce355212bc27504af095c6a142759a7609d669e808b8cfe022e0458be6802b09c400ac0151c5d09c67108271842a388a00ac01504e300a4138c26b04e33874138ce0b04e30a04138c27104eb36f413acda504eb369c13acd9504eb361c13ac6e91afd09c61088271802a09c612b827184ce09c612c827184d609c613482719c3a09c614082719c3e09c6702827184fe09c66f882719bae09c613882759a8609d66aa827584ea0a166b282859aea3622140ce0b05033824140cc451b5909fe705827f9c1209fe6ef8c4e84eb095c13ac26704eb096413ac26904eb382c13acdd704eb376413acdc704eb36e413acda304eb09c413acd4304eb355413acd6504eb35d413acd8504eb35fc39c42719b8e09c670582719a7a1cea00ac211002b005470342119bf208461088dfa802b0054138c26b04e300a4138cdf504e337dc138cddf04e309c413acd8704eb369c13ac25504eb375c139cdc504e7312c6e3425584aa36f2138cddf04e335f4138cc3b1afd00a6135802980523632135c26b04e309a46bb426b84d609c612c8d6684d7099c135c26b1aad005612b801484cf095c133c2671a89095e12b8271841a34c212bc25704e309bc138c25104e3346c138cd1d04e33444138cd1304e3340c138ccef04e333a4138cc1919d5005600a827184ce09c61358271805209c6134827184b209c66ee827184aa09c66de82719bb609c66e382719a8a)) (q (ReplayFast.packedGroup 6 0xc8e391820086172fe4185c08909ed0a063d282818f36135a13ac62f17cd09c633d82718d0609c627b8be684df09845ff426d84c22ffa128c44d04a3321c22540f781ee07fa106c2511b69005600a802984e200a6014820d84ce0836144820d84d2083612c820d84ae083613a820d841a09b6108826d9a2e09b6689826d84da09be5f5826f84de0a065f3828180be3442137c02904df099c137c28904df09a4137c25904df095c137c27504df0834137c21104df345c137cd1304df192c688426d805209b6133826d851209b6134826d84b209b612b826d84ea09b6106826d842209b668b826d9a2609b632c8d10805309b4014c26b005300a4137ce1904df0a046da426d805209b670d826d866a09b670c826d84fe37b2128c25104db0094136c31b1b6d094613682518422094668b8251841a094613a825184ae094612c825184d209461448251804a3662108c26f04230944108c30504233364108ccd704230c2c108cce9042330546754029842200a60148323863a0c8e6e383239b8a0c8e191868d9bbe312a345ceb70d1708ec75c42b38d160ace5f782b38d1a0ace5f882b39e920ace1598f468d171a2c347cc030d1f3d24347c8ed1e8d1a367a4868d91c63d1a345cf490d170adc7a34689a03e1a2611290208d0f4144343c3f1209d1a1683d8685800e41f233fd08d0cff12648454679a12619e600490948cdf19bc33ccbef0cf3435433cc38921a519c65b08bee8cdf4354337c53b21a5193e861864fa18a193e32786659692300a327c66517fd0ae635a8200833b105c1bf40a18a02193a048c44501231124048c2b901230244050c0a103fd05b60b68bfe832b06740cac195180919b67bf866d922e3e02335cf970cd73e64335c9370cd724ac60342ef97e20bbe0ae82ee88330a7c20c46698d6e221a299c5330729197e63685608cb719345f3464f971a169231dc2ef17e118e65fc8639930e18e63a4898288f72fbc23dc8d70c7507de2e8864e82db07f40b6c1f102db0ddc0b6c36b02db19040b6c1fb02db2fe40b6c63902db0dc40b6cbf702db321c0b6c1f702db1dd40b6ccb702db2fc40b6c2a502db06440b6cbeb02db195c0b6c23f02db0bbc0b6cbed02db11ec0b6cc0302db23bc0b6cbb902db18640b6c16d0cb7197c32dc65b0cd31744334cbe70cd312a4334c7b10c59197e5f6865f97f2197e341865f8cbe19a62e5866990e20f42333c1710401199686186658a7a4312331cbe70cc305fc330c189082d197e0c8865f97d6197e5f6865d8f42222a32dc2a50cb7174432dc23f0c9f13042be46418e76190639e85ca8c7f222c5f6463da1ce43aa31dc86d082911de23b8bec8c73057431cc77f17e118de85d86378a0242f22b9c86d0ae50a4e1498bee832309845f8418d832206360c68c048c6b0c7c60245358e9a14d63a585ca86df0dbc29a46318992080a30ac5ff0c2918b611f862d8982087a315cd930c571b746ca40b98a3a02e605c85188c53390c314c7c51c89188e3e08c068afb15f410f45f9811a17e224cc49917fd18865fc862193021886663897e81fb03f4602461f8c5a2f9a30ecc030c3b2d2430c432d864e0cb660b832c8c37083413a4619977a300a30bc60b0c2b0ed422246118c8e18b2302cc050c0b01440dc45fb9efe17ee48f8f808bf32fe42fcc08b0bf302142fcc9830bf324545f345d58baa172a2f3c3710bcf090422245e187ce178626085a88bbf1b442efc6db0401176610c85d998ca08821d6cbf1075b17241d6c23f05dd0e9604583a5811a172a120c3a504830eb42bb423b848208ee11d8bf0848b09142ebc4c1043517565fc85d5995a261a2e8c80f0ba307345f745cf9806173e5dc85cf99862efa2e5c98117f1172615885c98566171e5dc8c028b0f0f542d245838a3a160e28c858381ba160e05c820286972fe41a5c3490697307c1a5457d983a086a2bdc3ff0af7101c0ff44758f4611d22bcc0850af305fc10b44598bd611621cac495072b0e545fb457781d615de07981fe8aeb266c2baca9f166915ce46b88ae80b72fbc02dc28f00b7016c149456f84c215722b6cbf10adb1e14484456992c215a64b58c0680c71c24031c0630ad3196c5fb455d97e215763ba8908856f0adc2aec8e317e1153e493854f925e12aa2a6c9e70a9b27b4100410381fe040e08181fe8a93236c4844545934215164d58347868e2fe22a1c2c717d91506293854185fa0f6205ec0bd0a8303140ff453b8a7615062ba8c028a772da429dc56f17dd14d64d28bf88a671e845f5453190da14c6439852d85222fba295c8530a572164295c8610a572fac288c181042d143632387f28a0b0a9c282c3e70b4914062958bfe89f3021423744f797f213de1b384f585ea0d1a276c9e909db278c10044e98eae13a6655875481b3085c06cc22101b301bc06cc0d90405030e26282168177030c05dc0bb03fd139e43684e791d622ba192c32517ed13963ab84e5996a1d6a271c4cd0b51135e57984d795d60812267c52b1105131e57f84c796020812255c71509571c7c603439d8f760e72213cbd3084d12a65f384a98cfa129e48a862c894b17b4252c29b094b159c251c5ad094732142d5442b87aa10ae2b2842b8bd610ae21584a198ce16aa24fc3690a3112460c284918f4e2faa23ec23f08fb130423ec6050a3111ee15b847b8562) (ReplayFast.packedGroup 6 0x15245f8447588ea2fb22b6c1510ad911c62388bec87b3001c1ec43f587ea2fc21eec3dd17e10aae4d382aa858b180416243a38cbe2ffa017c02f00690a561d383a2808b082c022428f852a2fba10ac28f17dd05e610a817885170a2c5f745db8bb6300a3e3c8d317dd1ef64848bf08f7324345f84327864e2fda3dbcbb718051ed65da8c02806300c45f3402d805a2f9a0dcc1b917d51ece4688bee8f6322145f647ad91122fb23d4c88717d90bc629e82f0800300044c947a7930a2fe23cec00514151e664bf8bf88f2f002456346b180061ac23cac22915391e4e4ab8bf68bbb177460145e38bc6300a3c8c98317f11e3e4c38bf8841f001c54540ab841e02aa3c6c7f917d515862b08bfe8f171fd45f547898ff62faa3c3c7f317d51e163fb8bea8c6718cc5f3477f91062fb21a4c34917f10e4e1128392806700cc5f3402b80562f9a34fc20f0d3d1db64ad8bf68ed325545fb476792b22fda3b2c95317ed0f6e0e983da8163086c058c2170163072c058c1c3016302c410147638c061d8e1f185b08ec3180c3afc36b0a311d3e4be8bf8871314ec1c4c38917dd1d265548749954608123a3c22513951d1658287459606301a332cbeb0ccb0e743fc453d8a7a199227bc75109ef1d6c27bc13d09ef063c27b422f97da08be35f82c88427084c117473787c61cd61b584448423084468b468b8d163aea399c68b1d791cc63458ebe8e5f3c4478a472d9e223c5a395cf111e251ca679c8f3c8e0f3ce479f47059e723cea159c2b31e991c0e1598f4e8dff0acc7a546898d12409237ec68920451a1e34390548df71a1c82946858d0a41fa33fc67f211d19e633c90968df31a2c76046f58d163b0a377cf111e311bb67888f1a8dd73c4478e46e99e723d02373cf391e851b9679c8f448dc70acc7a846df85663d4a36cc689204d1b5634490288d931a1c82b46b78d0e416235ac68521011abe33f90908d5b19e484c46ab8d163b12354c2b31ea919be33790d8805300a471f46378c6e4302327c64f2191005600a8e588d4f214c353c8550a310e461c88bea8a7b14f45ff407b839201ee03d85d88d4b159c352c4c10d4b17a42d6438395b60e0e56b83838706085a351c08d0d47133410b42918aee0a42350c7a30d431e84350cbe70d4302140c5469d98061a760b2869d82d22eea34dc7a70d371e8c34dc3c908dd1a665f586998fea1a6609287f28d2f098c5ff469190b21fca286cbeb0a1b1e8c286468d9426177a33dcbeb0cf71fd433dc89f0e21165e0458597810a165e3aa8597996e1d4a226ca25089915060458541811a1d4227bc1130401113656b8b9a816f2ffc05bc0b7089b1254226c37108f909c65f6827190e209c635b888a816f2ffc05bc263016f02dc138c68d04e309bc138cbeb04e10df63d1837d8f420df63d3837d97ce0df6042821884e327ac138c9e504e332e4138cbed04e3164c138cca304e3165c138c6bf04e309c41bec44d06fb300c1bec56306fb159c1becbef06fb21b41bec32306fb222c1bec88706fb11c41bec75d06fb232c1bec79b06fb075c1bec7a106fb1e9c1becbe706fb022c1bec54106fb0df410c444d97da113635f844d93d611364f2844d997211365e7844d8b261136651844d8b2a113627b844d889a19ee33d86918ace1a462e786918d2a1a461408691966e220a33dcbef0cf721b433dc8e90b171c8c20a444d97da113635f844d979e11362ef844d8402113622d844d8e221136334844d850211363d1844d8fd611363f2844d971611365f3844d966a1136042844c89ef27ac27bc9e509ef32e427bcbcf09ef2fb427bca5509ef28dc27bc20109ef116c27bc66909ef0a0427bcb8b09ed09c65f682718d7e09c64f5827193ca09c665c8271979e09c62c98271994609c62ca82718ea209c63ab8271811609c6191827197de09c62b38271980609c6138858b8d22162e59b858b8d2a162e2e7858b94aa162e51b84f797da13de35f84f78bbe13de22d84f78e2213de3f584f78fca2cd2138cad704e32e2c138c36104e313dc5f340b784de02de5f580b78b2602de2ca80b7816e09c656b8271971609c61b0827186162f9a05bcbff016f2fb405bc3c1016f1a3405bc697016f1afc05bc591016f162c05bc26f016f2fac05bc593016f328c05bc595016f165c05bc691016f2e0c05bc141016f2cdc05bc699016f057405bc2e3016f1d4405bc757016f022c05bc371016f1a6c05bc871016f21bc05bc86d016f2fbc05bc567016f15ac05bcc03016f135c05bc271016f022c05bc21b016f085c05bc1c3016f073405bc67b016f080c05bc189016f02dc34ecbe70d3b19f41a3467b97fe19ee1e0867b845219ee242867b840a19ee2b0867b958e19ee33d869d83361a760b282008d372fb434dc88b0d3711c434dc7a10d37062c5f3469986e2111234bc58b0d2f165434bc1510d2f0dc4222469597da1a5626b869585021a4e437888a8d232fb4348cca30d232e6c348c8870d232f0c348c86d0d1f300c347c56717dd0b1e1638bec8d1b162c346c26f0d1b2fac346c5930d1b1654346c5970d1b0284346c3610d1b2f9c346ca2506150fa64f283e88cd32fb4334c8710cd119ee5a4867b8b722efa2dbc5b70cf7300c33dc8ef0c3918be083862f821e1052286c50d17d51516436888a889b2684226c545089b0bd45fc43238e36))) (q (q (ReplayFast.packedGroup 6 0xdec3f9c44b0fe7026c2b047ed88961fb663d84488fd70dc422247e385fa106a0cac18d032b065410147e180be06e2354cbef0d530e24354c68f0d511f7e52282008fb32fbc3ecc3db0f651f3e04f81fe8f933f343e4c9691f951d8e7d587639f4e1d8e3b187c88f972fe43e5c6d70f97177c3e5cc070f97066c3e5c18f0f97265c2e547c99f861f267df87c99fb61f267eb87c98dfa1e4637d8791a0221e4680787918f921e461a88791a0de114a347c8d70d1f2384347470789ae300a0ddc1bb04051bbe04586ef905e0862356c82f042d1aa643687b28d1701bc345c2030d17120c345c0d30a41185e1b886168d131d3c344c7910d1304f4344c177040119c62b3864f9806193e26b86188c972fac325cc5d0371017e02f864b8c962f9a31bc0bf0c6f031c0ff461b8af6186e1bd844a87830f045ff45898cee301a1a9c353201516067db8fd486773e147ce432b9f0a3e8a121c32b04850966195825886633b9435643179dca0c5a186c30d1d990c3e7308e7a8567398474042899c6e3922134ce371c9d08b6134828884571bbc115c6a904571a2c115c22b045b08b4159c2b3061f1a24187c671061f193c187c30f066318dc198c61b04af162412bc58104af0cec12bc2670661084610882568df30844383420d8422083237ac2110f9d1bbe10886f88d53084437a468b84221bba115c211045508b6108822c85670844159468984221aa2338c2110d15193e1088688861f08441874637842219c230dc2110c9d162610886368b03084430d433b84220cea198c21106611186108846088c7084423142678422099a2bfc2110f950c6e108831a8a97294451944f396da2d0a166c2cd0b110ce6279833883bb13cc0ee44f189e613c20d3c54b034d09ae2c0857e841b083413547cf841a373a3e5c20d0f9d0c6e18d87ca8e0f0c6c383446188c2372a231c4631b95095e12b8dca8f9f11846e847cb88c63742383c2571ba1099e12b82668cdf19bc870424fa152093a381d0a90e05114e22990a0886b10d438347c9886a419a142cfe105091bfe7f086fe8ec73f7c37f47339f5e3f1a398cfad1f8d1cbe7d78fc88017002c7ca46ed80163e4a36cc6ed1f250d1636c83448dcf1b6437346d58daa1b9a396cedd1de91cae76e8ef684ab3a2c12a46879d1a0952233ce8d0d0d005600a8e72866b0054738431d863a0cd2135c26b08cd11862308db084af095c6d8446384ae118a394d0e521d50c1667483048e0b33ac182445d99d61172228c451213d0f861f087048e0f0f84834435187c2418a1a7c351069d1c161a89064869f0d3c830425784ae3662106c2570419118612b84608cdf433c337424fa166093a381d0b1049d114e8398452886b405421a42859fee0a1237fcff505090d667f983588dfb3fc41ac43579fde0d5a37dcfed06ad0d567f4835486a73f9c1a946f98df23f4237ac6f51f711be637a8fb48ddf1bbc7cf46f58dde3e6a115c22b1f0d1bbe1158f8280173dbc00546ed9eda002a126cf6b04991bae7b4824c84973d9412542439ec6090a374cf61048508b6374822c84b33d74116422b84b208aa374c2591ebd0d1679b83448dcf3cd41a243439e660d0a372cf3106850d0679783408dc73cb41a043379e560cda36fcf29066d0ace36f82b286573c94159425984b20caa36fc2591e4d1b6678786ea8dab3c3437546c99e161bb235bcf090dd91ad678386ee8d5f3c1437746ad9e061cb2355cf010e591aa6354872e862f3bf4397425984b20c5a354ceff04b30964771468b9dce096612c8eca8d13096476742559d460952343cea504a90c5675083148d0b3a7c18a43139d3a0c4a33fce9b06250c4674c83108cf33a5c188430f8cf20c3a186ce93061d096612c830c8cf33a5412cc2591cf119c673e825984b2397a327ce6304b3096472346379c96096612c8e348c37096471c433f9c2e0cfa29dce15067d0cf6709833c867714ec19d42899c1e0cea12cc259051114ee12c8e10866b37bc19a44679bda0cd2199cdeb066511966f483328663119419842699bca0cc212cc25904d111966f3825984b23722133c2591b990836133820c86370c6c106425984b236ba231cdb304b309646cb446184b2366a108c2110c350d6e877835a88bf43c41ad430599ae0c1222eccd90609093e327824f849e18da229c4530d591146228867888a7114c357445188a219fa229c45308c11146228845c88a741e435a4451a0ee1a1221ac4350d6d0f861f086c886a30d44343434f869e1bea21ac46308690f8622f845086a30d441f0434f869e114a231c4632081117e22f903e86a30d4481e434f869e40ea231c67108c5117e29d846486a30d4422f434f869e119a338d01d0da914ee80d86d886a34064344434fa02e1bf2115cf5b04550d1637286a886871b9c36f43418dd21b8a19bc7070e050ace39482b286571bfc195cf230e090c5e77d872a84ab0954355431586a21bd2189c34f0df10c461a28730861f0d0c399430d8d160c3674883408513383419b42699bc60caa12bc2570511096612c831684af095c1344259861a0c5212bc25704b10c36189830d9aa20c36188830d9a2a0c3a182c30d060b0c14676445b8a7619c21dcc3b9057727c45fb409188b62fb202cc059012105760ae82ba85b7326c16d469b897e1d8a32fc7a10d350e0e56c83828a93) (ReplayFast.packedGroup 6 0x2224222418f820e063e0c7820092b72fb44adc86d08e1243648685189027037440949598a0225665bd8959871216aa4abc3df03fd24865fb8921922a2482273c7d109cf139c4abc8b112af10544abc1730645255635f87a892a70c8c3ab493382a224ce4f7893397fe24ce306893292a3266c4a8c99f0a3109fe1b5827e929b17544a5c9671297257c603487f97ee21fe326887e92931e840c545db822e176e3f184168907022c241c683042d06fe26c81bf890614820ddc1bf03750b760c082dd97da0b7640a8be682df3f340b7c96d1f95032660180c98bb603262ee80c9819205be2b18202806f00b401bc2dd006f00dc602412382de048e09189498402252651a8c068fc712343f1494582f625160c18202866b24443a342f797da0bde3d482f78efe0bde43682f78d5a0bde5f782f78ea20bde2b382f787e216a213fc4970a3109ce1068273867e09ce29d827384fe119200ac029002b0cd400ace5d002b396c00ac01504e7390c139cc571c89083618e820d841a09ce6ef827384e60bda465cfe31197232c7f24943a06e250e1dc903891874274461c4c3213500a6014881d9c6220762488e32863b344c18ecd11063b207418ec65917d5005672a801485ef1bd418e415385ee054e4618bf68287054c0a1c1430c3d250632b8708927b0eec49743db90b60f6e1ed8bee92770e242d649399efe24e617f8f80926f037c101482b97ee20ae32c882b8c8e20ae415893785ea2f9a148c29117dd15fe1f785a4833b0674601431b863615fe012857e92670ee449748b3817222ce459851c925f0f9439a4927892a22161b88518822f147408bcc7d0a4104460888117822e1052087cc03021f043c44249258bbe1c32491c7cd115d1f4615b87d083e307c41ce49218c9a1d9225bc4b71243072c10d48cf8116233a48fc91f0e9d232643788c8895f146c257c51d095f11fc2574919817202c245acbeb116b22d43c6490d8172243628e890d891622ca485c141121705ac1914909839a0852483c86d06d9221e768888691f718d419648f997da23e620988f9812223e60a0877e893f125424f48bb91762faa47bc0cd03fd22ee3d088ba91e34024478c377200d23b630788d9944a236646c8bf891d7072c14943d985fa0f6226dc4e709b5239e7cc88e798f23e5a472cf7f11cb0c1c7c048c197da23064608bea8e4b371c392c7251b890f6e73b83db87b639d21f5c21907d70fac472c1c3040523661b388d387e2234e50d844491a302c4468c4b711a3080c468c1c311a305fc11048cf839a0882466cee90d55232e7e688cb98fe3f2a464cc0311930814464c4d711932d1430c48c795d61872461cf7f118724647c041d98b8e07660ec83ce91831994460c63f118321bc45fcaa1117f2a9c10248bd8aee2fba45dcbeb1177199445dc39d116b32cc3c448b381c2080a453cbeb114f1e24453c787114f2a9c1ce48a38f12228e65d878490cf2d74433cb5310cd22761588c0291271e94449c79b040922364cd88889117022c3a8471d8e4e1c72444c3e517f1221e77488879f12221e35588878dbe1ba23c8c32b0f233f043c8cfdd0f231bf43c8c33b0f233ef43c8cfd90f211c76081871d8e3a221e1138200895f12bc101488587420f3a441c1030a591f464778c028f9b1f443e6487f92321d921d8c19907611f363e6820490f324543a74875944a2fe2435cad710d72b6c435cbf910d7085c435c08910d71504434c6cd17cd219e60184db85622fba269c4db09a7134c10148658e4e219638e820090ab21545f8410f9152043e08788ae90c718d419348618e2e21863908c0685ef3dfc17bc2f71f01216e73b885b839a39d242ac23f10ab17dc31d47ad97da1eb643787ad8f361eb2311c7bf0c452026407880990120812248c49117d91a6632386998cae1a665f3869990aa2fda196c32d17ed18ce3c386338d3218ca42acbf910ab0da427a48498d7a1d4208fc08b023f047c424c6bf10930fc43a8483f847220fe24d85248e3319cc38cc7590e331c6441fc721040120f63ae883b8336188241cc05d055920de6018837856e176a419c2b7180520c64b2879690572fdc415c3690649209e175835c90470c8c272481f8c06207e24d881f86e20e6a40ecd11103b017c689481b9d8e206e4398ec88c874294321c28d214509d67e682759f9609d6408827592c6301a073cbe701cf190c073c71101cf039c13a4363881a0d8e1b1844e8d8b31540dc4185830a1b160c086c58efe1b163628be68a5f14bc40dc2f9083518d618c8634902f402440bc36f200d205636288158c921c221d0ca3b0741204e065820289eb2fe427ac08909e920467e6881192de3f2a190cf9906430c847cb44f589ea2fe2319c1d709ad049e0938633824a22ba1d8c107076109d65f3827584ea18ce65686328d8f0e743c546ad81161ab21bdc44506f711241bdc09f06f50ae636382b890171a3c16a47f3874e1fca402c47f100b122c101480197d6200655583908fff2b2c10247fda0b61ff6249905c8ff742943fdc4c721451f7e04587df811a1f7e04287de8ff32fe4253c4a717cd1f7e30f87df922a2fe2253c649094d124e52387de8913124c244c48904051fd685287f595fa428a1fdc5ff07f70f9c1fdc0eb07f71fd41fdc37b07f7031c1fd47f788961fde2da85608feb03ac3fac5770feb)) (q (ReplayFast.packedGroup 6 0xef61de88b08a3f08ec28fc6a706b3326c28f43579f620d5e473833a84ff3f6413fc35904ff0d5c13f497d881a3012333c10d0ccd25e62ef88aa8f271e4c4bcccc70ed109fe216827f91e209fe807835081ef182c13f40ed81da03da4b5c35912d70d444b5d00f06af1bec1abc35712d7232c7e949678476259e42589678a36259e24d8bea929f0dc4223440b8bbe22c2201cc611069000e20580038806000e2498003800607fa1afc7ab06bd234e3ba88d38d7a1c2241cc83917ed230e2628398878b2fe41e2c915078922361308bfe8a472234461412583ae0496092820482e722bc0b9c1731161035e06b852381a60dfa1b4c3690a471254291401b97ce006e382801b8036117243fc33d12c10c1e3b2830790fe0c1e1838be6918b3c84462c8c51e3d200e73b8803900639d21a8d01106a310d41a8c35111a523964728f98926b127c5fb4931809624c6007803091cb24d47cb415391ca054e0a98be691a741bc229488b9c8a222e3e68e42820b1c24082c1050e15131e26387b48fbf1c2c3efccb70e191146836845082331b4c08cc1190e211e765fc879d8c461e76306879d8ce6188239fc7850e7f225431f460d8f7e18363e0860d8ad20e722e3c2a30d4110b6856842d885a1c0a2dfcf990b7f24c47cb4541941e15064b2879c85db21b445842eb82fe0bae0e1822283231afc0c8c7770e110406304810187ce0406153810185d604065f68101820206461bb81918cae06460a881918a820646222819193e2064635f81918e12064638681918e9a064639f819185da06462608191832216fe11f863a83230a9c0c8c15103232fb40c8c6bf032306442dfc65f0efd06463e881918892064659d81919672064659b819192b206465c181918b6206465ff81918db606462df819186f606466018191800606461008191948a06460ec81918b8e06463ce819183ea06461ce8191840a06463cd819183221e12175c60905d5150632b854193de150653485418e121afa175c3e705d70a9c175c2eb0a8314042a0c4c10b490bae5f682eb8cbe0bae35f877e820304043ba42df810a0b7e5f382df8f461f7a080c88b0203240c080c2eb02032f4c080cbc702032ffc080cc0302030b7c080c1010a8308fc2a0cbed0a831afc2a0c60d0a8305442a0c3770a83195c2a0c7110a831c242a0c6d10a831b4c2a0c9f10a83253c2a0c9330a8315342a0c4470a832fe42a0c4110a8326742a0c9950a8309842a0cbf90a83283c2a0c7870a831e2c2a0c7a50a831a842a0c6230a830e742a0c4c30a83259c2a0cb5b0a8318842a0c0e90f390406445810185d604065e8810192f2040611f810185be04065ff81018c1a0406481810186ee040632b810185ce0406130810197da040635f81018e22040638481018db6040636881018dae04064f88101929e04064f681018a9a04064b781018a82040646981018f160406080896b898a25ae3ab896b8f7e25ae4b58bf892f3222c4bcc90312f32ffc4bccbed12f31e844bcc65712f309844bcc78712f3253c4bcc7090d7d25c63a1897196e61052175c2eb17d90bb624c82ed955611f2175c88b05d7240c175c97105d70bac176c2ed12f32ffc4bcc2a512f30ddc4bcc65712f325e44bec99b12fb2fe44bec15112fb05744bec3e312fb13344bec9ed12fb279c4bec5a512fb1afc4bec4cf12fb1c444bec49112fb1ab44b74979854a25e632b897988fa25e62608979872a25e623f8979891625e63508979892225e63d089798d5a25e61c389798d7e25e63ad897997de25e6384871b8e3625e6391854c92e30a944b8c88b12e3240c4b8c37712e3195c4b8c6bf12e31c444b8c70912e32ffc4b8c16b12e327c44b8ccc912e327b44b8c60112e311144b8c3e712e30f8c4b8cbf912e308fc4b8c4c112e1222e5f6888b85ce222e1bb888b8cae222e16f888b85ca222e174888b92f2222e35f888b8e22222e384888b97fe222e445897d93e225f6664897d888a0f9a4bdc39d0f0925e65f689798cae25e635f89798e1225e65ff8979929e25e613089798cf6243a4bbc8e1180525d646b8bee8c6312d431844bb897625d6245851892df25bc3a8497381122f9a4b8c37712e31afc4b8c99b12e325444b8c54112e31e841ca488b93ce222e4f6888b90b2222e425888b86ee222e26085418a32150605c85418a82222e5fc888b9046222e272888b97de222e0c7888b911602c22a0c96d0a83022c2a0c54112df063c3ad496d818625b610d896d80d224324b5c99510c11d8625f876092872fe44a1c99b128718844a1c74f1287066c4a1c911040112ce2b184b3896616ba461c9a91187269c22244a1894216ba40ec563103b12d42d7479191ae1e46347879197de1e4614f85aa8ec7212c3b1c49717d50f861ff844a86df0dbc1f0c9a108890d3e461834f92861e4219fc8c3067f250c3b1431d92860f8212bc943069d08ae18e822b903a08aa12ac81d04ab0c7412b420d841a0cfa00ac01504a91a1e00a868688cf00542334211863a084237cc31d0df1118618e846088c70c742314267863a099a18dc31d063509a640e82688a77083429d46f5863a1bd221ac94308690a2640e828888a7230c2294451918611421a8c94306a1258640e8e3a92bb207471e40298052395a289c0291ca9141e28985078a0e062a444c9a7111326a4444c99b1113) (ReplayFast.packedGroup 6 0x54104c20704132ffc104cbf704131244104c189041305fc104c209085f1214217c203085f10bc254c54517dd10be25a842f97e210be304842f8ad610be2ad85ac84131b3c104c49104131514104cbef04130054104c20704132fc4104cbff04132fdc104c17f04130624104c3b504131824104c209085f2cfc217c561085f1304217c5a5085f16b4217c439085f15ac217c32d085f0354101435795aa1ffa104c6cf041312443bf42078922081e5f682078d9e081e59c877e83f3246c3084015802a07e65f681f98d9e07e624881f98c7e07e614f81f990da2fba00ac491002b00540fcc13703f304e404841e99f7607a67de81e986ae3eca064c6610a39005600a80c98922032606481e98eea2fc2064c29701931d9c5f74015802a03265f7829e802b0a9400ac01501932fb4064c18101932f9c064c6cd01931244064cbf901930aa4064c0c903d32fdc0f4c9b1103d03265fc80c9830203265f380c997da032636680c98922032632484a8802b0a9400acbf1002b10bc00acc03002b2fb400ac1f9002b081c00acbf9002b2fac00ac549002b2ffc00acbcb002b0aa400ac927002b2fdc00ac015019326e4064ca11120d0056248801583d2005673a8015841200567478015819200568358015885e00566018015854a00567ab801597e2005646d801597d6005672d801597da00563dc801590ae00564438015853e005678f8015840e00560fc80158a9200565e5801597fe005649380159f6200565fb80158cda005647880159c16005639280158dea005615480159bbe00562328015867a00564b08015a196005686e80158bfe00561ad80158e5200563378015a15a00565fc801589da00560c4801582fe005632180158e06005677080159036005629d801592ba005672980159cd2005674180158cfe005676a80159dda005601480159cda005674380158d0a005676c80159de2005636480158dca005637580159f1e005600a86e18e5a1b8637386e18db21b8639986e184be1b863fe86e197da1b8640d86e19dc21b867f186e197f21b8677c86e18c521b8643686e18d5e1b8672686e18c7e1b8637186e19cca1b8612586e19cfe1b867c586e18cf21b8676886e19dd21b8635586e18dbe1b8637486e19f121b8619f86e19f9a1b867e586e190221b864b486e192c61b8610086e1877a1b865a386e18c461b8637088ac920f26e4483c6bf120f04d44a945f584c62ffa217c491085f10bc2fac2010beb17d4483c297120f2fbc3b3cbed0ecf21b43b3c6bf0c7d17d65fc85f5936a17d65ff85f58bea1d9e3b3890793262faa3b3c5f50ecf081c3b3c1f90ecf249c3b3cbf70ecf26a43b3c29f0ecf2fbc3b3cbed0ecf12443b3c4ed0ecf26e43b3c1890ecf05fc3b3c6610ecf14743b3c5210ecf267c3b3c47f0ecf080c3b3c9070ecf244c3b3c65702cd05ce46b817282cf1d9c0b3c1670ec9241e2b189078012241e5f8890797da241e4cc89078a92241e46d8907974e241e12f8906933326bc4ccc2b71333097c4cc49b98d7e26e62a689409327125c4c949b597da26d624889b5855226d614f89b597de26d64da89b997d626e60c089b997ce26e636689b197e226c64d889b98f7a26de65f87b8936b2fc44dac859136b235c3dc49b189ca26c645b863e935f155c1bf488797e2221e5e3854889db2f9c276c6cd09db1934254442f97f210be508842f826a10be5f6842f855210be14f842f97de10be35f895281932fb4064c1f90193081c064cbf901932864064c0c9085f13b4217c2a5085f0aa4217c9b1085f2fc4217c9ad085f2f34217cbe7085f2ffc217cc03085f0624217c17f085f1984217c5fd085f1474217c521085f11fc217c203085f158c217c439085f10bc443c5af0cc715442f145f78cf217de443833e89db0324276cbed09db198c276cbeb09db2fe4276ca1909db2f4c276cbcf09db2f14276cbf109db2ffc276cc0309db0a8c276c29709db17dc276cbef09db2fdc276c4ed135f04d44d7c6bf12a513b65f884ed89da26be131898493330e740b9c86d02e503265fc80c993620326064899997f2266650c8999935e26665fb8999933226d64f78a6c935f07e44d7c207135f2ffc493c60b124d198e5fc86639432198e5f686638302198e5f38663935a0aa22fbcbed0bef07e42fbc2070bef17dc331c2a30cc7045c331c9ad0cc50f4e4d78bf081930f4c064c3a10193300c064cbf901932864064cbed019307e4064c207019317a4064c2a501930aa4064c9b1019326b4064cbe701930624064c17f01931984064c521019303244dac2b7136b29643de49b39f4a26ce7d089b39f7e26ce7dd89b39fba09fa1e9ca3907a526c650c89b197da26c615289b1855226c65f889b197aa26c64d689b197ce26c60c089b197d626be42c835c935b1b344d5c67d0ea126a624c89a997da26a60fc89a9840e26a624889a98a4226a64c989a98cc226a65f589a997ce26a665989a98d9a12a24d3c18117cd1d7e305875e8cdb054c336c66d17f1264e11c899382f6264e0c18993840e11ca4c8c81517ed263e3ba898f8d7e1d424c6c323131b208c4c6c755131b284420940b381b202ce059821693171ddc3a8498997e226263c1898797e2261e46b87bc930b195c0c849839806260e15b837893032fc44c0c8e10f7925fe044821c86b30d6428c43bd82e6)))) (q (q (q (ReplayFast.packedGroup 6 0x27c225400997e20026300800997f200265108009802a002624880099fc60026130800984b60026131800997da00265f580099cb6002677c80099b5a00263678009840e002610480098c5200262a280098c560026835800997de0026790800990b600260fc8009831200260bf8009983a002608e80098cae002632380098cb200265fb8009858a00261da80098bae0026004800b83da002e0ef800b83de002e0e4800b837a002e0e5800b86e6002e747800b8406002e011800b890a002e382800b902e002e7d9800b9eb2002e770800b97da002e40d800b8a26002e736800b9d0e002e37c800b84e6002e4ae800b9ca2002e734800b9d06002e18a800b9db2002e778800b8d6e002e372800b8dd6002e7c0800b9f1e002e5fb800b8642002e7d4800b9f86002e33f800b9daa002e776800b8d5e002e371800b8496002e7c5800b9f4a002e7df800b9fba002e37e800ba022002e233800b8e5a002e36a800b8016019e39980678dfe019e13380678666019e86e80678d9e019e1ad806797e2019e865806780ce026628080998e8e026638080999c16026619e809992c2026672680999cca026673f80998cf2026676880999dd2026635580998dbe026637480999f1202667d080999f7602667ec80998df602668078099886a026604c80fd8b5203f61f380fd9bbe03f611680fd851203f618780fd861a03f618b80fd84b203f619d80fd8b0203f61aa80fda01a03f618e80fda0de03f622980fd81fa08ae31d822b857a08ae13b822b980608ae394822b9b8a08ae3fa822b8cde08ae1158231849e08c61a98231a14e08c612b845081fb2fdc07ec14b01fb056c07ec43711f502665fb809997e2026613c80998c7602660a5809982b6026631a809986e20c9a033c5ad00cf1694033c56100cf09e4033c0d500cf18ec033c437064d00265f680098922002636780098012019e439863e80132fe4004c01500132fc4004cbed00130824004c49100130984004c2630013081c004cbeb00131b3c004c1f900130624004c17f00133074004c11d0013175c004c65700132fdc004c2c500132884004c22500130024033c49900cf2a9c033c7ef00cf2c7c033cbed00cf1514033cbf700cf0ed4033c2c500cf0984033c60100cf2fe4033c0fd00cf2694033c32d00cf019c04cc099046315f4118c683046320d4118c8c1046307f43cc4099896a0266101809981aa02662b080998b3202662c6809981320dba033cbf700cf0ed4033cbef00cf1804033c2e300cf08c4033c23d00cf0b44033c61500cf0a3c033c29300cf0f54033c56b00cf019c10140fd97f203f63a780fd8d061522004cbf100132fb4004c26100132fac004c26300131244004c0150013081c004cbf900131b3c004c1f900130624004c17f00133074004c11d00132fb4004c26100132fac004c65700132fdc004c2c500131b3c004c3b500131964004cbf9001307e4004c601001303f4004cb3f00132cf4004c23f00130024164c6650593213c164c21b059312d4164c20305931214164c56105930354164c371064d00265fb8009876a002600482c984060b261b882c9890a0b2619682c981aa158207ecbed01fb098407ecbeb01fb1b3c07ec1f901fb0b2407ec4c101fb08fc2be409985a60a4a033cbf700cf111c033c32d00cf0264033c06701fb0c6407ec31f01fb03f40ff45d797e2175e13085d797d6175e32b85d78cb2175e24885d797da175e36785d783f2175e0bf85d78312175e2a285d797de175e30085d782c6175e48e85d78592175e1b985d78982175e11f857c86e72fdc1b9c3b506e72fc41b9c1df06e707241b9c1bd06e7072c1b9c20306e712141b9c32506e70ca41b9c3730baf18d42ebc14b055f0abc31d4549847e175a254cbef09530ac4254c567052504765f6811d8d9e04765f8811d97f2047608e84a9922212a60b184a9827e12a65fb84a98f6212a638684a9858a083e44a842e823b2fb408ec6cf023b151408ecbef023b2fac08ecbf1023b180408ecbf9023b288408ec131023b04cc08ec11d041f1a0c107c20f09531e24254c42f095308ec254c2c509531304254c24509532fdc254c9ed095326e4254c74709530bbc254cb3f095309e42d6420f97da083e367820f8efe083e0a0820f8e1a083e44a863e823b2fb408ec6cf023b151408ecbef023b2fac08ecbf1023b180408ecbf9023b288408ec549023b2fdc08ec2c5023b10bc08ec7bb023b1f0c08ec357023b1d3c08ec9a3023b0474107c7b1041f2254107c711041f1dac107c4a9041f2a9c107411d97f204765f5811d885e04763dd811d8f8604761ab811d8e9e04764d1811d8282047659e811d8e1a0476384811d823a12a22a4c6cf0a932fac2a4cbf90a9328842a4c1310a9304cc2a4cbf10a9327b42a4c9b90a9305742a4c7470a931dcc2a4c76b0a932cfc2a4cb3d0a9312a42a4c23f0a9313042a4c63b0a9316b42a4c5830a9309e42a4c99f0a93086c2a4c74f0a9320b42a4cad1117512a65f584a997f212a621784a98f7612a63e184a883f32f9c0fcc67d03f112a630684a986ae1e62217c8a317d508264f5820997e208265ff8209841210be21784a997d612a61318984885f09845f8420997f208265f882098d9e08262488209841210be5f3842f8cfa10be48d842f8c3e10be137842f8c8e2faa104c6cf0413) (ReplayFast.packedGroup 6 0x8c6384823193da08c63688231937208c644f8231914a08c64858231834208c61d882318e4e08c65f782318a8208c614b8231856208c611882b5839a0ad610a856684632fac118c65704632fb4118c6bf04631c24118c90b04632fbc118c6d1046326e4118c1a10463227c118c8a5046327b4118c3b104631504118c2b104630a5c118c19b04630e74118c7bf04631b5c118c6d304631404118caab046308c415ac391056b0ad43cac90f0f2b2f4435242b58d7e0ad647d82b58ea20ad603382b589860ad647782b58a920ad62628bf884632fac118c7d30e7d0576131815d8dae0576369815d8da2057636d815d8a0205765f6815d84c20576435815d97d60576555815d8cae0576638815d8f1605763c2815d8476057642c815d908e0576248815d8f3605763d2815d9102057615a815d8fa2057647d815d846205763e5815d97f20576152815d87a2057631d815d85de05760ae87958ea21e563ab879593721e56045879580ce1e562a4879592161e560d0879583361e56110879589861e56264879591e22fba118c26104632fac118cbed046331c4118c657046321ac118caab04631e2c118c23b04632164118c78504632204118c2b504631f44118c8fb04632284118c7a504631e6c118c49104632174118c84704631b5c118c6db04632ce4118c5df04630a94118ca1304630bbc118c751046308c43cac9530f2b1d5c3cac08b0f2b2fbc3cac8610f2b06843cac19b0f2b08843cac1cd0f2b23bc3cac2050f2b2bd43cac9290f290ad65f682b584c20ad65f582b584c60ad632b82b595560ad63c282b58f160ad642c82b584760ad636d82b598e20ad615a88d291f70a8c47dc1510c7523c60e688f1870a23c611488f1840a23be576879691a72204469c65711a70a94469c63b11a71de4469c70911a727b4469c15111a725bc469c4c100cd0ad612d82b597da0ad613082b597d60ad613182b58cae0ad655582b58f0a0ad643e82b5915e0ad63c582b590d60ad616782b491a327bc4c242b597da0ad63d182b597ce0ad63d282b58f360ad624882b590ba0ad642382b58dae0ad636982b58da20ad636d82b591a20ad660182b588de0ad65f682b58f460ad65f382b591020ad636d82b581160ad604282b58c1e0ad637982b491a32d14468c46f11a30814468c08b11a30224468cbf911a3266c468c3d111a30d5c45dc5690b95193e5f6864f966e193e5f5864f90b2193e555864f8d7e193e11d864f8cae193e388864f8ef2193e152864f8c76193e3e8864f9146193e3e9864f8f76193e103864f8c7e193e5f7864f912e193e158864e91471e14451c87d11612276152889d84c222765f6889d90d622765f5889d95562276286889d97ce2276044889d8722227624880c28997132c1c248878a7a221e4528887912e221e3ef888783be221e1dc88878a021582435cbeb10d72aac435c84f10d71e841c84833871e1b12416c9150d1120ae32488d2904f12b4413c4b9040516265128588902f402440bc377200d204644e863a8fff24b43ca47f5912a1ec23f9c859121d183e3a8860f828a25ba0fbc60f03ef13040fbc23f03ef24ec0fbc7b303ef1f640fbc1f70fe7122c3f9c7e30fe72fdc3f9c7490fe725443f9c6570ec91fbe15887ef8fa21fbe26087ef8c5a1fbe2d687ef92761fbe3ec87ef8b7a1fbe2458520856b1f9415ac70d056b1b6c15ac6d1056b0af415ac501056b183c15ac7d3056b0ad43f7c89b0fdf1f443f7c2b10fdf1f3c3f7c3530fdf2fe43f7c3d10fdf1e8c3f7cbe70fdf12443f7c46f0fdf1d9c3f7cb230fdf250c2cb46fb9f421bee37d87ef9f823f5a3e7cb390f9f0ccc2ef47cb854a0d4a26dc56709b70a6c2d642b5856a136a3e3c853121d1e4e2b3852c8ecf022c3b3c68308dd1d1e3a98747866a0c8a377c3d106690ea61d4861089f713ec2ee45658aca1bbe1ea85a883f72fbc0fdc8d703f721b40fdc47b03f707ec3e346e181121882016c035005b305c01646cb86e21b2e1db86cb8c061b2e1f384448d8b0fc4362c3e7131d07b61b881ec8d5b0fc4356ca250b5119663bc86598476209a30fc367088918462f58611880e112a304c6030bc10ade15b860991de300a1afc35f17d90b5e16b8609847618261ae86098f721826662883285b31de416cc2d90f71175e3bc85d785b21ef22c6c79317ed162e36583348b131a0c3a845818eea243a2bfc3b50aff195c5fb45498ce61622061c23f018515066018541879e150666987b48a77026c3e7451f8bbe1c3a289c3d10ea114162d284af811604aa229c5b30b5d11465e9835c846f08ec11bc23706b904ae1f8812b82561d4221ac385044110061f883fd871e0ff61f3875087f73ecc1fdc8e71f610dce25f857e86ab130c1aacb7712750d4e266833d87c6169219dc9590677321449d433397de0cce5af858a86431004190c3fd18090c7626b819686331f4431d41f18fa207c65f781f18f6607c60f884e685c7182428242d387e2254a164c6d30f9509ce1fd8bfe805300a47374267805239b212bc5131cd90836106895c849f14ec4ae423d81122342118cad910d508ae25d84ae84131fcc5ff42078a8a2fb20fcc8530a3d07be4988be683db214c4b341df92aa2fb208ec657105503f65ad8540813f1b145f5409989221bba033c4910d59008e439829280170f54005c5a90017)) (q (ReplayFast.packedGroup 6 0x1ed2319cbeb0c671b6c319c8950c670f44319c78b0c672fe4319c23b0a8302242a0c4cd12910e465f583918cd20e4632b833594260cd651183358a9a0cd62ef87de859f03cc167c57b059f07fc0aec53906f10246000809184c202465f5809184c602461b0809197ce02465f6809190d6024655580918cae024663880918d7e02460ef80918efe02464368091892202465f78091852e0246048815d8fbe0576384815d9122057644a815d913605763ba815d8f16057611d815d85de057615e815d98060576140815d82ba0b3e5fc82cf866a0b3e2ef82cf9662065a0aec08902bb085c266409184c20246131809184b602465f580918cae0246555809197da024635f8091800202460ef8091859e02463bf80918f4a02463d680918cd202466388091877202464f680918a9a02460ae8091820202461c880918e2202463b58091812215065fc85418a8218ce3e186338c1a18ce1ab85348a832fe42a0cbeb0a83195c2a0cbed0a831afc2a0c7110a831dd42a0c1010a831e942a0c78b0a8308ec2a0c8fb0a83171c2a0c7d10a830af42a0c4c30a8322a42a0cc030a8314d42a0cb450a832594102439197da0e4643583918d7e0e465f583918cae0e4616f839191a20e460a8839183be0e46436839197de0e4614b83918efe0e463d2839189220e463d683918cd20e46555839191220e4644a839191360e463c5839184760e4642c839191f60e462e3839184420e4615e839198060e461f3839189920e462258391870a0e46249839184520e462a0839196c60812167cbeb059f1dcc167c85d059f1c44167c8950f150576131815d8002057612d815d84c20576638815d81220576334815d8a9a05765fc815d97da057635f815d8efe0576248815d82ba0b3e0d082cf8ece1d4a0aec66902bb15340aec9ed02bb279c0aecbed02bb21ac0aec1df02bb21b40aecbef02bb0a5c0aecbeb02bb1afc0aec65702bb0574167c6f3059f1dd4167c76b059f08fc167cbf9059f0a5c167cbed059f1dfc167c7a5059f1244167c7ad059f0bbc167c7d1059f0af4167cc03059f0a04167c2cf07232d141c8c20507230d5c1c8c965072318cc1c8c8cf0f2d0b3e60182cf97f20b3e45482cf8a820b3e3e182cf94820b3e1ab879c82bb2fb40aec1df02bb21b40aecbef02bb21cc0aec6bf02bb1c440aec75702bb22440aec89b02bb0ec40aec72702bb15040aec2bd0f2502465f6809184c202464358091800202460ef809190da02465f78091852e024635f80918efe0246248809197d602461b0809197ce024604480c280030004048cc7101231404048c2610123098c048c7cb0123096c048c15d01232dec048cb830123193c44e400197f20006130800184c6000612d800198e200060ae800187220006048800195ae00065f68001966e00064cd800197d6000632b80018d7e00063ef80018e2200063ba80018ee600063b58001847e00061678001900200062178001840e000642380018f820006306800197de000629a8001852e000600082ee859f098c167c261059f2fac167c657059f0574167cbed059f1afc167c711059f1dac167c773059f0e44167cbf9059f266c167c25b059f31c4167c091059f2b5c167c3c5059f2f9c167cb37059f21ac167caab059f21f4167c795059f0b3c3e7c7d10f9f228c3e7c8ad0f9f18343e7c8870f9f18843e7c08b0a0d1e565f587958cae1e563888795847e1e563ba87958ef21e5631d82a481231404048c2a5012302443cac4c10b4902465f68091854a02465f580918cae02461f380918d7e024638880918eea02460488795847e0bba048cbeb0123195c048cbed01231afc048c71101231dac048c77301231f7c048cbf901232aac048c7d10123228c048c7bf01231f0c048c7bb01231f04048c35701230004048c49101231e94048c60d01231d9c31040018ed600064f6800193ce00065f680018d7e00065fc8001933600061388001840e0006048800197de000615880019806000631980018a9200064af80019482000657c80018c72000649f80008c67250c3a9439198e20e4215ac657056b1f7c15ac9e7056b0ad42a6439187e20e461528391898202820aec23f02b908c636882318db608c62808231828a08c615a85de82bb09840aecbeb02bb2fb40aec6bf02bb0574118c6d304631b44118c6db04631404118c86b04632aac118c657046331c4118c23107231dcc1c8c3910c6718cc3cac7cb0f2b1e543e7c3d117f118ce3ba863397da18ce35f8633913e18ce44a8633914a18ce5f58633967218ce3e786338e7e18ce2ef8633852e18ce3e9863385de18ce1588633980618ce31988619786065a3cacbeb0f2b1eec3cac7c30f2b2aac3cac7cb0f2b0a943cacbf90f2b266c3cac3570f2b18343cac3c50f2b18843cacbe70f2b022c3cac73f0f2b13040c5439197d60e46555839197da0e463d2873e8463098c118c26104632fac118cbed04630574118c7bf04631b5c118c6d304631b44118c6db04631404118cc71046326e4118c2b5046308c41c8cb37072307541c8c1d107231f2c1c8cbf90723266c1c8c74f07231e3c1c8c95f0a910ad650982b587a20ad63e58bf884630984118c263046331c4118c15d046308c415acbeb056b2fb415ac657056b1afc15acaab056b1cfc15ac7570cbd08c65f582318cae08c65f682318d7e) (ReplayFast.packedGroup 6 0x3994171c66f05c739fc171c5f70e050a66103829997de0a662608299847e0a665f6829997d60a6631f8299899e0a6639f8299912a0a661a9829988320a662d6829989320a663c4829997f20a6623e829992060a661658299886e09de2be827784f218ea0edcbed03b72fac0edc7a103b7076c13bc63f04ef1cfc13bc86f04ef225413bc49904ef1d2413bc78904ef1d8413bc84d04ef2fe413bc56904ef0f4413bc68304ef061c3104243847e090e40b82438002090e130824397d6090e131824384b6090e01b82438cae090e5f682438d7e090e386824398e2090e46882438772090e38882438ef2090e39b8243920a090e5ec824397be090e279824385f6090e26082439d1e090e5fc82438596090e7ac82438cda090e77082439036090e72d82438c52090e12b82439b5a090e31582438df2090e6ef824388ca090e10682439ca2090e73482439d12090e704824390fe090e72682439cca090e7428243862a090e76c82439de2090e23382438e5a090e77c82438d6e090e1a282438db2090e7f18243a196090e4f6824393ce090e86e8243a0d6090e856824386b6090e1778243855e090e14c82438e52090e33782438632090e171824384ee090e76a82439b8a090e77682438422090e3578243845a090e1a182438512090e37582438566090e7c782438716090e79082438dc6090e12582439f16090e7d58243859a090e39782438dfe090e42d82438cf2090e2be8243861e090e76882438386090e486824384f2090e18682439dd2090e2d482438b5a090e18b82438d56090e21082438ab6090e2938243866e090e121834f84b20d3e82d834f8a420d3e1c2834f8c860d3e7c4834f819e0d3e381834f9f4e0d3e7cb834e85f72fe417dc9ed05f7279c17dcbed05f71afc17dc7a105f708bc17dc68305f7133c17dc27105f723e417dc2fb07230f441c8cae3072320ec3a9438b97da0e2e103838b84f60e2e248838b8f4218b218ccbef063309f418cc86d06332e74456427797d609de5f6827797f209de1658277898209da165cbe705971e8c276427d97de09f6436827d8646105213bc27704fb09f4165c57d059716b4165c501045d0a665d3845683b72fac0edc7bf03b721043c4418795a2061e57180fa803b1c1400ec01d08b90516262818681f703ec5f5403797da00de01b86be820314e42b040fb8e9225ea01bc23f006f0e4401bc263006f098401bcbeb006f054401bc101006f000401bcbed006f31c401bc03701f7241407dc1db01f721b407dcbef01f70a6407dc63b01f70b2c07dc65f01f71dfc07dcbed01f721b407dcbef01f721bc07dcbeb01f7195c07dc50101f70dcc07dcbf901f70c6407dc14101f7058c07dc14501f71c3407dc74f01f71e3c07dc6d301f71b5c07dc89501f71cfc07dc08b01f703ec1c5c78907171d241c5c569071721041c5c245071709e42f043198e9a0c66280831986e60c66535831997b20c665ef831989e60c6617d831983aa0c663a7874a85970984165c263059731c4165c00105970e44165c03705972414165cbed05972fac165c65705970544165c1db059721b4165cbef05970a64165c63b05970ac4165cc0305970abc165c86f059721c4165c10105972f14165ccd50597197c165c77f05972cdc165cb3905970774165c2cb063324cc18cc36b063324bc18cc70d06330e2c18cc55f06330ebc18cc89b0633000c18cc4c70a350b8e18982e390b639fa166cfab059b3f0c166cfc5059b3ec4166c8e71f490b2e5fc82cb97d60b2e32b82cb85960b363c282cd873a0b364b2853485972fe4165c7490597259429a42c39dda1aba0eec54d1249076e5f681db97d6076e31f865e80ef14f42b0403f84f200fe5f7803f80ee00fe071803f8b8600fe179803f8b0a00fe166803f83ba00fe165803f858600fe01f81db83b60b8e2e882e390120b8e5a2836c806f2fac01bc657006f054401bc101006f1c4401bc709006f1b4401bc3b9006f24cc01bc54d006f18cc01bc501006f00dc171c4c105c500de5fc803797da00de5f58037970200de01b83198c7e0c6639f831990de193a01bcb6f006f2e0401bcb37006f140401bc005006f2fe401bc491006f1e8c01bc79b006f1e8401bc5c7006f21f401bcbe7006f12f401bc085006f0a8c01bc5d9006f0abc01bc7d9006f0e1401bc1cd006f08a401bc205006f259401bc797006f1e3c01bc917006d0abe47e8318806f0a8c01bcbe7006f021401bc1bd006f070c01bc385006f0a3401bc47f006f146c01bc561006f0d9401bc375006f14dc01bc53f006f300c01bc637006f2f1c01bc2af006d193e4a3864f8e92193e4b2878e8c672fb4319cbeb0c67197c3bf439184c20e465f5839197da0e462618391830e0e463bf839189860e46280839196fe0b8a0c3c23f0b8d05d62a681758dde0802048c7d30fe90006000809197da0246130809184c60246435809197d6024655580918cae0246638809186c2024633480918f5a02465f38091812205d61f88175872205d615281758d7e05d60ef81758efe05d64368175892205d63d2817597de05d631981758fbe05d615a817593ce05d62a681758a4e05d61e88175830e05d60ba864f97f2193e044864f899a193e1f5864f8b52193e10b864f8452193e2b3864f8476193e102864f9806193e3c5864f95d6193e44b864f911e))) (q (q (ReplayFast.packedGroup 6 0xfe053803e8233022c08cc62d0233130408cc23f02330a6408ccbf90233140408cc6bf0233046412bc5a504af24ec12bc5ad04af0fc412bc12b04af1b1412bc62104af1dcc12bc76b04af0bbc12bc60d04af1f4412bc7ef04af09e412bc8af04af300c12bcbef04631ecc118cb4510110466045811997f2046635f81198cae046659c8119971a04662cb81198ea204664c781198c42046608c82318ee608c61778231833608c630682318fa2102a0f8cb3903e31e8c0f8cbe703e321f40f8c7a503e314040f8c6bf03e3130c0f8cb8903e30d540f8c06703e325240f8c75103e3263c0f8c08903e30bbc0f8cbf903e31f440f8c1f104632b34118c2b104630db4118c20504632d1460141d184c2074613181d198e2074600081d1806e074611f81d1830e074611881d197d6074632b81d197da074635f81d1848607460e8825781f6095e0f582578a02095e1aa82578986095e103825797de095e31f825791a2095e5c5825783ee095e35282578832095e2d6825797f2095e60182578596095e2be82578386095e13c8257921a095e21b82578c76095e3ba825791c2095e388825791361862118c263046331c4118c26104632fac118cbed04630004118c23f0463061c118c8d104631afc118c657046307dc118c23f04632fac118cbed046309c4118c23104af130412bc6bf04af090c12bcbf904af0b2c12bc257055f1d9c004c0090af9095e5fc825784e2095e5f682578d7e095e5f582578cae095e0ed82578ea2095e3a982578c42095e1bb8257933a095e4ca82578ed6095e07c82578c46095e3c28257893211f2118c501046308c415a4009847e0026260800997da002635f8009840e00265f78009838600264868009839a00265f5800997f2002616580098a02002632b8009831200261c2800988fe0026290800989be002606580098012095e12b82af966e0abe5bd82af906203ea12bc41904af10c42b0400997da002635f80098cae00260ee8009937200263ba800883b72fe40edc75303b718840edc74f03b7066c0edc91103b9061e280818797d6061e5f681878d7e061e12181878cae061e3d08187847a061e103818784e2061e1a9818797de061e5fc81878832061e3418187830e076e1f881db8802076e3a981db8c42076e3b581db8336076e0ee81db8a9a076e09781db8e1a076e36b81da847b2fac11ecbed047b1e8411ec271047b1afc11ec243047b234411ec657047b2cdc11ecb39047b0cd411ec0fb047b077411ecacf047b07dc11ecbf9047b1a0c11ec9650c4107de3b081f7893207de2af81f78e7e07de39b81f78ef21c4201bc001006f098401bc263006f096c01bcc71006f00dc0fbc1f7047b0a9411ecbed047b1afc11ecbeb047b195c11ec23f047b095c11ec2c7047b04cc11ec137047b1b4411ec669047b21c411ec271047b1c4411ecb7f047b2e0411ecb6f047b11c411ec491047b1e8411ec779047b1dcc11ec76b047b2f9c11ec2af047b09f411ec8b1047b22b411ec887047b11fc11ec48b047b08f4171c38505c72fe4171c22105c7022c171c62105c72cdc30642c797da0b1e35f82c78cae0b1e0ee82c78a9a0b1e09782c796720b1e16382e38dde0b8e1b082e397f20b8e5f382998112083212bcbeb04af2fb412bc6bf04af284c12bcb8304af0b1c12bc77f04af0d8412bc49104af2f9c12bc25705331d4c14cc19b05332e1414cc6e108dd095e2488257811611ba121cbed04871e6c349420d898a08361b5896c83ef08fc0fbc2a503ef07dc106cc03041b098c106c261041b00dc106c001041b31c4106cbeb041b2fb4106c6bf041b0834121c24304af241417742438982090e5f5824397da090e35f82438cae090e38882438e12090e36d82438da2090e36982438dae090e4f6824392de090e0ed824380ce0a62106cbed041b0af4106c2b1041b1404106cbef041b081c106c86d041b1244106c7a5041b1e843f741f784c207de5f581f797da07de01b81f78d7e07de00081f78cae07de63881f7848607de36d81f78da207de36981f78dae07de11f81f783b607de74781f7898207de12b81f7892207de3d181f78f3607de3d281f780ce07de31681f7842e07de5f381f78ff607de04481f797f207de7f181f787a207de3a881f78ea607de4c781f78ef207de37981f785de07de15781f7841a07de5f781f790da07de19181f78e8e07de0b181f78a0207da106c263041b0984106cbeb041b2fb4106c8d1041b0004106c2c5041b3ec4106c4c1041b41ac106cdad041b18ac106c6f9041b377c106c465041b1afc106d0ad041b31c4106c66d041b0e2c106c85b041b070c106c279041b3c84106c90d041b16a4106c5ad041b1084106c501041b416c106c175041b1f24106d0dd041b2fb4106c81b041b0984106cbeb041b096c106c629041b3b84106cef9041b396c106cc71041b432c106425797d6095e32b825797da095e35f82578db6095e36882578da6095e36b8257847e095e0ed8298841b205c106c20d04af394412bce6904af3a0c12bc67f04af3b5412bceed04af1abc12bc6e304af3d6412bc24b04af3e2c12bc25705c73a24171c68505c73b64171cef105c7119c171c72d05c71adc171c34505c71b94171c6ed05c70934171cf8f05c71ccc171c35b05c73824171c63b05c721fc171c2b105c73934171c72905c7) (ReplayFast.packedGroup 6 0xc1e5fc83078a320c1e1a3830789320c1a327c23b0c9f216431d415d980605762b3815c8c8717142b043b387660e4a2d4cbf10b531e0c2d4cbcd1301169e2d385a9993a16a2319cbf10c672f541e9445188a22fc22f4ce770bd3071c73a420d8c16083208ec57f02390d5618783558dd20d560e8835586aa17a618b85e99f4e17a612c85e88c47252c31046199806186625c8619895a137a039c21500e701cc29645fb84760d722e3cbef0b8f15dc2e345f787ce17de15081ea8877021421d45e99f8a054a195c14d0d9500465f3801188ba0046382801180220cae00b8c0482a70cac0a9cfc102a7054c11ecfdd0479007600e8be6847b0a1411e45e1998a1ee227dc2d709f5171e14885c780e60852288c007040501c6037807180e20a4a21dc2390a210bb621d856083cf22b40f3c1e705d900fe01f863c8b87313416d45bf8cc225fa19fc4c50ebd092e125833e8b0f0dac46145859cee16164048e7484af2fdc12bcfb104af19ac12b44518f0611422bcc25d17fd157e1328bfe821f2fdc087cfb1021f16fc08742579f7e095a207c40f12f914fe46b87b88a6b140c2ee453386120e4a25dc60b09770dac25d44f98cf20db2279c211045913b629b856089bf067426fc5370405131e374835488fb15f423ec57908fb038c40244678b76113a216c497085b1d8c299440b870a008a1fbc38507ef0fdc205c17f0bb10fde1c283f784060fde258821a87d321cc148433785660cde33c833786da0cde77483378d560cde1a0833784960cde19f8337855e0cde1aa83378dd20cde36f8337866e0fa678f83e9862e0fa642d83ab861e0742016c02d17cd07a610081e98bbe07a21c8c23b072321641c8c221072306045f541e9968e22b20a9c15303d107660ec887e84ab076412a422d83b208b21c5c1530dd90cae0a9832a861b054c36c41d183a20c320d8c1b107170744396437383a20dce0d8872a86db0744768435582a63e22014c0291d0d076e0ed8e5286a700a4744435183a23b521a7c1d11db10cfe0a98f8a866b054c7c7431983b63942127cfbf049f3e84127cfdd049d04061d5810085f714dc17dc4850ac10b8e29382e3891e0b8e17e82e389920b8e0c4841a859f1264167c07712f103ae60180eb81d60b3a163c38517dd0af629385ac80d701a4035c06b05250ad64058bf0855f205c157cfab055f3e9c157cfc5055f3f6c157c6fd055f0a14157c351055f0cfc157d00f055f0fec37d42998bd20fda13fc36b0b05099e3488bea832f065c10042579f42093e7dd823d902e08f67ec896a820b296c082c105074106c601481b1836208f611e824f97de093e343824f90063a3a11ec029047b216c0d8402983b600a6014823d9ca208f6133820f8c5239720e8c81b17d9054e336815397ee054e0a981d183a22fe20d8ce8708cd06ae0d881ab8356083e5f5820f873a10ba04fc7f1013f017c04f41f797a207de42c815483e305440f8cbf103e3212c0aa41eb8bd60fda0eec49103bb25fc0eec08903bb317c0c541db849e076670581d98ef238220e8c5fb03a324e45f3419997da066643681de830f191c0a2c20f0e1904661f4851e8187022406140fb81f62fb2087cfbf021f3e84087cfdd021f3eec087c28504fd03ee35f877e806f00dc1a9403f885a19ba01bc55b0ec1000600082a480131254004c39f00130dc4004c56100131714223400184c200065f5800197da000601f8001801200065fc8001828a0006000803797de00de43680378c7e1afa000c2610003098c000cc710003096c000c001006f00dc07dc03f01f7046407dcbed01f7140407dc00901f72fe407dc37301f72ce407dcb3701f72fac07dc14501f709c407dc93301f7195c07dc15101f71afc07dc24301f718fc07dc70d01f71c2407dc1dd01f703ec087c89b021f2254087c891021f2d6c087c8b5021f08ec087c901021f18ec087c2b1021f043c0fb400984c2002601f800997d600265f680098cbe00265f680098012061e5f7818790da061e31f86be82571f44095c8d70c7500265f680098d7e002601f800987ce00260008009847e0026131800984c200265f580098cae00261388009848600266388009807e002608c80098a0200265f680098832002659b800981f6002656680098982002646880098596002611e800983ee002600484f882332fac08ccbed02331afc08ccbed02331dfc32f403f806e00fe000803f84c200fe5f5803f84c600fe32b803f97da00fe638803f8d7e00fe121803f807e046611781198efe04661b081198f4a04665f3811997da046635f81198cd204663bf8119847e046614c811997f20466053811982ea04661e881198f520466436811997de046624881198982046623781198c5a04663b3811983860466486811986ee04662cb81198ea204664c78119833204660d0811985de04662e481198fa2046615e811983b20466102811983d6076a053c12f014f04d40ee403f84c600fe130803f97d600fe5f6803f84b600fe35f803f848600fe000803f98e200fe11f803f830e00fe0e8803f892200fe237803f892200fe316803f898200fe3d1803f97ce00fe43e803f8f4a00fe11f803f8a0200fe35f803f811600fe08c803f86aa00fe0f8803f8b4a00fe2d6803f8b0e00fe095803f8d8a00fe177803f8fa200fe3f7803f84f200fe601803f8fb2)) (q (ReplayFast.packedGroup 6 0xf965e883f2820304044bb43af875e0f961da83e580022fda1d7cbd1075f214c1f943918ac20e462da8692854f0f9c3f5412d87ea0a9a078cbed01e31afc078cbff01e32fdc078c79301e303c4096c9f1025b0c04096c12d07232fac1c8c65707231c243ba430197ee0c065f683018d7e0c060458301811a0c06042830197f20c065f3830195ae0c064cd83018c920c0648a83018bf20c0638683018e9e0c061cb83018eda0c060bb8301943e199a096c3a7025b0ebc096cbd1025b0984096c3e7025b04ec096c763117903c65fb80f197da03c635f80f181e204b6096830197d60c06133830190b20c0632b830197ce0c06400830185be141a096c0f1025b125c5ff41258bbe04963ca851e81e32fdc078cbd101e32ffc078c0f1024b2fac092c859024b00041f940f197ee03c629180f18f2603c65f680f18d7e03c65e880f197fe03c639480f1860203c604580f1811a03c604280f18bf203c65fc80f197ce03c625380f18c9203c648a80f18e9e03c61cb80f182ee03c650f80f181e2049612e8125814e04962ef81258402049638881258cd2049643881258c2604963b781258f02049628081258ac2049629e8125915a04964bc812591ba04964798125980e04962b48125825a04962ba812486032fdc180c7290603148c180c79306032f44180cbff06030984180c7ad06031404180c56106030f94180c30107230f9c1c8cbd1072304ec1c8c77507230fcc1c8c76307230f141c8c98107232fbc1c8cbe70723300c1c8c3910a2314e4288c5370a2315dc288c53307090f965e883e584760fca1c9c0eb17dd0c065f683018d7e0c063ba83018a220c061f2830193020c064c3830198060c065f783018a720c0629b83018aee0c063c7830187260c0618082208f5b2fb43d6c6bf0f5b2f443d6c7a90f5b1dd43d6c56f0f5b22443cec70f0f2b32c4388472997a21ca65ff872984c21ca63ba87298aba1ca611b87298e521e5647087958f2a1e76280879d89da300a3cacbed0f2b1afc3cacbd10f2b2b5c3cacbf90f2b02343cac7750f2b08dc3cac78f07051e4e5e8879397fe1e4e3c9879597d61e5642c879584c60fca3c9c26517fd1e3e248878f928a1e3e31f878f896e11e23c4c7a30bd91dc6439863e84cf2fac133c7a304cf1934133474d943e162a394c38308ed196e43687a887c302141f0c65b07c32fb41f0c08b07c302141f0c2df07c30f845f3448991ae1ee2160cbc718050afe15f82c18582004204bcbc7012d099e5f582679556099a054c0a9091118f643c8be686b72d943d94175840205d63608174866f1bac19b432986522faa01fc03f06b5181631e835a8a371ca41ad44b18006111a24dc51b09371d3428c421397d6084e24d8213907e084e258821383e6084e0ca821384261812244c4b1070d0ca60ca860480a31224028cc0500a30144194c1b906530654194c01f065302d4194476391ae1c2a3a6c4bd082d14461f28511811a04ea1e2cbf9078b28941e2445f8a2220221adc35b08bf181c22f45c79c9a076a127cfa9049f1b8c127c6df049f3f0c127c24b049f131c127c285049f3e941274095833a025604a85c686db01cc0ce42b985720db21f7c3ef0e9b12fc2d84727870a1c9e1bc872781961772363c3f10d8f0fbc2e5436d8f060db201fc03f180512062408bea89e72fe4279c9a109e7285c279ca6d09e71754279c19309e51a165fc868593422532279c51f09e7177c279467f810a19fe374834e820304045ff45d997f217664d088ba890322fc36342b785620ade15b848190ce12064638c0287832fc41e0c84b07b90aee1e082ba86a3105c1a8c35104050d4e2698353980a0d4e26e872686a3120428d434f870a176218ac353062900a60148350866b0d4c1a841db83b639aa18cc1db1cd109a618c8e68845b08b4134424d849a0cd218ac315069d0d46342834e86270c4c1a844e78cfe0d42139c4e717dd03ce0798272801300245ff46e18dc22fba26fc5ef09bd186664c86188e171c2c5f8474b8a8a2fb237dcbcd0df50e4642983908e9309745ff40a7826e029a17dc2fb17fd162e4f6858a8bdb133c5f644db8bda136a304c2a90c11047e3bc811e82bf1de40af47478c0e2f7239fc3f1145d1ba625e86e8851f0a3c5f7409f8476027a2ebc8e30bad0cee280833a81430fc4050472d9cee1cb60e98e748ddb3ba4376ce650dd91cae06783848e4f1354101470b8eea1ef21b6c6fd06db1c241b6c9eb0bbd0b367e182cd859a3eca188c31106d91bfe37e86ff913e1e22375c6eb066908f67dd823c8dfb1c3437eccb90e211bee3c1846391c2243a230c679061d00962308025804a118a377c7710ddf1b4c38742858dfe0a1614286ef91963f6a04bc09717e11bb673f84f88d97025c5f843378e660cda1aacbef06ab3c7c1aac58506ab1b7c1aa43b38d961b7a180c30107090be617c83b2851f0a74147c0ef051f072414746e983121f8a370c3850dc3080c370c57105250eae11683aa8db31afc5f64465821608520ecc46503b1084e11a821289e7329c385428989e60a22365c6ab0d7739fc35dc4f91dd114ae042852a8d272384601456b8ad623aa1c8c08507211a465f8869191c21ef21f0cbf907c31aec41643d787ae0f821d5c28907570eac18b46878e4a084233cc22d051119b645a866d8f862faa1a3c17705c1) (ReplayFast.packedGroup 6 0x1463258051831a014602881158b6a04561b8844e814f182c5ff409397da024e02c809397fe024e04980a79102029e08a80a797d6029e053811b8776046e1dc811b8afe046e3848774814f024c053cbed014f0454053cbeb014f1e8c053cbe7014f2164053c155014f2fbc053c29d014f029c08dcbff02372f4408dc11b024f2fdc093c0f1024f2224093caab024f02fc093c0c7024f2cd4093c281024f300c093c3d7024f0f9c30d411b82aa046e049811b97da046e08a811b97d6046e3d1811b97ce046e042811b97de046e14e811b8a0e046e5f7811b80b2046e280811b97da046e59b811b8126046e053811b822a046e5f5811b824e046e0aa811b8f46046e5f3811b853a046e43e811b8922046e59c811b8ac2046e08d82099806082617d867e824f0554093cbed024f1e8c093cbe7024f0214093c29d024f141c1d1411582aa04565f78115853a0456053811597da045602c811581260456440811597fe045659c8115822a049e1dd8127876a049e1dc8127874e049e5fb812781e2049e3ba81279056049e28f812797ce049e0028636822b2ffc08acc5d022b029c08ac127022b2fdc08ac889022b055408acbef022b0a7408ac0f1022b0454104c23b04130164104cbed0413024c104c87d04131244104cbff04132ce4104cb3704131404104c56104130e8c104c11b0413300c104c3d7041314dc104c539041318dc104cbe70413062c1e241af8ace16c20c5c29d075d049e5ff81278c2e0f9a08dc53d02372f4408dc8e10237049c08dc8ad0237177c08dc18b02370f9c225411597fe04565e8811584c20fe2075cbd101d709841fc40b398ba1582053c60b17fd024e04980a797d6029e42c80a79002029e5fb80a787ce029e30b8bfe81272ffc049cbd10127024c053c8e30add024e5f680938d7e024e31f80938166024e138809397de024e5ff809382aa024e14e809397a2024e130809381d6024e5fb809381e2024e15380938126029e1dd80a78772029e2ae80a78eea029e448870e81270554049cbef01270a74049cbed012721cc049c3e701270164049cbff01270984049c86f01271afc049cb3901272cdc049c50101272f44049c44b01270994049cc5d01270454049c56101270824049c29301270a44049c1cb0127031c049c093014f2f9c053c649014f029c08dc2010237046c0d7c18b035f300c0d7c537035f25140d7c385035f085c264418b8a7a062e2e6818b91c20c7208dcbef0237070c08dcc5d023708ec08dc1af0237079408dc6cb0237106c08dcc03023714dc37041158ac204565e8811588b604561c881158fee0456383861c81d72ffc075c3e70c2d02ce3058bfe80a32fdc028cbeb00a3053c028c14700a32fbc028c29d00a30a3c028c52d00a30a4c028c10b00a30904028c1cb00a306f4028c21700a30d8c028405997fe0166059805997d601660fb805987ce01660aa805997de016614e805986c201665f38059810a0166305805980b203ae07880eb8bce04ea02ccbed00b32f4402cc15500b32fbc02cc29d00b30f9c02cc0b300b32fac02cc1f700b3216402cc6bf00b31dfc02cc36100b32f9c02cc08500b303ac02cc60b00b31ea402cc87300b302fc02cc11500b3062c02cc0590237145c1bd405997de016614e80598a5a016628b8058822b02cc08acbeb022b2fb408acbd1022b0f9c08ac1f7022b216408ac6bf022b03ac08ac60b022b1ea408ac873022b164c08acbef022b0a7408ac52d022b142c02c40eb91c61602059c2ad01672fb4059c6bf0167182c059c11501671ea4059c15101672fb4059c1f701672f44059c56d0167175c059c65901671de4059c15501670614059c6bf01670f9c059cbef01670a74059c8730167046c059cc5d01671a44059c8910167300c059c71101671c3c059c5670167017c059ccb10167008c059c52d016706e4059cbf70167072c059c1c30167042c059c0eb0167035c059c0b305f30be4101411b97de046e14e811a822b182c08ac155022b0f9c08acbef022b0a7408ac11507cb185c078411597da04565f781158d7e04563d4811590e604565e88115853a0456130811587e6045660181158ace04561f281158a5a0452180c08d06032fe4180c08506032f9c180c08b06032fb4180c6bf06032fdc180c30109971924265c9150997029c34443f384c20fce5e883f38d221dd21f2c8e30ab90ebe04683af84420ebe26582168237042408dc11b075f14b41d7c2170b250ab65e882ad84ca0ab65f582ad90b20ab613183f282ab2ffc0aac60b02ab0ab40aac155075f2fb41d7cbeb075f1e841d7c6bf0efd0ab613082ad90a60ab65e883f2854f2fb4153c6bf054f022c153c08d054f02143fc415590a605565e8815582aa0a9e5e882a790a60a9e5f682a787ca0a9e13082a7854e0ab63c182ad8f8e0ab635f82ad97d60ab63d082ad8d2e0ab61c682ad97ce0ab21c6cbeb071b191c37f42ad97da0ab61d782ad87ca0ab613082ad854e0ab643582ad97ee0ab634b82ad8d7e0ab646c82ad97d60ab63d082ad90a60ab61ca82ad90d60ab65fb82ad97a20ab63c182ad8f8e0ab65f582ad8f420ab659b82ad95b20ab642982ad8dfe0ab646e82ad91be0ab646082ad80c20ab632282ad8ca20ab6156838d871a1762153cbed054f0ebc153c3e5054f0984153c86b054f2fdc15343e590a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217c073c7bd01cf237c073c8dd01cf0994073c6bf01cf285c073cad701cf024c073cbef01cf2ce4073c15501cf2f9c073c4f301cf2794073c0f101cf039c08dc27102371a14100411597fe04565e8811580a204560028115887e045606c811597d6045603d81158ef2045617381158d22045660181158a6e045613281158bae045632c811581260456280811582aa04564f7811585ba0456626811a81b307dc00240c790de031e3cf863e811b0a74046c08d018f12dc06340a797de029e0c180a78816029a063c9450315001606c800580a2001600280c797fe031e13080c78b52031e2f78c0280b3189402cc6270e9d00160aa800597a2001606c800597da00160288005812600165f780058f06001611b80058d7e00165ff80058a02001613080058b5200166018005800a016602c80c7818e04561da82fa818f0234063c29d018f2fb4063c78f031501660aa8059812601665f78059853a01665f6805980a2016606c805997fe016613080598b520166601805998ba01662808059800a01665e880598f0601661ae805990be01663de805991c6016646e805991be01661e9805984ca016611b80598d7e016659c805997f2016656b80599342016650b8059876a016617d8059818e01664f2805981e2016613880598c7e0166100805990e601664488059822a016637e805980be01660dc805980b2048e0428123874a048e073894a81e32fe4078c9a101e32fb4078c6bf01e303c4091c08b02470214091c74f02472f9c091c62702471bf4091c2b902471b5c34240f1892203c63c180f1846e03c614e80f1842e03c605984c8818f0144063cbf9018f285c063c9a1018f2b5c063c783018f2fb4063c6bf018f2ce4063cbd1018f1c3c063c51f018f0e04063ca6d018f1b5c063c193018f048c063c6730b9502fe10b80bf897a0d3a002c155000b024c002cbef000b0a74002cbed000b0144002c0d9000b2ffc002c261000b16a4002cc03000b1e0c002cbd1000b1ef4002c8e3000b0994002c6bf000b2ce4002cbf7000b03c4002c9ef000b147c002c815000b001405fcbe7017f031c05fc0bf024f18dc093c57b02b903ae0bf80eb8312080a06ccbeb01b3216406cc09301b32fbc06cc29d01b32fb406ccbff01b3140406cc05101b32f4406cc6bf01b31e0c06cc3dd01b3243c06cc26301b3000406cc2e901b32fdc06cc6fb01b3300c06cc3b501b30bec06cc0d901d718fc075c38d01d721cc075cbe701d712a4075c2e3070903665f680d997d603660aa80d9812603665f780d9853a036628080d9892203663d180d98cfe2f9a059c29d0869029e248863e81272ffc049c093014f0984053c051014f2f444c4409397d6024e42c809380a2024e5e880938f06024e46b890e80a32ffc02840598552016610b805989920362028c05100b30164049c85901272fac049cbd1012709843b1407b8a0202ca02cc05100b32f4402cc8d700b3243c3ba405182aa01465e8805197da01465f78051853a0146028805995ae0166564805995a601665fc8059811a016602c807b8cb201ee0fb807b870601ee25b807b97d601ee248807b928a01ee35f807b8c7e01ee114807b90de081202cc05100b3130c02ccbef00b3016403dcbff00f70ee403dc29d00f72fb403dc3bb00f70ed403dcbf700f71afc03dc77500f720ac03dc70900f72f9c03dc57f00f714ac03dc0eb17d50166028805995ae01665fc8059925e0166028805997de016614e805980b201ee248807b8a2a0e0a02cc05100b32ffc02cc6d900b32b4c02ccac900b32f4402ccbed00b317c402ccc0300b3238402cc77f00b318fc02ccb77119101460aa805197a201465f6805197fe014604980518ef2014632c8051829a01462b6805183ee01465f580518d7e0146053805180a201661da805987720166214805997ee016616e805980c6016632580598ab201664708059906e0166069812680a3029c028cbed00a3024c028c14d00a31afc028c1f700a32fac028cbd100a315b4028c65900a31de4028c05900a32ffc028c50100a30554028c05100f72fdc03dc79d00f701ec0a7c491029f23840a7cc03029f049c0a7c48709d9049e5f7812797ee049e3bc812797da049e35f81278f3a049e3688127853a049e0c5812797f2049e4cd81278602049e1108127842e049e25e838480f72fb403dc6bf00f7224431f4051814e0146049805183ee01465f5805197a201462b68051829e01460a38051989a01462eb80518cb2014602c805197fe0146280805182aa01465f78051893a01462b0805191c20146601805185f60146028807b892201ea08dcbef02370a7408dc567023716c408dc4c902370e1408dc465044101ee1b1807b853a01ee03d811b86e2046e227811b8b8a046e292811b897a046e109834e80a3029c028c09300a32fb4028cbd100a315b4028c05900a31404028c1f700a32fac028c8e100a3300c028c2fb00a31afc028c5d700a32fbc028c29d00a318fc028c87300a3014408ac183022b05ec3704051812601460a680518ef201465f680518d7e01465e880518ada0146053805180b20146280805197fe01460fb805197d6014624e80519122014638880518e1e0146658805180be01462eb805182aa01464398051851e0146626805191c20146601805186c601462b08051829e01460a380518cb2) (ReplayFast.packedGroup 6 0x31e5fb80c7818e03c65f580f1892e03c621d80f18a4203c65f380f1831a03c640a80f1980603c61dc80f18b661582063c927018f2fdc063cbed018f1afc063c657018f0144063c2df018f086c063c217018f038c063c069018f2014063c521018f1584063c5b3018f0004063c9811805025e5f68097812e031e3d080c781e2031e0bd80c7818e060e3bc818382a21a420bdc17b1805031e5f680c7812e031e3d080c7800a031e1f380c7818e060e35f818397d6060e24b81838316060e5fc81838c2e060e5fb81838e9a02ca0bdcbed02f71afc0bdc2a902f700140bdc09702f71e840bdcbeb02f71eac0bdcbe702f7031c0bdc49102f7180c0bdc4c102f708e40bdc08502f706fc0bdc22302f705ec0c1c52703071ea40c1c38508f1025e0c18097812e064e5f5818d8eea06364468980812f060c04bc4c1012f0aa404bcbed012f197c04bc6a1012f08ec04b4183831a060e0c1819384ca2faa0c6cc03031b00140c6c4c1031b0aa40c6c0c7031b12440c6c3e7031b180c0c6cbed031b1afc0c6c183031b2fac0c6c497031b08e40c6c81f031b0e6c0c6c43b031b06fc0c6c521031b2fdc0c6cbe7031b064c0c6c527031b16c40c6c5b3031b0bb40c6419397d6064e11c81938982064e1c381938cb62fba0c6c5b1031b1dd40c6c7f7031b0ee440a418382de1dd2063c3e7018f2fb4063cb39018f2204063c0c70307300c0c1c183031b1e840c6cbeb031b125c0c6c193031b06340f3cbf703cf185c0f3c7791301064e1308bea831b00140c6cbed031b1e840c6cbeb031b157c0c6c18b0165060e5c681839716060e002818381b2060e5f581838eea05ba06cc4c101b30aa406cc60301b3125c06cc23901b3161c06cc81f01b30e6c06cc43b01b3019c06ccbf901b32fdc06cc3770c79031e5f680c78a02031e1f380c78c06031e06380d98f4203665f580d9892e03660c180d997ee03661da80d984de036630b80d98ef203620c5c2390ec1060e063818397da060e3d0818397d6060e130818397da060e3d0818397d6060e30181838a02060e2af8183825a060e43e81839102060e5bd81839672060e0c1818b8ace062e1f780b283072fbc0c1c8d70307060c1fa412d97da04b643e812d96f604b6150812d97de04b6096818b91ae060e40c87b282f70f9c0bdc60302f72fb40bdc2a902f713040bdc82102f716c408cc5670d51031e15480c78a02031e1f380c7800a031e30180c78982031e2d880c78ace031e5f780c797da031e44080c7971a031e5c580c796f6031e59c80c7966e031e24880c78eea031e0b780c797d6031e24b80c78472031e1cd80c78876031e2bc80c7842e031e1bb80c797ce031e1d280c7818e0466347811988f6046608c86a882df13040b7c2a902df2fb40b7c65f02df17ec3504155810a0fda0a7c29d029f2fb40a7c491029f1e8c0a7c3c9069d04ee198813b83a204ee3148460824f2fb4093c13b024f02141654115801204566268114824b006423541238052048e77881238d6e048e37281238632048e741812389ce048e77681238d5e048e3718123849a048e0d881238daa048e1c581238496048e7d581238e5e048e11681239cca048e73f812389f2048e77481238d56048e36f8123898e048e7d38123855e048e7e2812382a6048e0b7812384b2048e44583aa8237194c08dc7810e1104664368119833604660fe81198bbe04660f38204822b0e7c08ac2db124d03c61328bea81cf21f4073c7d3115d036600280d986e203662b080d986ba036611c80d983da03660fc80d98b86002205ac843016b237416a40b397f202ce57280b38eea02ce51280b38d0602ce41e812481272f9c049c7ab01271a042534059877201662bf870c80a30ee4028c57f0e1100165ff8005816a001613280058bfe001605a800584c200165f6800597a200160aa80058126001605a8005800a014635f80518f52014606c805181ce014611b8051830a01461c180518efe014602880598f7a01664718059816601665cd80598d46016622d8059917201665fc805997de01664d080599122016602c80f18f3a2fda059cbed01671afc059ca0d01672854059c6690231016624e80598f7a01665f680598d7e016611b80598d22016644880598dfa016602f805980b202ce0dc80b397ce02ce06b80b3810a02ce17180b281cf09841e940d997a2036615180d9853a03664c38bee816b001405acbed016b1afc05ac77f016b024c05acbeb016b2fb405acbd1016b0f4c32f40938f060142046c229070900160288005800a0236221808d97a20236002808d8cb202360aa808d812602365f7808d816a02363bc808d97fe023606c808d81ce023603d808d811a03c629b80f1980603c6173869081cf2f44073c00501cf1de4073cbeb01cf0b9c1e940d9800a036621f8050816b001405ac051016b110c05acbff016b2f4405ac051016b001405ac43f016b036405acbeb016b01ec05ac659016b1de405ac155016b024c05acbef016b0a7405ac2e7016b317405ac35d016b1a4405acc03016b14dc05ac115016b2fdc05ac0e7016b060405ac05d016b14ac05ac0b501e3021405940b5816a03c6220832481cf2fe4073cbed01cf2ffc073cbd101cf0144073c00501cf10fc073c0d901cf2fac073c07b01cf1de4073c2e701cf1a44073cc0301cf14dc073c35d01cf)) (q (ReplayFast.packedGroup 6 0xd404ac737012b2fe404ac58b016500d65f68035812600d65c18035801e00d635f80358f5200d629380358b2200d62948035812e00d61548035978e00d630180358aa600d64368035812a00d616b8774801f025c007c23b001f00b4007cbed001f1afc007c2a9001f024c007cbc7001f300c007cb83001f0f9c007c603001f02ec007cbeb001f091c007c249001f08d4007c0c1001f164c007c0c7001f1de4007c147001f0b5c007c4fb001f1224007c619001f1034007cbef001f01ac007c073001f042c007c109001f03bc007c1b5001f0d7c007cc05001f00d4007c00f17cd031e30180c78126031e5e380c79806031e01680c797da031e1f380c79706031e15480c78d7e031e06080c7897e031e5fc80c7970e031e30b80c797ee031e2c580b2818316c4060c5670183196c5f740bb805a02ee5f680bb8d7e02ee04980bb9706150a04bc02d012f001404bcbed012f10b404bc6bf012f024c04bcb87012f2e0c04bc761012f2fe404bc0970177166c05dc92701772fdc05dc58b0165025e0168097800a025e5f68097885a025e0498097978e025e60180978c06025e08a809797da025e35f80978126025e5c180978efe025e0028097805a025e5f68097885a025e3b0809797f2025e04980979706025e5c380978b16025e35f8097812e02ee3bc80bb8f3a02ee2ef80bb8dae02ee36980bb82a202ee5c280bb8f5202ee44880bb8f7202ee42180bb90a202ee4128622812f001404bc02d012f2fb404bc42d012f1d8404bcbf9012f1afc04bc093012f2e1c04bcb83012f0f9c04bc617012f2fdc04bc58b016500b60168097812e02ee1328bea812f024c04bcb85012f2f1c04bcc03012f0aa404bc02d012f025c05dc5290177053405dc3bb0177116405dc3e701770ea405dc0bb0183180c060c93d01832fe4060c32b01832fdc060cb7501832fb4060c127018303b4060c57708f5025e0a6809787ce025e30180978776025e222809786ee025e49e80978656025e26080978b62025e2af80978fee025e5f580978a1e0302016c005005b1304016c2a9005b024c016cbc7005b300c016cb83005b0f9c016c603005b2fb4016c6bf005b025c016c0c7005b133c016c529005b149c016c7a9005b0d84016c491005b1a84016c65f005b0df4016cbe7005b08ec016c1e3005b0364016c779005b0144016c7b9005b03cc016cbf7005b0dc4016c44f005b101c016c3ff005b15ec016c637005b00b4092c495024903ce448879c81b308ec06cc2a901b3024c06ccbc701b3300c06cc3e701b3180c06cc61701b32fdc06cc0d901e71164079c61101e71cdc079c63701e72fe4079c12701e71dd4079c57701e71ee4079c8d717dd03665f680d98d7e03660288774818f025c063c4c1018f0aa4063c093018f2f1c063cc03018f2e0c063c3e7018f180c063c5b1018f1dd4063c567018f2fbc063c0c701b308ec06cc23f0911031e5f680c78d7e031e350877e812f2fb404bc6bf012f024c04bcb87012f2e1404bcb83012f001404bcbeb012f03643bf40938552024e0638093829a024e1f380938c06024e1dd8093888a024e04980978a12025e11d8097812e03ce5f680f3847e03ce07981298d7e133a079c2b50b6103c642580f1916a03c633680f1906a03c609480f183fa0812060cbf901832fdc060c499018311f4060cbe701832454060c92101831934060c16701830f84060c21b0183085c060c0e3018301a44024093818e024e04b809397da024e35f8093899e024e154809381e2024e3bf809397da024e3018093829a024e49e809397f2024e195809397ee024e35f80938126030606080f395ca03ce1f380f38d0603ce21680f3877603ce22280f386ee03ce04b80f3971a03ce3a580f38abe03ce3a780f397de03ce5f580f3922e03ce079812681e3180c078cbed01e3025c078c6bf01e3133c078c2a901e30f9c078c4c101e31dd4078c5b101e3031c078c14d01e30eec078c44b01e30cac078cbf701e3157c078cbeb01e3195c078c2df01e3086c078c21701e3038c078c06901e32014078c5f501e30e443de40c7818e03c611d80f187ce03c632c80f18c2e03c65fb80f18eea03c6000835c818f2fb4063c097018f1afc063c77f018f031c078c18b01e323842b640c797da031e04b80c78d7e031e3bf80c79806031e00280c797da031e06380f1885a03c63b080f197f203c604b80f18d7e03c626780f18c0603c6078817b812604565fb8115876a045608a856081e305ec078cc0301e32fb4078c0c701e310b4078c3e701e3025c078c6bf01e30aa4078c0f102fb060c0bec59302fb062c0bec77902fb05440bec5d702fb15b40bec98702fb18640bec17d031b01c40c6c1b9031b017c0c6c63f031b2244388418b97da062e59c818b818e062e002818b885a062e3b0818b8d7e062e1f3818b8c2e062e5fb80b28307133c0c1c603030716c40c1c567030715145f740f1855203c606380f197da03c621680f1812e03c635f80f1899e03c61f380f18c0603c60f880f1898203c20bdc0c702f70f9c0bdcbeb02f7212c0bdc1f102f7185c0bdcbf702f71dd40bdc00106b903c62d880f18eea03c602887f6818f1dd4063c0c701e308ec078c23f06b9031e00280c78c06031e5f680c7812e031e35f80c7899e031e15480c787ce031e26080c78eea031e2d880c7924e) (ReplayFast.packedGroup 6 0x2ffc076c16b01db27b4076c39701db125c076c0b501db0434076c95101db0804076c0c101db2fbc076c38701db08a4076c20501db2594076c3d10f4d02ee15480bb817603b65e580ed980603b626080e5800a03961f380e597da039635f80e58bd603962fb80e58b4a03960608bee817702ec5ff40d997f2036652480d9892603662a480d9827e1a2205dc06b01772fac05dc2610175031e24985ce817702ec063c6910ee902ee00280bb980602ee05d80c797de031e2b386088183140432d40bb8eea02ee4c380bb97fe02ee03580bb84c22faa05ac5ff016b149c2d240b39b5a02ce19880b383a202ce31580b385120c3a055c3670c2901ae002806b80d602ae11f80ab8c1202ae3ba80ab847602ae34787b8812f14042a14095870e02560758be68127238c049c2b10f7101ce5e5846280d70014035c2a900d70f9c035cbed00d71afc035c60300d72ffc035c4c100d7003c035c6a10bd9003e260800f85521692002cbff000b182c002c00f000b2fac002c2650009017610b805d843601761e1894480a7014c0554035839e00d60e28804805b06241fb400f800a003e007802d805a00d611d803584c61142016c00f005b00b401ac9ef006b2fdc049402d97da00b6007802d8f0600b635f802d805a00d624a803597ee00d632b80358e2600d62168035800a00d65e98035806a017613187bc806b125c01ac499006b00d402ec89f0f0900d6245803588fe00d60a7803591ae2fba016c02d006b003c01ac783006b2fb401ac6bf006b2f4c01ac16f0efd00b6007802d800a00b60168035847600d634b8450805b0014016c00f005b2f4c016c02d006b098c1e0402d800a00b6007802d8f0600b65e9802d82de00b62fa802d8a0200b6007802d8f0600b6002802d97a600b63de802d91ae00b65f7802d8b5200b6601802d853a00b65f6802d8d7e00b6623802d8c7e00b62b0802d912200b629b802d8e2600b632b802d8c8e00b65fb802d97ce00b63748154800b003c002c005005b08ec016c23f08a10016002802d8bfa2ffa002cbff000b00b4002c00f000b1e0c002cbed000b1afc002cbd3000b025c002c035000b01ac002c77f000b003c002c9ef000b2fdc002cbeb000b001402ecbed00bb10b402ec78300bb1afc02ecbd300bb124402ec7ab00bb2f9c02ec05d00e70984039c65b00e706e4039c7bd00e72fbc039c8e300e72384039c68f00e70a84039c92700e701c430c406b8e1e01ae5f5806b84c201ae3de806b91221ea201ac097006b2fac01ac005006b2fb401ac02d006b10b401ac00f006b1e0c01ac6bf006b2f4c01ac501006b2e3401ac0b3006b0aec01ac9ef006b09bc01acbf7006b0d7401ac7bd006b262401ac5a9006b238c01ac68f006b2fbc01acc03006b0a8401ac2fb006b01cc01ac03500d718fc035c82700d72244035c06b012b01c404ac7e10df901ce5f78073854201ce5f68073892201ce3d58073812a01ce5f3807380e602d641385da81672fb4059c00f01672f4c059c6bf01671e0c059c097016700b4059cb3901672fac059c70f01671c24059c06301671bbc059c51f01670394059c0b3016b18fc05ac891016b09843de40b3971602ce28080b397d602ce5f680b3885a02ce00780b38f0602ce5e980b3892202ce09680b3837202ce13080b386ba02ce3de80b3816a02ce4c480b38b5202ce42880b3904a02ce47180b38d1e02ce06b80b387de02ce03880b397f202ce41380b3929602ce35380b38b6202ce1bb86c6812f2fb404bc02d012f003c04bc783012f1afc04bcbd3012f1e8404bc84b012f133c04bc90f012f0aa404bc8e3012f1dfc04bc63f012f1d2c04bc68f012f2e2c04bc873012f0a4c04bc3ef012f100c04bcbf90d05025607a8095904a1d72016c02d012b17f45ff402d800a00b6260802d855200b6016809597d6025621d809597ce025600780958f0602565e9809597da02565ff8095892e025604a8097830a025e10f8097812e02ce4f780b397ee02ce05980bb84de1ef2059cbed01670614059c00501671304059c49701671484059c2a901671afc059c8e301671a3c059c8d701672384059cbef0167300c059c1c30167105c059c527016714bc059c10101670fa43d44097924e264204ac005012b130404ac519012b0ddc04ac521012b0aa404ac43b012b2f9c04ac00f012b1e0c04acbed012b1afc04acbd3012b140404acb8b012b2e3404ac43d012b158404ac88d012b032c04ac7bd012b262404ac8e3012b1a3c04acbef012b029c04ac3ef012b085c04ac387012b106c04acbf9012b022c48f402d801e00b63c1802d97da00b635f802d805a02565fb8093800a024e2608093924e2ffa01acbed006b133c01ac8e3006b1a3c01ac101006b235c01ac5b1006b0fb401ac771052100b64f78940801f2ffc007c093001f2e1c007cb85001f0f9c007c603001f00b4007c00f006b0cac01ac14d006b0eec01ac93d006b2fdc01ac445006b2fe401ac377006b1a0c01ac621006b1d3c01ac913006b157c01acbed006b2fac01ac7a101e1003e154800f8126003e5c1800f978e003e301800f97da003e35f800f812e003e00780358a5200d62c880358f5200d601a80958ef2025616b809590da02561c98530806b2fb401ac02d006b024c01acb83006b1afc01acb87006b0f9c01ac603006b185c01acbf7006b))) (q (q (ReplayFast.packedGroup 6 0x746248862c81872ffc061c00101872fdc061c3b501870984061cbeb01870d84061cbe701872fb4061c0fb01870b8c061c0c303a31ea40e8c86d03a32fbc0e8c29703a30e140e8c22903a3224c0e8c25903a3022c0e8c08503a3078c0e8c08903a3074416acbf905ab23b416ac44d05ab263c16ac75105ab219c177425997fe09665f6825984c209665f5825981f609663d08259892211ba12bc48504af123c1c241d1978607465e8881081872ffc061cbed01870984061cbeb018703ec061c7a901870d84061cbe701871de4061cbeb01871e84061c86d01872fbc061c29701871244061c1510187030c0e8cbf903a328940e8c7670ea1054e564815395a6081209dc647085d049611681258dda04ea057c12517e1001e78f80078dbe001e26380079f4e001e14880079fba001e142800797de001e60180078866001e3028007807e001e337800782a6001e12c8007862e001e0e88007861e001e73b80079cea001e39680078bd2001e4038007901a001e12b800786e2001e1a880078936001e0578006859b0ed44a742bd838e117a15dc4c105770a9415dc50508dd0ae61c482b98ace0ae634782b988f60ae639c87b880eb1b0c03ac6cd00eb00bc03acbe700eb01d44bf410d97fe043613281038576040e15c81038a02040e3d481038eea040e1568103859a040e3dc810382060436448870e82070ab4081c00f02071dd4081c2cd02071ee4081c8e302070ae4081cbff020714a4081c50102070d7c081cbe702072fb4081c49702070aec081c7a902070ee4081c2bd02072fe4081c4e502071a0c081c489020721cc081c68f020713dc081cbef0207089c081c10302190b361308bfe857b07e441c42b985720af65ff82bd85760af600782bd8eea0af615682bd911a0af61fc82bd857a0b365e882cd8b120b360da8bf8857b0ae415ec2bb057b1dd415ec401057b0ab415ec7910f710aee35f8bec8573182c5ff42ad855a0ae642582b98abe2faa15acbcd0d210ab615682b5856a0ae600782b98eea0ae61b882b986d60ae65fb82b997f20ae65f682b999620ae64f382b993da0ae634182b98d7e0ae64b78710856b2fb415ac775056b003c15ac6bf056b1c3c15ac2ad056b1b6c15ac6d1056b0ad415cc36b17f10ad63418512855b212c156cbeb055b214c156c603055b2ffc156c49707350aa614f86a485330a7c14c42a789720af2062c3e30481001e78f80078dbe001e26380079f4e001e0a9800784b2001e18b800783a2001e18780079cea001e142800786b2001e4598007800e031624680c5848e0d52015c3030057031401542a18df20a860ec82a19c9a0a8673282a19cfe0a8615982a190b60a8633c82a18d0e2fba14ec6e3053b0d0414ecf1f053b1aac14ec85b0d7508f67d4823d9f4208f67e1823c8527317c10e42919f820a467df829187f63e82109c29f04250a3e5b3841485170f8c145c33d051731cc2d740f597de03d608880f58c5e03d619180f48513120c137c67d134d0936341874e84932ebc124cba10829091e5fb82479f62091e47289b28483113c120cc43089108265fc820986ce082211bc8db0e1508d62688235895a1482111c3e309c503c63ba80f0842715ac5f7420997f208261f184f483fb17fc0fec8e303fb23840fec1f70f2107e6448879c8327235c45741838476060e3f2818380ce060e38881838e12060e0c9818283ef0f7c0fbc3d503ef300c0fbc57b03ef05740ff41f18982249a0f6c859058905d60078175931e2fb2092c8590249050e5f381438d7a050e33e814382ea050e0a184e483cf2f2c0f3cbd103cf300c0e7c3e30965063e3a1818f8e22063e384818f827a063a0a1c71102871c240a1c143031f05ac0c7410b82160d2a0e2c779038b1df405541b9944a26aa0dac4970b0d065e04581978d060d3a0c9ca2303271b043a8418d87e20636512818d97f206361df818d85b61d7a0c5c3f10317286c0c5ca25031705f45fc418591062fba0c1c16b12dd0606331852082fb182c39a417b82ae05ee0a48c0482eb19f4424416f811608720b3c13302cf04dc0b3c6b312a5055636881558db605d20a7c49707310536511868c81ef131407b41478bde11ca096c857025b1954096c99d025b19dc34f412986ca04a6270851c824f3eac166412597a20d7208acbeb022b1e6c08ac7a509010436296810d98be0a2a085c0b9021724dc28e40f381e62fc2084c30d066d040624981018742112a07ac8770d6103ce26080f3855203ce3ba80f3800a03ce5ff80f38bfe03ce1f380f38b4e03ce2d280f397fe03ce00780f397da03ce13280f397d603ce34780f38f7203ce11d80f38d4203ce35f84ce80c3191c030c06117cd03c646b87f281cb300c072c86f01cb21c4072c4d7032d01ae5f3806b830206e2007cbed001f0014007c6bf001f01ac007c0bb001f0f9c007cbff001f17fc00740bb8a021dfa035c0bb00d720a4035c0e500d72384035c06b01e32fac078c77501e31ee4078c26117fd03be2f0835c81cb0aa4072cc0301cb130407240ed897202d205dc2a90177124405dc06b01772fac05dc00501770f9c05dcbed01771afc05dc0bb01db207c076c60301db08e4076c4c101db003c076c43b01db2fdc076c6a301db019c076c77501db2f9c076c79d01db2fe4076c7af01db1e7c076c81501db2454076c64901db) (ReplayFast.packedGroup 6 0x9b40a6cbeb0cbd03561a18108818f031c06ac0c301ab2ffc06ac00101ab2fdc06ac3b501ab02dc06ac1e301ab074406ac26d01ab2fac06ac70d01ab096c06ac50101ab21f406ac7d501ab22ac06ac53d01ab12542b040c7816e031e06180c783c6031e0e880c784da031e5f580c78e1a031e32380c797ce031e5ff80c78486031e00080c797ee031e59b80c7818e035626180d595b2035656b80d5959203560a980d5917e035633280d58452035612b830a818f030c063cbff018f078c063c1d1018f18fc063c873018f09c4063c74b018f0004063cbf7018f02dc063c70f018f1ddc063c3b5018f09b4063cbeb018f1c34063c647018f2f9c063c779018f0184063cb39018f1404063c14d018f1584063c227018f0dc4063c327018f0c94063c447018f0354063c2fd018f0964063c27d018f031c601427d97de09f614d827d870a12a212cc0c316f5089e05b822783c6089e0e882278e1e089e5ff82278002089e5fb8227876a089e3bc822780b2089e061822797fe089e0e882278e96089e5f7822784da089e5f58227966e089e34a82279806089e15882278002089e5fb82278a02089e2b382278536089e327822785d223020a6cbff029b00040a6c49517ed016605b8059818601665ff8059800201665fb8059967201660f1805983a20166136805997d601665098059829a016628f805980b2089e3bc88ec830f061c5f540b7818602de05b8b8c83eb0dc422241698d2a300a09dcbeb02771e8c09d40b7818602de5ff80b784da02de5f580b783a202de12180b7800202de5fb80b7966e02de12c80b782d202de45f80b7873a02de10280b7845202de0fa80b7816e089e113827d84ae09f62178273818609ce136827397d609ce3d1827397ce09ce43e8273892209ce11d827397fe09ce000827397ee09ce12d8273967209ce15282738b4209ce1718273929209ce1c38273823e09ce139864e84af08ec12bc64704af1f9412bcbe704af1d2c12bcbef04af0a5c12bc5a104af0b8c12bc3850af9089e061822784da089e59b822797fe089e12d822782d2089e5f5822783a2089e1218227917e089e1ce82278772089e000822797ee089e28082278902089e33282278dee089e43e82279156089e29e8227892a158205bc0c3016f2ffc05bc001016f2fdc05bc501016f02dc113c2a5044f13042d841f597d607d642781f58f4219920b4c0c302d32ffc0b4c00102d32fdc0b4c50102d302dc0b4c2a502d305a40fac4c10b61060e1528183898216c20b4c25902d3030c0b4c26d02d32fac0b4c1f502d30a940b4c85902d308ec0b4c3b902d32ffc0b4c00102d32fdc0b4cb3702d32ce40b4c1d102d30adc0b4c3df02d3060c0b4c77902d31bcc0b4c2ef02d31f440b4c169044f09f4113c2b1044f300c113c695044f0dc4113c4b10b9d05a63e8816982d2089e22b869c83070f9c0c1c3df030716840c1c26d03072fac0c1c1f503070a940c1cbff030700040c1cbf7030702dc0c1c3b90307096c0c1c1e3030707440c1c2570307060c113c757044f089c167c6db059f05a4167c74b059f18fc167c711059f21cc167c7db059f0614167c7d111510ade2d082b783ea0ade15282b797fe0ade00082b797ee0ade05b82b787720ade4f282b799720ade1f382578186095e136825797d6095e42782578476095e5ff82578002095e5fb82579672095e0f1825783a2095e280825785a6095e0c182578eae095e4328257895e095e5f782578c7e095e29882578436095e15b825784ae15820facbff03eb00040facbf703eb2b240fac26d03eb2fac0fac2db03eb12440fac7a303eb2f9c0fac2cf03eb07d416fc2df05db1684176c3e305db0824176cb1705db1d9c2e542df81860b7e5ff82df80020b7e5fb82df816e0b7e28082df854a0b7e26085b0859f030c167c26d059f0b6c167c87d059f0964167cac9059f2ffc167c001059f2fdc167c0b7059f0a94167c25b059f2cdc167cb39059f0744167c501059f0b3c16fc4c10b610b3e5f582cf8f460b3e5f382cf8f420b3e24882cf854a0b3e2d082cf84120b3e16782df8f2e0b7e2e8862c859f2fac167c7a1059f1244167c965059f0b3c16fc4af08dd0b3e1dc82cf97d60b3e38082cf8ee60b3e3b582cf8c1a0b3e167878a85b7096416dcac905b70ee416dc0c305b72ffc16dc00105b72fdc16dc0b705b70a9416dcb3705b72ce416dc1d105b709b416dc50105b71d2c16dc63f05b709c416dcbef05b70b6c16fc2df05db14c4176c2e905db1e5c176c2ed05f30f9c17cc3e305f30f7c17ccbf905f31c7417cc96505f31d5c17cc20105f31de417cc77505f305941d642ed854a0bb626085b085d31d2c174cbef05d318fc174c02305d3070c174c87305d32ffc174cbeb05d31a54174c1f505d3300c174c2fb05d31b84174c63105d30b8c174c5b105d32f9c174c50d05d32c34174c3e30ba90b7e06182df97fe0b7e0e882df8e960b7e5f782df8a020b7e15b82df872a158216dc0c305b72ffc16dc1d105b71d2c16dcbef05b718fc16dc50105b7073416dc02305b70e5416dc2b70ac10b561c282d583ca0f6212cc0c316f5078e1318bfe83a31afc5f640c397da030e35f80c381860742042c08b010b02140f1ca1b131507465ff81d197da074613081d197d6074607d81d18f4207463d481d190da07465f781d1852e)) (q (ReplayFast.packedGroup 6 0x113c032c07d00cb0384032c0650343021c0d0c3290343191c0d0c06103431f940d0cbe703430c9c0d0c90f0343068412bc635058d08de5ff823797da08de35f82378ef208de38482378e1e08de11b8257842a095e05d82578486095e3f2825785ce0d72121c24317d508de5f682378d7e08de3bc82378e1e08de5ff82378cb208de11b825797d6095e10c82578f52090e448856e84331afc10ccbff0433130410cc00f0433028410cc7510433022c10cc21704330b7410cc26f04332fdc10ccbf90433086434d42378ef208de5f682378d7e08de384823797fe08de26082378cb208de32b823797ee08de493823785ce0f4a114c6bf04532524114c067045312bc114c75104531694114ca250d31089e3a8822789ee089e05087a8839b016c2bd407191c601c6347807191c201c603881cc8433098410ccbf104331dd410cc81f0433088410cc21917dd08865f88221930e088665f80fc84332fc410cc7750433159c10ccc0304332f2c34842158a021ea2109c4cd04270a64109cbef04271afc0c1420f91a2083e319893483ef1de40fbc1590e1107d61f883fc83cf0e2433841e3876e187a0e8cbed03a31afc3bf41cd8406073634780d6835b300c0d6c5dd035b159c4ba41a392161c220d0c8b703431394104419b8a021ec20c8c6bf0e95063e0d1818f835a222a0c6cfa70521036652580d88267286c09940f58d7203d20c3c23717e1060e32d8bec82db1d8c5f84169855a0fe20b2c54517d903660b280d88267327c0c640f5826603d20a9c5ff03ed045608a88a6805b00b405f414d89be300a082ca57020904b630381e6805700ac5f3405187760142054c0a5015103f62448bf081e31dec09640ef91c60b62072c21317dd031e39e818e818703bc5f840b787962fb204cc3190133083c2e3408583a60af202ccbed00b30164042c0c317050166061805997fe0166000805997ee016659b8059967201660f1805983a2016613680598a02016605b8059818e016636d805980b202163a580858c7e02165f7808590e602160c3808591360216448808597ce0216072808585360216254808597de02165ff808585c602161c28085876a0bea02ccbff00b3000402ccbf700b3021402cc0590133054404cc3b501330f9c04cc3710889016602c8099818e0266248809984da02665f580998f4202660e88099813203c637880f18ea203c6045846e813302dc04cc0c30133078c04cc1d101332ffc04cc70901331de404ccb390133031c04cc5df013303c404cc1a10133000404ccbf70133021404cc3b5013309b404ccbeb01331e8404cc24301332cdc04cc09901fb0e7407ec20501fb045407ec22901fb09cc0fa4099818602665c5809981e2026639d80998ee602663bc809997fe026659c8099818e02662ef80998e4202660cd80998db602664328099876202660d080998a020266136809983a2026659b8099800202665fb809997d60266121809980b202663d0809990fa02663d1809997ce02660428099854a02660a68099813203f61da80fd81fa054e044815397f2054e32081538592054e1b7815395de054e2ca81538f2e054e2e4890881fb030c07ecb8b01fb2ffc07ecb3901fb031c07ec5df01fb03c407ec19b01fb1b6c07ec86501fb068407ec50101fb09b407ec1d101fb2cdc07ec00101fb2fdc07ecbeb01fb090c07ec05901fb1e8407ec87d01fb1e8c07ecbe701fb021407ec49101fb0a9407ec14d01fb026407ec3b501fb03f40a9c2d102a7054c0b4c21902d3164c10a415397fe054e16a8153839a05a2078c14d01e3030c078c50101e32ce4078cb3701e32ffc078c00101e32fdc078c05901e3031c078c5df01e31244078c26d01e32fac078c7a101e31e8c078cbe701e30a94078c08501e30ed4078c1d101e3090c078c75701e31d4c078c59701e31de4078c6f101e32e2c078cb7b01e303c40a9c48102a7054c0b6c0fd02db05b40c1c219030708240c1c2d5030725940b4c2fb02d305a43cb416d818605b6280816d8b4205b62c9818281fb09b407ecbeb01fb1e8c07ecbe701fb0a9407ec4c1129103c65ff80f1800203c65fb80f184da03c65f580f18f4603c65f380f1854a03c604280f1876a03c611d80f183ea03c62d089488133124404cc5df01331b6c04ccbeb013303c404cc95301330c8c04cc77901331bc404cc7530133165c04cc09901fb18ec07ec27b044102663bc809996be02665ff8099876a0266248809984760266240809982a6026646a809991d20266601809985f6026616a8099813203f626680fd8b4203f65fc80fd8fda03f620880fc82a71de40a9c1cd02a705b40a9c09902a71684222414d8186053659c814d80b20536063814d8db605362ef814d84da05365f5814d90fa0536152814d83a205365f7814d86660536078814d92a605363e8814d8ef2053611f863a810b030c042c0c7010b1b6c042c059010b2ce4042c1d1010b02140a6c2a3029b0a5c0a6cbef029b1ddc4a94085818602160f1808584da02165f5808583a202165ff80859672021606380858db6021602c8085816e0216000808597ee02160a680858f4202163d1808597ce021604281538922054e3bb81538322054e3ab815392a6054e03081538762054e1da815397de054e53681538556054e4d08153890a054e247815397f2054e1f584cc829b) (ReplayFast.packedGroup 6 0x23624a808d80b60236131808d84c202365f5808d8c02023602c808d81c2023608e808d97da02365f5808d844e023635f808d840e02365f7808d811a10ba070c05b01c30004070cbf701c303840f9cbef02e9038600080e197ee03861b880e1876a03865fc80e19342038624a80e184c203865f580e18c02038607081f38c8e07ce03081f397ce07ce19281f3864e07ce17e81f385fe07ce08281f395ba07ce50c824c8277140409dc0a10277169409dc38f0e9d041614d8105847e041626081058afa0416395852481c30a6c070c00101c32fdc070c37101c30ed4070c60101c31254070c05b01c32fb4070c26101c32fac070c26301c30384082c13b020b10bc082cbe7020b1244082c7a1020b08fc082c32d020b18b4082c0a9020b11bc082c1c3020b07cc082c2e3020b080c082c0cf0a4903864d080e1979203865f680e18f7603863e180e186ae03860708105850204163e981058fae2cd2070cbed01c31afc070c6fd01c3225431f408d97da023635f808d8dfa023644a808d8f6202360cd808d914a023644f808d853602365e4808d894a0236251808d86760236070808d820a0f3a034c4c300d30d5c034c08d0af9016e601805b8c02016e114805b97de016e14d805b8562016e02d8069846e01a202dcc0300b708a402dcbef00b7159c02dc2b100b70a6c02dc00100b72fdc02dc60100b70b1402dc05900b701a402dc5ab00b7136c02dc15300b7132402dc38500b508de601823797de08de2b382378a4e08de29482378aaa08de1c281cd839a0de2114c00104530984114cbeb04531804114cbed04531afc114cc03045321b4114c21504530824114c63f04532fdc114c2c50453016411442098cba2fb2095cbf902571334104411f8f42047e248811f90da047e4a4811f843e047e08f812b82561f62114c2a504531244114c6bf04531804114c23f04530aec114c4c104531254114c37104531494114c77904531dd4114c5ad045316f431d41758c0205d65f6817584c205d65f5817584c605d60c881758f4205d6162817580b205d6152817590da05d6238817597ce05d61718175892205d610d817583ae05d635f8175842a05d64748175847e05d626081758c5a05d649d81758b4a05d60ba87d8811f0a94047c5f3011f0ac4047c567011f0b14047c059011f193c047c4db011f1594047c501011f149c047c529011f0664047c08f045307fc114c05b04530e14114c069045301cc42a408f854a023e2f9808f8562023e162808f80b2023e0f5808f8c9e023e047822982a608a642a80738eea01ca0d1c1a30e21089e24882278f42089e3d1822792e611ba10dc6bf043721b43d4420f968a224a0dcc7cd03730e74325416982d22fc20d0c4e703430c4c0d0ce8f0343200c73f41878526085a0bac5ad02eb0fc40bac21f02eb085c0bac27902eb022c0bac18702eb05d431d4187823e2fb20b6ce6502db399c0b6ce5d02db18a433c40e197da038635f80e1912a03863dd80e1914a038644f80e18f62038659e81e680d3300c034c53700d317cc03440bf80b6054a034cc0300d302b4034c0a300d30ac4034c567033900165f6800597d6001600280698d9a01a62388069837201a6447806997f201965f58065924e01965fb80658ebe0196326806589321e1202ac17f00ab062402acc0300ab17bc02ac14700ab155c02ac80500ab15c40ce400f8cb2003e2eb800f8ef2003e5f6800f8d7e003e034800f8982003e02a800f97d6003e013800f801e01965ff8065892e019603280bf877202fe44680bf8ac202fe3de80bf930e02fe5f780bf930202fe34780bf853e02fe60180bf8b6202fe29b80bf895e02fe05380be80cb009c032c06900cb08dc032c2a500cb0a7c032c16d17dd009e2fe8bfe801f1de4007cbed001f01a4007c00f004d0156034805597da01563bc805580ca015600780558c06009e11b8027804e2ffa007c6bf001f0854007c501001f003c02ac59d00ab167c02ac2a500ab0a7c02ac7bd00ab2fbc02ac18700ab22dc02acc0300ab139402a406997da01a635f8069820601a65f58069812e01965ff806580ca01a6173816880cb2fb4032c6bf00cb0194034c63f00d321cc034c1d100d317f4034c00f00d31304034c65900d31de4034c0e100d308dc034c0a100d31d44034c75700d3022c034c21700d3086c034c06903430684107c711041f1e74107c647041f2fdc107cbe7041f1254107c6e9041f0b9c107c981041f0f4c107c147180506860a081a18bae06863bc81a182d6068648581a190ca06865f781a18a5a06862b381a198060686173898081c317f4070c6bf01c30a94070c29f01c31ef4070c3d301c32fbc070c18701c322dc070cc0301c31d5c070c4e501c30fc4070cb8d01c32fe4070c69901c316bc070c36b01c3083c070c70901c31474070c3b908cd01962fe806580ca038615280e1853e03860b68bee80cb2fb4032c7a300cb2f9c032c7a100cb003c032c4c100cb1afc032c65900cb1de4032c23700cb08a4032c06700cb1c44032c16b044d01561098bf8804f0ee4013c4c1004f1afc013c659004f003c013c779004f0854013c0bb004f149c013c491004f019c013c21f004f085c013c75b004f1d44013c4f7004f12bc013c055004f009c032c0c700cb2794032c9e700cb2fdc032c37100cb1254032c52500cb)))) (q (q (q (ReplayFast.packedGroup 6 0x18637280618dd6018639980618d5e018637180618212018612580618cf201861578061831e018626380618b0a018609286de80b72ffc02dc0f300b3000402ccbf700b3023402cc00300b3054402cc3e70c2d000e3008003811a000e000800397ee000e162800380b2000e152800397da000e130800397d6000e13180038006016e02d806197f201860958061899a018619e8061811e01865f380618a0201863bc80618f460186323809080b7000c02dc23b00b70a9402dcbed00b7098402dcbeb00b7016c030c7a300c32f9c030c54100c32fb4030c26100c32fac030c05b00c30004030cbf700c31e8c030cbe700c30b8c030c2c500c3000c030c84f00c31804030c3b500c301a4030c06100e71404039c55b00e70664039cbef00e70dc40824069800201a65fb8069858a01a6130806997d601a61318069800601a6427806997da01a602d80698f4601a65f3806985c601a63f280698f3601a6248806990ba01a64238069847601a615280698d7e01a63bc806983ee01a6388806980e601a65f7806980d202ae3b380ab8da202ae36d80ab87a202ae36b80ab8da602ae3ac80ab8156036660380d9859203664cb80d9827e1d3a055c75901571c64055c0f9015704fc3cc407397da01ce35f8073833201ce48584e480c32fb4030c26100c32fac030c05b00c30004030cbf700c31e8c030cbe700c30b8c030c00300c30b14030c07300c3213c030c23b00c31804030c05900c30a94030c4c100c31e8c030cbe700c31e94030c5a500c316b4030c93b00c309dc030c11f17dd016e001805b8476016e046805b8002016e5fb805b858a016e039805b8c02016e02c805b854a016e1da805b8982016e030805b8c76016e047805b80b602ae2d680ab927602ae24a80ab966202ae58c80ab8b6e1582047c3e30155016e09d805b97da016e131805b8d7e016e0cd805b90e2016e046805b8002016e5fb805b858a016e039805b8c02016e152805b8006016e11d805b80c2016e31d805b8fa2016e260805b840e016e5f7805b84c2016e5f5805b811e016e423805b909e016e02d80d99646036658c80d9966603660ea80d9859a036621780d9828a03663e080d9912e036606c87b68297072c2be413b800204ee5fb813b858a04ee598800280c3000c030c00100c32fdc030c2c500c304ec030cb3100c104ee000813b97ee04ee162813b9632000a030c15b00c3052c030c77900c31304030cbed00c3098c030c6bf00c3081c030cbef00c30004030cbf700c30b14030c26100c32fac030c00300c3213c030c23b00c30a94030c3b500c304ec030c50100c3149c030c55b00c30244030c64700c301840bacbe702eb15f40bac1c902eb06f40bac38502eb0dc4431409197da024635f809197d60246217809181221c4209dc60102770a9409dc00102772fdc09dc2c50277016409dc4c102772fb409dc26302771afc09dc20702772fbc09dc26102772fac09dc0030277213c09dc3b50277136c09dc93b0277125409dc1d50277158409dc42f02771c4409dc89f0c3904561ef83c680070004001cbf70007016c001c17500072fbc001c3b500072fb4001c26100072fac001c60100071254001c3710007000c08ac7a1022b1e8c08acbe7022b0b8c082c1050659000e26080038002000e5fb8003892a000e046800380b6000e0ba800397de000e3008003858a000e02c8003876a000e5f6800384c2000e1318003822a000e0018bf8822b1afc08acbeb022b1cdc08ac11d022b0a2c08ac779022b10bc08ac19b022b225438840038002000e5fb800386e2000e2608003892a000e02d800382ea000e5f78003858a000e1528003876a000e5f680038d7e000e130800397d6000e3008003800604566658115965204564cb81159346045628681158f0e04563c6811597ce0456322811580c204560ea8115864a045611781158d06045617f8115814204563a881158ea604563cc81158ed604560db860c80071304001c00100072fdc001c05b000705d4001cbef00071804001c2c500070164001c2a500072fb4001c26300071afc001c261000704ec001c42f000706ac001c11500071e1c001c1a900072c9c001c1e70007000c386413b800204ee5fb813b86e204ee260813b892a04ee300813b858a04ee02c813b854a04ee1da813b84c204ee5f5813b8c8e04ee030813b83aa04ee5f3813b864a04ee56e813b845e04ee17f813a80070234001c00100072fdc001c2c50007016c001c60100071254001c23f00071304001c37100071494001cafd000705d4001cbef000701cc001c05900070a94001cbed0007098c001c6bf00070984001cbeb000710bc001c1ab00070454001c7bf000706a4001cacb0007079c001c7c100071c44001c77900071dac001c77300070bbc001c08f00070b34001c617000715a4001c7d100070f7c001c639000704fc001c63f0007000c0f6c8970f6d079e44a81e7913e079e45281e78336079e0f385ac83ab00040eacbf703ab0dc40eac49503ab0ed40eac26103ab2fac0eac60103ab191c0eac06103ab2f9c0eac32703ab0b8c082407380b601ce130807397d601ce000807397ee01ce0f68072836f2fe40dbc1d5036f06dc0f9c46d03e7301c0f9c67503e703e43cc40e18ac203862be80e18386204a046c08d01c30004070c2c517ed0236000808d97ee) (ReplayFast.packedGroup 6 0x7363ba8152839703045f64185916e1ee20a9cbef02a7300c0a9c13f02a7024c0a9c15d0309053628081d0828f08ec0a3c2ad028f21640a3c57d028f070c0a3c1cb01ff20140a340e581ca03fe5c1800481f711fc07dc48b0161039607d80e5800a03965c380e597da039607f80e596ea03965c180e5898203960cc80e581ca05365f6814d804e05365f7814d830605363a0847a80b71dd402dc6bf00b7016c0a6c13d029b1c8c4dc40ff97da03fe07f814d8f420536417814d97d605360a6815397f2054e00281538c0e054e5e881b4829b2fb40a6ca25033103fe00280ff970603ea072c00501cb0734072c0ff01cb2fb4072c5ff01cb2f1c072cb8301cb300c072c56701cb054c072c77501cb1afc072c2d701cb1ea4072c4c101cb21cc072c29f01cb094c072c0e5029b16c40a6c52702990576601815d8bfe0576203815c839b2fbc0a9c2e502a708ec0a9cbed02a700140a9c77502a71afc0a9cb8302a72e1c0a9c7b902a704f40a9c8b70f5103fe0e680ff8b4603fe2ca80ff87e203fe5f680ff85ca03fe11d80ff800a03fe3ba80ff8d7e03fe5c180ff85ae03fe3dc80ff827a03fe3d480ff91ae03fe43980ff97de03fe29680ff81fe054a0ecc8730309075627f864283a714d422341cd85ca073611d81cd978e1b2a0e3c23b0a3906362048c04824b3ec4092cf1f024b2fbc092c725024b1bd4092c1a9024b06ac092c1db024b3994092ce85024b0c54092c373024b0684092cef3024b1b9c092c30d024b1ccc092c127024b0a14092c2ad024b3a3c092c845024b215c092cbf7024b1e94092c79b024b0f6c092c125031b1b7c0c6c4c7031b06340e3c247038f08f40e3c205038f3e5c0e3c1fb038f12ac0e3c92b1f3105b61b5822a80e72fbc039c723051d01a6039806880c301cc030416780e605b2092c0730249016e02d81668287016c0a141b780e60a82091c073024506ce0398678835701cc11641a980e607620cdc05b0c1d066602d898e8317016c169417580b626320b4c05b1359057e02d895282b7016c17b415980b6208a0a8c07304a9051602d84e8827f016c272413d80b61d5a09dc05b02bd04ce02d875a821b016c3aa40a780b61d4203dc657018d01e602d846880bb13e402ec31100bb3a3c02ec803061d00d603c8035806a0872002c00517d901565f68004805b016c016c7a9005b1dfc016c4f7005b20bc013c08b004f1244013c29300cd00160028027800605a2007c05b001f1244007c067001f085c007c751001f12bc007c089001f21d42d2400580b600163ba8005800600163de800591c60016007800587a600161fc8005804e00165ff80058c06001626080058276001635f8005805a0016347800591c200164c38005980600165f780058552001614f80058b6200161f88005895e00164c78005842e001603380058366001602a8004805b1afc016c215005b02ec016c7e5005b2244389402797fe009e3018027801e009e26080278276009e35f80278eea009e013802d800600b63de802d805a0176280805d817601763c4805d97ce017602e807b91ae2fba02ec77500bb0a7c02ec1dd00bb042402ecbf900bb1a3c356402d80b600b6007802d898200b63ba802d804e00b6001802d87a600b6301802d827600b603d802d8a4200b65ff802d8f7a00b61dc802d8d7e00b62b0802d91ae00b6065802d8d1e00b6470802d97de00b6601802d853e00b6154802d8b6200b6099802d895e00b64c7802d80ba00b601680a780ce00160028be680f704ec03dc60300f72ffc03dc02700f71dd403dc00300f71ef403dc4c100f711fc03dc48b00f701ec053c8d717dd01ee14f807b870e01ee058807b892201ee05080fa804f2ffc013c05902d1003e5f5800f801e009e1328bfe801f2fac007c6bf001f1dd4007c07b001f1ea4007c00f004f1c3c013c24317fd003e23b800f804e003e02d800f8772003e00780a78eea029e00180a78f7a029e26080a78276029e35f80a791c2029e07980a79806029e08480a785ee029e0c58bfe80f72fac03dc13b00f71dd403dc02700f71afc03dc10d00f7000c03dc7bd00f7238c03dc4c100f7140403dc13d00f70ee403dc68f00f7238403dc98700f7300c03dcbef00f70a7c03dc5b100f72ffc03dc4af00f701ec053c217014f14dc053413d8eea04f609d813d97d604f6086813d800604f63de813d827a04fe14f813f91ae2fba09ecbff027b17f409ec501027b157c10c413b847604ee17283f88257016c095c711025705ac095c96f025704f43a840b180b602c6058812b870e04ae045812b983a04ae4348750823f074c08fc1c71009042602d81098ea20426033877e81c7016c071c3f101c71004071c75101c715f4071c48301c7038c075410582b2003a001c05b0007000c5ff40f98bfa03e6260852081e70a7c079c18317dd03665f880d98ade03663ba89b6817f159c05fc5eb0b5902ce5f780b3980602ce2b380be815707346014091979602465e88091980602462b38091853e088a046c6030e6d01ce02d8dde80d309a4034c33500d33a0c034c4e700d33bcc034ceef00d31b24034c6e500d31bac034c37300d31b9c034c30d00d31cc4034cee900d31ad4034c0b3049d018618c8061866a01861b980619de201863738061861a018611680619cca018674280618342018677680618d92)) (q (ReplayFast.packedGroup 6 0x5a4049c09501272f9c049c0c30127024c056c19d015b05fc056411d8eea04765f6811d806204765fc811d8d7e04765ff811d800a04761da811d8006047665f811d8f720476471811d97960476072811d827e0476025811d97de047614f811d8ace04760ae811d823a061617d8185894204b605f812d816604b60e18630823b14a408ec1d9042901ae5f7806b853e01ae001806b800a01ae65f806b8f7201ae471806b979601ae072806b8f2201ae05f806b87e201ae059806b83ca01aa068c0d111ed045e05d8117842a045e3f28184820b437407240b1886602c63fe8c02811f03945ff4031811e00c611c803197d600c2047c08f01631314058c0050163181c058c49f17fd023e002808f8c0e023e65f808f97fe023e1f1808f8122023e001808f838a023e5f7808f91ae1ee2025c003009732fc025c8d70f7100ce5f68033853e02c2018c3e3006300c4019c005006700cc025cbd30097185c5ff4033800a00ce019804b97da012e018804b8096023e3ba808f8d7e023e5ff808f892a023e0478105823a041653287088097000c025c4c50097078c025c77d00972f54025cbcd00972ffc025cc030097127c025c299009708ec025c53f17dd00ce3038004806300c4019c60b17fd00c63bc8031898a00c61b88031835e00c65f3803185ea00c60448031869a00c601880338cb200ce082803387a600ce05c8033822e00ce442803381be00ce24680338346080a018cbe700631314018c37100630224018c2f500630d34018c19700632ffc018cbe700630224018c04b00630bd4018c4c500630dc4018c49500630cbc018c31f0063004c018c031006700cc096c491025b03ac096c6c3025b17b4096c0df025b04b41b441af832e06be3bc81af898a06be1b881af88ea06be28081af835e072e5ff81cb92b6072e5f781cb8122072e21381cb86d2072e49381cb889e072e17381cb8476072e0ea81cb8186300a0d7c779035f13140d7c659035f04140d7c3d3035f127c5ff41a381d607ba0cbc3b517fd05e626081798c0616920b8c8991df105361548bee81c70fc4071c3e301c705a45fc405d85660172038cbed00e31afc03840d9861207fa038c60700e31304038c07101b32fbc06cc14d01b30b0420c4071898201c65f680718c0e01c6001807191ae01c60c18071840e01c63dc807181b201c63f2807181c601c60d1807184be2ffa035cbef00d70a7c035cbeb00d7128c035c5ad00d72fe4035c4c900d712d4035c16900d701c4035414d853e06ba08fc567023f17ac25040e38b4a038e2d780e38712038e639847a81b303945ff40a384ca028e00080a381b2028e3ba81f8812b0ab404ac23b012b0a7c04ac0fb012b042404ac0f9012b08d404ac6cd012b136404a40518d7e014200ccbeb00332fb400cc3e300332fe400cc8590033130400cc23b0033249c00ccbf700330b2c00cc005003323fc00cc0e50033043400cc11f00332fbc00cc29f003316b400cc0190147028c071c6bf01c5047e5f6811f97ee047e165811f800a047e47f811f998a047e072811f855a047e260811f8476047e1f8811f80b6047e12f811f8196047e14f811f8b5a0466143857c81972fb4065c86d019708ec065c0730197026c065c63f01971ea4065c4af01971244065c7a50197039c065c21d01972e74118409b8d9e026e209809b877a026e5a3809b8fb6026e3ee809b82e222b2004ccc500132fb4004cbef001321b4004c07300132fe4004cbcb00132f34004c60700132e9c004c24900131dd4004c0c3001308ec004c85700132114004c00901372fdc04dc05b0137097c04dc57301371f4c04dc7db01371f7404dc2070137104c04dc4550137153c2c64019800a00665e6801987c600665fc801997da00665f5801989820066086801980b20066303801981ca00662d680198032026e2e0809b8552026e2dc809b8232026e166809b888e026e5f7809b8ac2026e08f809b97ee026e287809b90da026e165809b8afa026e104809b855a0ae200ccbed003320cc00cc0e50033001400cc6070033043400ccbeb0033130400cc5ad0033016400cc14d0033256c00ccbe70033006404dc085013715f404dc23b01371dd4061408597da02161438085823e1aa200ccbeb0033256c00ccbe70033039400cc00500332fb400ccbcb0033130400cc607003324ec00cc5ad00332f3400cc3df00330f5400cc3a30033158400cc53d003315cc00cc7c300331f1400cc019010b03e4042c23b010b1dd4061401981960066409801981ba006607580198032021622380858a0602162be8085870e021604286a88033026c00cc53b00330bc400cc01902f3151c0bcc26b02f30bcc0bcc28302f30a1c0bc414d81ca0536002814d8c0e0536086814d97da05365e5814d898205362d6814d87c605365fc814d87e2053602c814d97de05363ba80e1818603860b480e1847603865f380e181f6038607080f8821b0fc4086cbed021b1664086c59d021b0534086c1cb021b08ec086c067033102b60ce80ad815a0436601810d97de04361b6810d84a604360cb810d842a043608681cd8d9e1c720e5cbed039705340e5c58f039716740e5c3e30397072c0e6c6bf042905c60b881cd82d616320e5cbed039714a40e5c059039721ec0e5c1cb039b07340edc775018507365f681cd90f6073643981cd97f2) (ReplayFast.packedGroup 6 0x2ffa00fc3f10211001e022800797d6001e11c800797da001e018800797ee001e07b800797f2001e003801f97de007e14f801f84ca003e260800f97d6003e11c800f8512003e3ba800f8d7e003e0cc800f8f3a003e510800f9422177a003c045000f2fac003c239000f03dc003cbf9000f023c003d0dd000f0124003d06b000f001c007cc03001f146c007d0cb001f19bc007c265001f1c94007c6f5001f06a4007c045001f2fac007c239001f125c007c0f9001f000c007cf57001f1304007ce5d001f0014007cee1001f2fb4007c607001f42b4007c031001f3ec4007cbf7001f082c007c04d001f0104007c039001f010c007cdad001f1dd4007c103001f1afc007c0c3001f3a3c007c79d001f04fc007c6dd001f0484007c71f001f1c6c007cd93001f2054007c11b001f1c24007c063001f0b74007c211001f2f9c007c011001f1d14007c09f001f192c007c1ab001f0544007d0a5001f196c007c01f001f067c007ce65001f0174007c703001f02b4007c74b001f0304007cf97001f15cc007c1d7001f003c034cb4500d32e94034c29f00d31614034d05d00d33c7c03440079cba001e39280078dea001e0d480078632001e022800797d6001e11c8007892e001e07b800797f2001e0028007811e001e86e80078006001e7ab80078982001e0248007a0d6001e77080078362001e5f680078c0e001e01880079f62001e5fb8007837e001e11a8007928a001e132800784ba001e6d680078eea001e08180079df2001e35f80078436001e31580078422001e7478007815a001e3ce8007827e001e0608007a196001e0d580078366001e0b380078146001e19a80078da6001e48580078552001e02e80078496001e77880078236001e03180079e3e001e77480078dce001e35b80078c96001e3558007861a001e3728007803e001e0cf80078dd6001e7cb80078ae6001e39980079f52001e0938007974e001a024c00500932fb4024c60700930114024c04d00930104024c03d009300e4024c77d00932f4c024ca5f00932f34024cbff0093300c024c4c1009301e4024cbeb009308e4024c0f70093125c024c1bf0093053c024cbf9009308d4024c439009310f4024c16900932514024c29900931d24024cbe700932fbc024c04900ef21b403bc64b00ef065403bc19f00ef064c03bc52700ed01e6002807997a601e62608079800601e65e68079980601e65ff80798efa01e6303807980f202ce3dc80b391c602ce46b80b397de02ce21380b3853202ce14f80b38ace02ce29380b3884a02ce39380b280f3001403ccbed00f300c403ccbf700f3234403cc04500f32f4c03cc4c100f3000c03ccbcd00f3300c03ccbff00f3299c03cca6500f3297c03cc77d00f3181c03cc23b00f30ab403cc079019f2fe4067c36b019f0f8c067c33f019f12ec067c51d019f0a64067c417019f2fbc067c0cf01ab140406ac47501ab2f9c06ac04701ab022406ac66101ab0c1c06ac07501ab045c09e40cf8982033e1f180cf8532033e5f780cf97fe033e25080cf810a033e4ad80cf8b7e2f9a03cc00500f32fb403cc03100f3130403cc6bf00f10336293814680f32fb403ccbf700f3234403ccbff00f3299c03cca6500f31df403cc079019b04fc066c0cd019f2fbc067c25f019f081c067c7e7019f1f94067c7d3019f1d94067c173019f244419140cd855a033611d80cd884e033601380ba815f2fbc057c05d015f233400340ad9c8a02b672180ad8c5202b60cf8bea81471be4051c1a901473934051c1b701473994051ce8501470a74051c3130585024e3e9820680d706c4035c2b300d70c4c035ceed00d71b24035c34500d713e4035cee900d71ad406a404597fe0116018804597ee01165f68045812601166018045800201160ae80458eea0116022806b800a01ae35f806b8c0e01ae65f806b8f7201ae056806b98ba01ae051806b815e01ae10a806b877201ae028806b81fa01ae347806b80c601aa057cc5d015f028c057c2150ac102b65f680ad8eea02b601880ad97ee02b600080ad808a02b600280ad997e02b63dc80ad8d7e02b65f580ad955602b632b867a808b1dd4022c15d008b00c4022cbf7008b0004022c093008b300c022cbed008b0994022cbeb008b099c022c3d3008b02bc022c859008b2f9c022c607008b1ee4022c047008b1a3c022c8e3008b235c022c983008b0dfc022c0ad008b0034022c0cd008b04b4022c0d7008b033c022415d800a0576049815d9806057629b815d8aaa0576018815d97ee0576000815d97a2057665f815d8eea05763dc815d91c6057646b811c825b2fbc096c29f025b300c096c11d025b149c096c385025b02cc096c4c103d504765f7811d853e0476601811d825a047a056c8d7015b2fbc056c57b015b14a40fe409397960012018c0310127300c049c093015b2f2c00240938062024e601809397fe024e3ba8093812602b617281f08127030c049c23b03e100c65ff80318bde00c65ff803181ca00c608e80318062024e154809397de024e26080938006024e3ba809391ae024e3dc80938476249a018c11d00631304018cbff006300c4049cbf901272fb4049c77501271554049c093015b02b40aec23b124d02b600180ad91ae1ee2049c527012714a4049c50101271304049c00301272fbc049c29f0127159c049c6ad0127))) (q (q (ReplayFast.packedGroup 6 0x14008c02d00230034008cc030023082c008c0310023001c008c4c1002100be5f7802f97da00be436802f830600be039809a802710dc00c401197da00465ff801180a2004600180118186004611d8011811e0046303801197ee004635f80118cae0046008801397de004e14f801381b6004e13280138032004e2d280138a02004e08480138cd2004e50880138a9a004e0aa871280232fb4008c6bf002304fc008cbf70023195c008c85700232114008c4ab00231c6c008c99500230044009c7e70321004609f801197ee00463b480118eca00462a7801192220562006c02d001b0014006c08f001b000c006c007001b2fb4006c031001b2fdc006c011001b2e9c006c0c3001b2ffc006c00d00272fe4009c2cb002700bc009cbef00271afc009c25f002500be260802f853e00be06682a8801b0dac006c3e30019004e049857280230014008cbed002300c4008c00700230114008c01300230dac008cbf900233f8c008c08f00231304008c049002341ac008c20b00230134008c041002300e4008c043002302b4008c02f00230a64008cbef00231c94008c95b00231bd4008c011006706a4019c02500673934019c1b30067059c019c6bf00673b84019c4c10067023c019c29900672fbc019c72500671bd4019c1a900670264019c0030067235c019c7b900670ab4019ce8f00670cd4019cef100673a14019c84500672fdc019c0f1006710cc019d0dd00673d5c019cbed00673ec4019c13f0067081c019c0c100671c54019c7e90067432c019c2750067396c019c03f006701ac019c0711df100be016802f97da00be35f802f805e00ce2af8e5a805f0134017c041005f010c017c039005f0014017cbed005f038c017c011005f0c6c017c1a9005f004c017c437005f1084017c431005f0fc4017c02d005f00c4017cbf7005f001c017c045005f0dac017cbf9005f03c4017cfe3005f10cc017c08f005f4374017c003005f3d5c017c049005f41ac017cee1005f181c017cfb1005f082c017c13f005f07d4017ce8f005f00cc017c501005f432c017c2a9005f00fc017cbff005f097c017cbef005f3c7c017cef9005f1c94017c207005f1c54017c02f007b009401ec7a5007b211401ec27500c100ce2608033830600ce0798033821200ce5f7803385ae00ce2b381d280272ffc009c04500270014009c6070027023c009c03d00272fb4009c0e30027001c009c01300670134019c0410067010c019c03900670044019c3f100670124019d06b006700c4019c20b006702b4019401397da004e35f801280673b84019c31b006706a4019c60700671304019c14f0067396c019c31900673934019ce6500673a14019c31500673bc4019c605006710cc019c08f00674374019c00300673d5c019cbed00671c94019c8d700670684019c02500671ee4019ceed006706cc019c23b00670ab4019c6c900670174019c359006702e4019cee90067122c019c03300ef1ad403bcf1f00ef0d0c03bc6e300ef1bac03bc24b00ef432c03bc03f00ef19bc03bc125032100f65ff803d898200f6047803d853200f65f7803d807a01de11d802e807b011401ec4c1007b001401ec08f007b012401ec607007b00b401ec241007b0d6401ec51d007b16ec01ec55b0b5d00be001802f91ae1ee2006c045001b1304006c005001b023c006c299001b2fbc006c049001b181c006c02d001b0904006c407001b0ffc006c003001b001c006cbff001b256c006c8d7001b2f9c006c7b9001b0224006c0bd001b08ec006c0c9001900b6022802d898200b6002802d811e00b6001802d800e00b6024802d97da00b6303802d806200b65fb802d809a00b6020802d807a00b601c802d8eea00b635f802d8cae00b6384802d97fe00b61dc802d825600b64f3802d93da00b6045802d805600b602d802d82b200b60c5802d97f200b60be802d86d600b609d802d889e00b61a4802d82c200b604e802d867200b6016802f805e01de3a38077842601de5f180778a0201de2a58077839e01de1a3873e805f174c017c1c7018500b6022802d800a00b6303802d97da00b6003802d811e00b63ba802d8d7e00b6018802d97ee00b65ff802d8cae00b6384802d825600b6045802d93ce00b6015802d93da00b60c5802d805a00be001802f807200be020802f809200be0ac802f97f200be1dc802f82fa00be09d802f82c200be19c802f89e200be260802f86d600be1a4802f889e00be04e802f80b600be3ce802f809a00be01e802f808600be601802f998a00be061802f847600be28e802f817200be06f802f89d600be170802f973e00be0bb802f8c5e26e2016c4c1005b000c016c29f005b0a64016c419005b169c016cc03005b025c016c287005b0914061402b8eea00ae5f6802b8d7e00ae384802b825600ae045802b877200ae5ff802b898200ae001802b97de00ae14f802b802600ae601802b818600ae11d802b855a00ae016802b80ce00ae10b802b841a00ae280802b814200ae5fc802b8b5a00ae070802b8312050a009c4c100272fbc009c29f00270454009c00300272fb4009c0bf00270a64009c56700271404009c52700270854009c3f100270f8c009c095002721cc009cbf90027030c0a9400d97ce0036023800d80560036017800d81a200360068013802601de14a81fe80d3061c5f74007800e) (ReplayFast.packedGroup 6 0x2ffc007c053001f1404007c055001f1dd4007c261001f003c023cbf7008f207c023cbcb008f0884023cbd1008f0534601400f97fe003e5f5800f97da003e029800f8c16003e2af800f8d7e003e02a800f8206003e3ba800f84c2003e11c800f8f3a003e36d800f8336003e00780478282011e2608047808e012e5fc804b836a012e048804b84422fba023c08b008f0564023c26f00d1003e029800f97da003e5f5800f8abe003e35f800f8eea003e3ce800f8db6003e0cd800f8116003e081800f8472003e16e800f801e011e5f78047830e1302007cbff001f2fac007c053001f182c007c55f001f1dd4007c2dd001f08e4007cbed001f1afc007c063001f192c007c11b001f1e74007c25d001f1b6c007c19b001f022c007c6d3001f1b5c007cdad001f18ac007c6f9001f06a4007c103001f3a3c007c055001f0984007cf57001f432c007c105001f125c007cee1001f001c007ce5d001f1c94007c86d001f012c007c8d7001f0594007c211001f06d4007c1d7001f2fe4007cfe3001f19cc007c00f008f1304023c39b008f03e4023c29f008f0874023c365008f034c023c07f008f01bc023c3c3008f011c02ecc0300bb1d1402ec4eb00bb13bc02ec1a700bb069402ec1b900bb17441ad40478356011e0b380479df2011e18c80479d0a011e0d080479dda011e3578047853a011e1258047866a011e77880478d6e011e1a180478dd6011e09380479f56011e0d88047868a011e1868047805a011e78f80478866011e02e8047807e011e05780478246011e02381b280bb2e8402ecba700bb1ecc02ec80f1245015e09b80f480a72fac029cbff00a7014c02bcbed00af1afc02bc1d100af015402bc60700af11dc02bc77500af040c02bc23900af130402bc0e500af060c02bc0f300af056c02bcbef00af019c02bc21f00af02a402bc10900af300c02bc13300af1b1402bcbcb00af031c02bc0b500af017c02bc68b0c95014e5ff805384ca2faa028c37500a3020402940458982011614f80458ace011602280518afa01461538051838603fa004c2e50011013620b816c80930a7c024c4cd00931d84024c36b0093180c48c4047831e1612022c4b50295010e0cc8bec80830224020c00500830394020c4cd00830a2c020c29f00830244020c52700830bac020c27f044500f6098803d826a057a012c003004b0a7c012c4c1004b04d4012c139004b0f44012c775004b1afc012c603004b0664012c169004b0024012c067004b120c012c08f004b2f9c012c0bb004b0624012c5ad004b2ffc012c02501c100de3ba8036804f2fb4013c199004f009c0e84039826200e6097803997da00e620987a8800300045ff40378d7e04fa012cbff00030ed4000c02500032fdc000c00117e100ce044803386d600ce0648186806303ac4bf402d8e5e00b6399802d87f63ea2004c00917fd008e0c6802386ca008e202844680132fc4004c23b00130024011cc0300471dd406140098012008e011802d8a6e00b65f8802d805a00c62aa80318eea00c65f88031847600c616b8031818600c63dc803191ae0472011c23b00472fc4011c0310047030c011c7b900470b5c011cbf1004700b4011c68f00470de4011c02300671584019c41f0f21008e5f88023805a008e46b80238d1e008e280802383be008e5f78023853e008e5f68023804600ce0f28033821a169a018c77517e10026004803184722faa004c55b00132fc4004c02d001308ec004c03300130024018c77d00631094018c7910f7100260198009806200265f8800997da00260128009805a00260028009806e00262e08009894200260468009855200261f88008806f00dc01ccbf1007300b401cc23b007311fc01cc11d00731dd401cc8d70f7100de5f880378eea0b5a019c03100672fc4019cbed00670094019c005006700dc019c03300731dd416b4037979a00de287844680672fc4019c23b006700cc01bc7750f7100ce27f81ac80632fc4018c23b00631de4018c0ef0063030c018c7b9006300c4019c4ff035900c60188033847600ce5f880338ef200ce061803381de00ce0168033884600ce019803797de00de14f8037823e00de2b38037839200de29480378aa202aa019cbf1006708ec019c7790067235c3dc4031847600c65f880318ef200c606180318f7200c6077803180ae00c60038031846600c627f8031881e06b2016cbf101c900963ba8050802306445f6400d9f620036770800d8362003678f800d8daa0036186800d97de0036392800d8dea00360d4800d8b8e003619a800d9de2003635b800d8dca0036375800d8e660036726800d804a00360b3800d9d0a00360d0800d9dda0036357800d8dc60036125800d824e0036142800d9f5600360d9800d97da003602e800d9dd20036355800d8dbe0036263800d848e00361aa800d8f4a0642003c775000f0014003c08f000f000c003c607000f0114003c00d000f300c003c0c3000f2ffc003c23b000f0044003cbf9000f001c016cbef005b0a7c01b4007808a001e00280078006001e00680079806001e06180078476001e5ff80078022001e5fc80078976001e19f800787c6001e1b58007855a001e01680078982001e0478007800e00c65f680318c0e00c64ad803197ce00c60238031821600c60bf803180ea00c64bf8031818200c604284a08023)) (q (ReplayFast.packedGroup 6 0x2e003800b853e002e020800b822a002e2be800b81f6002e5fc800b837a002e486800b8a42002e041800b86ea002e012800b82f6002e00c800b801600ce01181fe804b0014012ccbf004b003c012c2ad004b2fb4012c025006700cc01b4019800a006665f80198c0e00660048019898200660248019980600665ff801997da0066018801991fe00661568019853e006607d80198a4200660148019803a00665f380198afa00664868019810600660de8019801e00665e6801988ba00663828019802e00660008019800e0066132801982f6006600c825080932ffc024c02900930074024c005009332fc024c60700930024024c049009b0294026c04d00a72fe4029c08f00a700a4029c01b00a70124029c00500a732fc029c60700a70024029c23500a7014c02ac4c100ab134402ac51d00ab0dd402ac56300ab0ab402acbe700ab011402ac92700ab04a402ac00f00ab23d402ac05500af140402bc52900af15ec02bc18100af179402bc2bf005d015600280558c0e01560048055997e015604780558982015626880558a3a01562b1805597da0156007805580620156493805597ee01561568055805201565f38055808a01565f7805580b6015647a805591fe015640e805584be015621080558196178a029c00500a7181c029c55100a714e4029c81d00a710ac4ab40498052012600e804980360126002804997da012665f8049801e01260008049811e0126260804997ce012630380498012012607f8049900a01262938049831201262b080498856012620d80498a720362019c00500672fb4019c6bf0067003c019c8ff006726e4019c1070f3900c6014803197ce00c60028031997e00c615680318c0e00c60048031806600c60448031806201265f7804880630014018c03300631314018c02900632f9c018c8f500630ab4018cbed0063181c018c009006321b4018c03100a72e04029c3cd00a7060c029c1dd12e100c65ff8031800a00c6014803197ce00c60198031997e00c6262803187e200c615680318c0e00c6004803186d600c63af80318a3a00c605c8031808e00c6250803181ba00c60428030808f0014023ccbf008f181c023c009008f1314023c55b0ebd00ce5ff8033800a00ce65f803397f200ce5128033898200ce5f68033801e00ce0008033944200ce1f88033805200ce5f38033855a00ce47a80338c0e00ce0048033800e00ce493803397ee00ce019804780a6011e5f78047853e011e02280478832011e2d3804781da011e2be80479806011e1c48047837a011e0e480478386011e2ad8047921a011e29080478106011e1468047806e011e35f804780f6011e3d4804782f6011e08980478202011e02383d080a70014029cbf900a72894029c4c100a70fc4029c02900a72f9c029c2ad00a7181c029c00900a7014c02ac29f00ab04642d3405397f2014e029805598060156002805591fe01565f68055996a0156510805582ea015601980558c0e01560048055997e01562608055924e01565fb8055801e01560c180558e86015623d8055816e01560fd8055968e01565cf80558fa601563f380558ffe224a029cbf900a72844029c00500a723fc029ccbf00a7003c029cbed00a7181c029c00900a72894029c4c100a7249c029cbf700a732d4029ca2100a705d4029c13700a726e4029c03300a700a4029cbe700a70ab4029c04500a721b4029c00500a7003c029c8ff00a7240c029c7a900a71d0c029c25f083900ce0028033997e00ce280803397f200ce3038033942200ce47f8033801e00ce5f68033801200ce5128033898200ce493803397ee00ce47a803387e200ce20c8033894200ce1c4803380ae00ce5108033996a00ce5f7803382ea00ce422803390ae00ce0168033882a00ce3a180338a9e00ce31f80338fca00ce3f380338a9a1632016c86d17d900a60028029801e00a6303802988ea00a62808029805200b61f8802d970200b620c802d92b62fba014c05d005341ac014c05500533ec4014cbf700530014014ccbf0053003c014cbff00530414014c8ff00532fb4014c6cd00531304014d0cb005311d4014c501005311c4014c7a300532114014c8570053240c014cf5700530ab4014ce8f00533b84014c1b10053181c014c009005305a4014c1450053029c014cbf90053044c014c0e900532314014c08b005306d4014c4bb0053396c014c065005305c4014c6d500530c34014c05f00532fbc014c85b00530a2c014c187005300a4016cbc7005b2ce4016cef1005b18a4016cc03005b1814016c0b1005b1adc016c269005b00cc016c04d005b19bc016c6e5005b3a0c016c06d005b1bac016c4e7005b0c14016c02d00a73bb4029c31b00a71abc029c1a900a71b8c029ce4d00a7092c029ce6500a7049c029c05300c30a14030c4c700c33e9c030c10f00c326cc030c20100c31c5c335405f92b6003a02ec00500bb003c02ec47500bb140402ec42700bb256c5f74055800a015665f8055898201565ff80558c0e0156004892680a72fbc029cf2100a7216c1d9404b841e039a023cb470f69003e5f5800f80a6003e280800f97fe003e3ba800f84c2003e24b800f8472003e305800f80aa003e0078047a0d6011e15a804797aa011e5e980479806011e26080478736011e07c8047887a011e21c804788a61582007cbeb001f) (ReplayFast.packedGroup 6 0x800380b22ffa000cbf100030014000c0010007235c001c003000f1dd43dc400597da001635f80058eea00165f78005800e00166018005800a002630380098012002e047800b853e002e260800b8552002e0f5800b8a02007a003c001000f030c001400197fe0006002800197da000600080078d7e001e65f8007811e001e26080078062001e007800791fe001e30380078012001e493800797ee001e02d80078cae001e3ce80078056001e0b5870880030014000c90300033d5c000ccbf00030ab4000c08f0003181c000c02900032f9c000c001000f300c003c009000f2ffc003c045000f097c003cef9000f3a3c003c00b000f003c003c629000f2fbc003c55f000f396c003c605000f4374003d0cb000f19bc003c03f000f1304003c927000f10cc003c00d000f41ac003ca67000f2994003c011000f2fbc003c005000f2fb4003c86d000f003c003c8f5000f1e94003c79b000f1f4c003c7e5000f1f9c003c8af000f05cc003c769000f1d94003c1e1000f0814003c1fb000f0c8c003c163007100065ff800184be0006002800197fe00065f68001997e000600780018002001e04780078982001e0188007855a001e47f80078c0e001e0048007800e004e14f801381f6004e13280138a32004e0098015883200562808026800f0054003c005000f181c003c009000f32fc003c08f000f1304003cbff000f249c003c031000f003c003c8f5000f23fc003c2ad000f2fb4003cbef000f21b4003c073000f001c00bcbf9002f00bc00bc0cb002f026c00bc501002f029c00bc165002f128400bc08b002f124400bc04b002f1aa400bc80f0439001e002800797fe001e5e6800797da001e65f8007801e001e0008007811e001e26080078052001e5f38007855a001e30380078012001e0038017867e005e1b580178976005e1f18017811a005e01280178292005e0ab80178036005e6028017808e005e01a80178942005e0bf8582802b001400acbff002b32fc00ac4c1002b00a400acbe7002b0ab400ac607002b002400ac017002b005400cc33f00330dac00cc4bb003311fc00cc023003306ec00cc17f12fd005e00280178982005e014801797ce005e15680178c0e005e0048017853e005e0de857c802b2fe400ac005002b181c00ac009002b32fc00ac08f002b130400acbff002b249c00ac031002b003c00ac8f5002b23fc00ac2ad002b2fb400acbef002b00bc00ac0cb002b21b400ac501002b01cc00ac179002b128400ac09b002b005400bc6a9002f029c00bc1c102dd002e002800b997e002e260800b8062002e014800b97ce002e007800b855a002e5f6800b8c0e002e004800b803a002e22e800b8e0a002e00b800b8092002e601800b979a002e5ff800b924e002e5fb800b801600665f7801980b6006600c8021804a00860168021804200ce07c8033891600ce23f8033837600ce2be8033802a00ce10e80338116010a016c005005b32fc016cbed005b003c016c031005b181c016c009005b1304016c049005b300c016cbff005b249c016cbf7005b002c016cbef005b016c016c001005b2f34016c019005b001c016c029005b1174016cbe7005b1c14016c017005b00b4019c365006705ec019c2510067157c009402d803200b6002802d97da00b665f802d801e00b6018802d8c0e00b6004802d898200b6024802d980600b65ff802d924e00b65fb802d801600b65f7802d80b600b65e6802d805200b622e802d97ce00b6382802d802e00b600e802d800200b6003802d8a3200b628e802d888e00b6011802d891600b6269817a804b0dac0624019800a00665f68019997e0066007801980620066303801980120066260801980920066601801997fe0066493801997ee0066005801997de006602d8019979a0066014801988ba00665f380198e0a006600b8019803a00660008019800e006600d8019803200961b58025811a0096011817a8033006c00cc005003332fc00cc0310033181c00cc0090033130400ccbff003300a400cc45d00332f9c00cc7050033005c00cc01d00330ab400cc019004b0084012c0f9004b122c012c47f004b06ec012c57d004b0054012c21d004b022c021402180460086027802180760086002802189820086014802197ce008615680218c0e00860048021800e008626e802189fa008626a802180fa00861a9802181d6008610e80218a4e0086010841a80470014011ccbf00471304011c60700470024011c51900471474011c4d51009006e002801b997e006e260801b8c0e006e004801b86ca006e043851c8033001400ccbed003332fc00cc00f003300c400cc6070033002400cc08f0033130400cc0490033300c00ccbff0033249c00ccbf70033002c00ccbef0033016c00ccbcd003300a400cc45d00332f9c00cc7050033005c00cc01b0033000400cc8f5003323fc00cc007003305ec00cc05100330c8400cc023003307fc00cc225003314a400cc3df0033128400cc38900331afc00cc111003300f400cc25f003300b40f4400b800a002e303800b8012002e65f800b811e002e260800b8092002e601800b97fe002e493800b97ee002e5e6800b8052002e22e800b97ce002e382800b802e002e00e800b8036002e5f6800b801e002e000800b8062002e47f800b855a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000000000118000002200000020020002000000000210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000000000118000002200000020020002000000000210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000000000118000002200000020020002000000000210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 97, 113, 125, 153, 157, 183, 184, 188, 248] 0x100000000000000118000002200000020020002000000000210200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)

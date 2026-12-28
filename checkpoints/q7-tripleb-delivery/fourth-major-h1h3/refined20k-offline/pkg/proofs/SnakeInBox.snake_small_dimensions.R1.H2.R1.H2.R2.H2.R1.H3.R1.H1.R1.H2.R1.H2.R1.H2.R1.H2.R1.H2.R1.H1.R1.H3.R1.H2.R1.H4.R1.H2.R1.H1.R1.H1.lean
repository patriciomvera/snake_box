import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc5588f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e891) (leaf 0x139842))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x11b806)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e6354698c3)) (.fork (leaf 0x12622c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xc758730c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3646a855)) (.fork (leaf 0x15623c45883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xcf597242)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2fc588af) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c63897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e635c69853)) (.fork (leaf 0x19224444809) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239462865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ae2644b893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0xcb58f240)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x13625c49883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xc3d802fe)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d459893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1c22844f899) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45a899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd2d9e33a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1762744d88b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16629451883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb956b236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c69893)) (.fork (leaf 0x18624c41803) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822c4578ad) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da394668c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6989b)) (.fork (leaf 0x16a2744a815) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x120890)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233464851)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x17a2844e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x340580a012223846010) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d452825) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11e88c)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x129822))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de39c71867)) (.fork (leaf 0x1822844f89d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xb155b2b4)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1722644b889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a899) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd159b244)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e434859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11d80a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c457831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45b899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc568ab) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xcd593242)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043e841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x17a2844e895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x16a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11f88e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744680d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c48821) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xb5563234)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce19431823) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2ec5589b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd4da2246)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc5582f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1762744d893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e821) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb8569236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18622c41803) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf61d439853) (leaf 0xc8589310)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2d452895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10c16d) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0x15626c45883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14227c4e899) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45b839) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122894)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43b869) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x12223c46889) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d459895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c69893)) (.fork (leaf 0x19226444809) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc54831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea39452865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x121812)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x13a26c4681d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45689d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xc4d82302)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44888d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb4561234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e638c59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x123896)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xba56d236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x13224444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13e2644b893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xca58d240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639471863)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4e821) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb255d2b8)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422644a889) (leaf 0x131832))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2b45588d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd1d9c336)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224446889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10d1fb)) (.fork (leaf 0x1622bc48831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xce595242)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x20220438861) (leaf 0x12781e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744681d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c69897)) (.fork (leaf 0x19a2b44680d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4e01c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xb6565234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd5da4246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2444788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x5a034)) (.fork (leaf 0x1762dc598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb7d68236)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1e635469893)) (.fork (leaf 0x14622c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2744c895) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16228448889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128649276))) (.fork (.fork (leaf 0x10a16d) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235462855)) (.fork (leaf 0x19623c45883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b45582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x122814)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c698c3)) (.fork (leaf 0x15226444809) (leaf 0x128820))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea39462865)) (.fork (leaf 0x13e26c4b81f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e27c4c897) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xcbd9031e)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17a2744d88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45a89d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a625c49883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744888d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x14227c4c821) (leaf 0x138840))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11a804)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d44c839) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x140850))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x123816)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62744d88b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15e27c4788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c629451883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb9d6c236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc56891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca38c52865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc9d8c240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744d81d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0x12e25449883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15222414809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1622b448831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644b889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x20230440841)) (.fork (leaf 0x1822e45a839) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd1d9c244)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2e45a895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11d88a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x109145) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1e22c457891) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45b839) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15e2b45588b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xcdd94242)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043c841) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239471865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16a2744a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc59897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xc658523e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2744680d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xb5d64234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2744d893) (leaf 0x107607262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xd55a3246)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1b62744d893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4888f) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6604c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14e29451883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb8d6a236)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc568a9) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba354668c5)) (.fork (leaf 0x10e1bd) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x120810)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16a2b452825) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11e80c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1822c456891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d239c71867)) (.fork (leaf 0x14227c4e891) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd0d9a244)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b859) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14224447889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2cc52895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbdd742e6)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x121892)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2d45689d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f80e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12a824))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f891) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b22e44c889) (leaf 0x106605262))) (.fork (.fork (leaf 0xce19431843) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd45a1246)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d81b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x15224444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc56831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4d897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x16e2644b893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778ed)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0xcad8e240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17a2744d895) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1a625449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc357f2fc)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f899) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb2d5e2ba)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1722644a889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xde19c27847)) (.fork (leaf 0x1722d454839) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45688d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd259d338)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2ac5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13623c45883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c457831) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc54839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xced96242)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0x20220438841) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13e2444788b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x4f01e)) (.fork (leaf 0x16a2cc51833) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744c821) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xb6d66234)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x132834))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec5983b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc558a7) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c06485f084e323b4130426f8aae2c7c2ac425d84ba29f2136c5070a8909ae2128a8484d3240444e4267950a06a40f842618a02242c46d40e7936226e454582fb070902f605e80e702b1097e40a8817153909762a28b1f0a85096605f815884ab2a042f98b350be109363d1880484970ca4576832a823304640ac424782460562122c80716a220120fac1f51509085610a8a8883e307c454242438f121fc2120c159046e1e74406407380e6132c544423f912a043c44d41fb83f62b9c0fa423d913a2d3c44d423b8e621ce454e423990122d3440642379032204c0ac4235950a10940d7815103e108ce543847510321fd2118c54914f908b647e8903153908ae452822a842b0854437822b91520562114c54d14f9089e206840f0d89087651083ec842f20cc41b814e842b2a24435811910dd08461fe86a8841b0a9c152814684173ce47a441a7834e36320f7c1a71b1507b60d38d8883d7069c6c341e9834e36120bec17d1941079e0be8c9e83c705f464e41e182fa326a0efc17d1931061e0c38c9283bb061c64841db830e323a0ecc1871919075e0c38c8a8317062c63a41d5831631ca0e9c18b18e107460c58c6e839f062c63641cd801631920e5c19d1819071e0ce8c0a838b067460441c3833a301a0e0c18917d506460c88bda837f06445ec4195832a2f320d1c195179506165de81a3030a2eba0dec1a3175506ee53a8254821729d408541b991b22d5446e41b78b6619020dac6470b3e17e20d6ca8b0f22261c4ae41ab8f22261c3e140cb819629fa0d3cd810002360a0cfcc770b4e31e2037c06f00d1065e5f18be5031f1324541418b98d205846354187990e16fc644418198ee2b3c63c417f9946329409fc13f0bba2a020becc9502d2325a04dc09b150902ee62a8c53184e2b2461440b5987a02d461f400b8016313c61e8c3f02f6002c0cc819d189e02ec5fe8c0d183e002c0ce8189189e02ec6288c35186e309c6148c1b1816069c5fd417b98222b1c60940bb987e30f45f98abd17e9002e0d580bb033a303c0cc8c01032e2fc40c88be102fe05f40c08187031605ec0058f471e8a2dc2005c00b16fd05ee0bd8b8c8317062c5cb4187830e2e920c0c181176905f60be8bc482ff063c5e940bb833a06640c48191032a308c6128c11182630345fe8bff17e62fd45f68bdb179a02ec0c2817f175a2ebc5d48b9d00e22e6a05dcbbd176e2ee405d819e835706740cc8189187230ec6138c29034a307c6068bff034f2fac5f18ab917c906966148c2718222b0c60941a383462e640ad8b9a834705fc5ce419f8aa229fa0cecc0302c630120ccc189032e2fba0c4c199033a06240c2817f177e2f045dc8bad175e2ea45ce806d173506760ca8bce833306445ee4197832e06540c78bd0832f06445ef4195978e000c5e4419197aa05745eb418f82fa06245e1417d830205f45d94181830e06045d141878316061c5ca418b8316063c7a28f4316dd063e0058b7c831705ec5c5418982fa06145d8417d830205f45d04181830e06045c94187830e06247a18f4116d906260058b7a830f05ec5c4418582fa05fc5cf417d830205f45c84181830206147a08f3f16d506160058b78830305ec5c3417f82fa2e3c0bf81811e7a3cec5b3418180162dd20bfc17b170505f60be817f1e7e3cf45b4417f80162dda0becb8502f729e45c0400b94ea2dca004c0091612002a0bbc009160e002a0bac009160a002a0b8c0091606002a0b5c00915ee002a003c00915d6002a002c005155a001a0b4c0051556001a0b1c0051552001a001c005154e001a000c001154a000a0b0c0011546000a0aec0011542000a0adc001153e000a0acca7b14ee2a620abca7914ea2a5a0a7ca7714f62a520a3ca7514f22a4a0a1c00b14e60022099c00b14e20022097c00b14de0022096c00b14d60022095ca67001504a6531800a824f290c00541259232002a091c7c1000d04863df8006823f1ef4003411b8f76001a08cc7b9000d04563db800682231ed4003410f8f66001a082c7b1000d03ee3d7800681f31de400140f78ee6000a077c76f001503b63b6800a81d3174c00340e78b96001a06ec5c7000d034e2e280068193170c00340c78b82001a062c5910005030e2c780028183163400140bf89ea001a05ec4f3000d02e62788006816f13bc00340b389da001a057c4eb000d02ae27380068153139400340a7894e001a04fc4a5000d021e2518006810b12840034083893a001a040c49b000d01fe24c800680fb125c003407b892a001a03bc465000501d6230800280e3116c001406d88b2000a035c00708ae0012033c00708aa0012032c00708a60012031c00708a2001202fc007089e001202ec007089a001202dc003088a000202cc0030886000202bc0030882000202ac009087e002a029c009087a002a028c0090876002a025c0090872002a024c009086e002a022c4310011010e20a800880830efc004403d84ea001201cc273000900de1368004806b09ac002403184860002017c231001100b60968004805704ac002402982520012013c1270009009609180048047019c000402180ca000200fc05b000900760028021000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1ac458c86ae87d32a441f78ae707d1092e1258a8a87db0fb454843e587ca2a42223c3ef15210cfe19f8a8c888b1ab454144438d562a0a220c6b1150510fe2fd8a8085930b24544443d80021e1221dc977151910e64bf8a8c886f25e4546417582ea291a21ac975151910ce4be8a8c885f05dc21744318a8a29f2216c54314f9109e2a38a7c8847058c27c442190e22a2220fc86d151109260008248883721bc5444419800612a220bc7f9150d10563fb8a86864b0c9454542f182c203f20b5c16b05e10b3e1678a88882705a42ea406982ba01a2052c0a514f902b60568a7c8067056c019432d865a2a2a194c32915150c9e1938a8a86830d04546434986922a321a3c34715190d161a28a8c80c3000c030417982f22a021c5c38b151d0e161c28a8e882305842c9438d871a2a3a207c95d1515102e4af8a8a880f17dc54044058be22a021fec5f915010fee2f98a8087e7258454543f18fe22a1a1f5c7f5150d0f9e3548a8287c7255c54543e187ce2a421efc1f7150907e60fc8a8483f707ec54243dd8aba29fa1edc15d09690f362ab8a7e83a7156453f4195950219344d685f6807f00fc543847d150105ee0e9817b18ba317c62a8c5301760f340bd8c5d0176314c62a8c5f0ada29fc61f8c43185a0654608809b18250f3653e80db14fe30f46218c2d032a0716608851f182505ee1e681c5187e30f40bd81c5187a0f741e683db032a30bc60a81c30706065c0df81a3076606f45d38ab117510f760e28c3d079a29f46148c2d07b606520bdcc27185a05ec0ca43db9822023c60942d59c8a0b54723417382e62a021ecc27904f6051a1ebc8d716a623721e9ccd70c9e336217fc2ff028d03360668a7e87a3056c3e4848f08cd06de32381b687670ecc5dd41c5838a311a1acc3591e190f3e1ac8f0a879b07146244197832e2f9a1c1c38317ed0f2e54184c5078d0f263f98a86878f2a0c36886ac878b34a436a8d2a87872a3c1cb81f305e60e2a1e0ca830d9e167c35843bf9c8a22ac72343bb8fa623621dcc65d0342056400281568763359c0e08d6486db34dc6948ae91a5508966f9881b1be907ce4e383b11519073611b836d02b1071e23787f083832a14112876514fd0696542820305810676542820303e606660d881af028d062e26f855683132a1c041809f0fdd061e16d88ab151106060ad846682fb2a0c3588b2d0d5902d62ce86a8816316d436786c2813b20f441c814e801706041dc817d030e0644642818b038e07040058189033206746328c5318ce30440d280b11826304462a8c5317c62f9404e852714f902c65f58bff016a304c6088c5518a62fcc5fa80b10a9e29fa05acc0d17f6302c6108c35016a312a0e0c1c11836073405d8c30838f073405d81c7186a31340058c66877305fc6574181998633041dc8cb1030232ca1dcc191190207740f381d582fe32b20c8c1d5077207146268191038e30da1dccc63038a311c61e8c3f18c231545658c52838b06446198c31034a06560c28c16832306140e08c1c830b07141dc83bb032206541d981848777065c5f443b987062fe21d9cbb709262ee2003cd73000e35d21cfcdad000a36ba1cecdbb0fa636f21cdce7b120e39e21ccca8707322a2c76f89b31db90e6676e83191dbd0d665488f0906b23c1a0e5cf2902ee3caa004cf3100123cca0e3c1c11842072c1c1819917f907060e38399032e07021ccc38317f5065e5f18a8317ca065c0398a7c82ff05fc54243899b3e1eb46d043878b4a1aa21c1cbf309c62fd21c0cc5318aa0dfe2c1857f02b10df66f68e011c0637cc6fa8de715e6377a1bdca870f9a23b423687f086f32a1c23b88ed04ed0dde23885fa86eb16cc31f43739516044407d895686db1e3c3fc436b950e1fcc3fc847501f605621b4c35907dd0d9e36886cf046d0d863578a8286bf206c543435d90d22a221adc6a715050d661fd834d15150d5e1f58a9086a317d4540434f827e2a121a6ca1f15050d2e2b3815886871eac44f43398a9629f2094c327024b0d441a98156812704940778129153902460488093028d0cde18a8313028d0cc61c9839b15350cae4358a88864325645454247913e091c44a431f9d82262c761431987322a3a083c10704950be6547838b15e20e12177ca85043e04c40fd42eb87920f140f842dd86922b441a142d98f96053a16ac8bb116a0562169ccdd19e5033e0678a7e85a32a3c18383ad05790b364398a88848b1eac4e28244852f0bd414b42cb951e0c1c1d782bc858f227c58e889c85872a0432385d70b2a17da160c1f315090afe547838315f20e1a145ca8f075a0a2a15ec383151d05c677881711de50aee57181f2848f02bc12342b985f60fba15bc7c711bd0ace7608ec3132e26640ac40d181a229fa157c1590f1e21ca073c0e7151d0a8e70b8e2c85433a140b58e8685333c4c14c429f8f262a2a14ecaf507d90a6e17d83e684eb09d478e429984ea3c6a14bc3f907dd0a564bd8a8c851b2a1c08d81210fdd0a2654380fb020a1fba0d9c1b3051a2a0a129c25305110a3636786c885170bcc1c142898f2e2a2a143c0b9050e0562139c273150106ee5438aed15161e5c0dd4287950e046408f87ee823302e408c42819502191c2ca85fa84ff3b041aa8ec284fb203c58a880c84ef2a1c3f88b510fdd09d678b81751e3109be1378a7e84e7)) (q (ReplayFast.packedGroup 6 0xeb41c6408384ca092203dc08300f6074a2afc79d113e047c40745598ab208ac44d455d8436099a2adc23702b21e744074559963a135c29a45578f220faa2aacea70aa73ae47644187830e055a2a8c4cf073609d423381d50532079a2a6c54d1509153e040809f03a5153610182ee8a9706a42968b1d0365152636881588a8f175c2ed814e8a8b342468e42ff85fe2a3a2a1c3c9168e0faa284ca8f075e14222a0c123113914ee248824484b329fc26f889b047e09641ee4539898a21d229bc6d109ae1b12298ca7f121e14c229ac22b02b21e7444f453194fe137c24883cc89f729f45438473079213ec04f8b17067114be54281f115aa0f7a296c5b10d9e1b1a293c0e901ba1b1a292ca810b3e1b3c1f745238f260abe1f88085082d0856544821504561314157452188e6159c19c451d845605643c784208a372a3c09e8a8f072e0be228bca7f0aca13541ee451395121e4c50e832a89ff13fc547450f950e11dc4d883f08a1b29f447a847714fa131c39b84308a132a3c0a582bc8a0b2a14100821303f513fe0a583b7057906ce2d881b289fb16f426f8a3f0d7d0d36510834d151113ee04f8085084d02de1f380b706c113e62d189a907c503d60f983ad100903ce07a80f3153513de26985650ac513d6237818089e72a2425f8a1d09cb2a243c984e48817056411b879f101d046e205811b064113c61b3823709df168c22144ed924624940a744eb8f1610f20e6c1cd150d112e3c4844a8803261c4c48158831f063c53e42ff870a2b6c1c642fd85fa0bfa14bc29715210c3e188830f028d0b7616e8a8c869b0d342008a8a85cf0b9c47b8a8889d31e8c21e44e78f2a2a1a272ca8911ce0caa270cea11d6d136e7508eb283d73a5473881ea89a3392c72e447d871238ea231ce211c7511867108e3488bf37e4707445d800e378a22dcdcf1bc50e766e78de883d307a41ce44599a5e351222bcd2f1a9511560ef8d1888a7341468c44519a0a347a0ebc1d719e505fe0bf8cce889f32dc66743b982fe33221d8ccb719910e7e1cc84631cbd0e661cc84611c990e661c4845f1c6d0e261c4845d1c450e260ec845b1c2107660df83b11bf506fe003839f1bc9001e1c481bf03b2001c6cb4389871237420dfc359037e11646ae435986b2115c6a3435985da115469842ed83be114c68d41df83be114468341df83ae113c67a41d782ba077c66f415d82fe075c665406f82ba0044106806e82ff073c0bf8cb884b719540cd83b882ef1ce40bb88f3136e286c532422f94be1d1a086c22f0219082e176825a830b061423e41a3830a310c0d1839918b5073e0c281cf041631120b8c17106b11196232835888d305c423444cf88ca11a2266cebf1d9d132e75e8ece89933afc76644b99d7a3b3225bce9b1d5912d674d8eaa896739a40f744b19c863962257ce411cb112b67218e568957390472b44a99c2e38ba253ce191c5912966f78e04894737c470244a19bde381a24fcdf11c0d12760f18dda834f35440d3449b9aa6069a24ccd271a75125e6928d3a892b349c69e448399f63442005c00b19d511fe0058ce888fb310c0e7418588fa061460c447d982a30ba004cf210011079e78f800883bb3c8479241d59e3e3c920bdc17b19a506f60bd8cd0801705ec0058cd4832306f465d417b88fa07540f381dd02f60644641447d837a32fa23cc1bd19790026791800884eb3c5413a43599e0a0d62234cf0306b10f3e78083ce88cf3bfc1e741719db605c2232ced902e10ece76b83b287373b541d943839da60e0a0f7ce7703dd07b673a81ec854339cc150839b1cfd0a861508e8a88c73924230ce3308bf387c22ece0d08b737dc1d8cde1073f0e246e641e39b3a078a0f0cd9b03c1076e6cc81da873b36540ec4389800e0e741cf8d930712368a1cfc39f1b610e761ce8dbe834f358c0d341d19ac207420e1cd5f038507a66ad81be800f11640f480071ab20ec46b44007800e35da22ccd4308af34b422acd1708a7340c228ccf1089f336c0efccc703af05fc65a41cf98b2068a0bfc39902fe077c0eb8c7b18ae073a0bfc17f194d0e66620820b982a30aa0cbcba9032d072e5d381968013082c00481cb1e5d00260048f368417082c1cc81cb1e590e660048f3482e305c477783991dc905c60b88ef887670ecc77683991dc50ece0b88ef687070e0c77583991dc10e0e0b88ef483df07bc1cd8e8283df0a8474741ed83da0e6c74041ed85423a320f5c1eb073639f20f5c2a11d11078e0f181eb071236aa0f5c39f1b71078e1ce8dc683c307840f183891b51078e1cf8db683c30e746e241db83b607841c48da683c30e7c6da41db873a370a0ecc1d903b60e246d241db873e36ca0ecc39d1b81069e0d381d9076235c20ecc0071afd07460f781d1076235ba0e8c0071af9070e0f681c3076235b20e1c0071af506fe0f581bf076235aa0dfc0071af106f60de81e302f631fc0ed41bd82fe32aa0d1c1a303c207640e88c7c834705fc654419783860e0c0cb81bf034606f41d9430d8b522a0a180c30d151a0c044938a8a889b3b9c0f98ee8889700043e787a50f090dde542813d03490dd6323837486a72a04325837685732a441fc82b8820f2a2c1a9810681fb05840a2811d01f906ce0d481b2836b06d454041ab800a06aa224c8d9164a23820fbca8505822b640fb43ef9506) (q (ReplayFast.packedGroup 6 0x2a3232cc15d03ae0b4c0c68cc4803b00741df8a888caf29fc0668ab501a1194e727855f89ce398415040eb933e3b0a06fc64b0abd007672282e11c8d006e00e801b18aa314c07580df14fa15b453f456b9c7a15ac0f6465184fe0acc546435f9be60d7c6fa464f844a2a1a322cdf315e637d2268c4d103d50b663e682d8899b242c2488808885310a454243db8d8a2cbc361434d869a2a0a047c08f0a22304c05d8c3f187a15b40468c27039d023e53e8c29011e304c266413b8a0e12ec33883da826f04dc09d81468c872cec1ad46419a2a0f1431dcd1d1a65182654084770c1118e653e8c290999155612985548c6f3b241cd4631921629fa275c51109d518b64738a868c57238459188d687832a0c39b83c0830b2a0c36781848c4f01f42cd82588ba72114424814e87b7212426e83da8b530e542e9436d9a720db468a8d1c814f0f2408a80a702b1169e0fc8ac103e111ae24785db08d606020d1c1a30b5205621e8c5db07a11626694861b1a55042608485a715010226044808b028d0dbe1aa836f151a055c4cb85888c4b094c753433f951a0ebc19f4347951a0ebc1a3436386c6262c546461f89c62252308c073015910de480889482930524543418f951a10e4598843680e701cc0c745d18bee000c0ab45898006056221ec7a708791596480824489d723b446c43438f9613aa186c901068504e60e086c68227044c09c82f0821304241868a8a811f023c28f8a7e8343377c6fe8dff044a372c22d411f882e0abc08f81588337335c66c819b0342055a1a5c5650695035e06b80d91535154608982f085372a441fc829a899b02ec0e785411879072e26681cb0ba1133654581cb1d76133430885508967072c2c4446583961542226c1cb08c90b9e17384b283d7113417381ea8707072c1c142a185ce0a8223cc19f08f107a62c281e8800f067c2c28197000e37a20edc58503b507862c281e0893b161424e41bd833e06f20c8c19f032105fe0cb819f02fd05ee0cf817a8713065c2c2819f071238d20dfc19f0b0a065c0df445d832e067c2c2845c88ab067c0cb845485db067c0cb82ec83b3065c0cf858503b2383a1dcc197033e0ee21acc19f032e0d620ebc19f032e075a0aec19f032e05720e7c19f032e073a05dc19f032e02ea0efc19f032e077c68f44838016120a23ec19f0b0a065c23e44cf8396133a0b8c1cb02e111a60e584688767072c1d9439b83960e6a25bc44d096d12d622684b483db0b9c0f641ef85ce39ac0f744e7889a3a5a129c44d1d3105262738253151105160a28149028d18760a88153028d186e37986ef02b1107e368817c8837107c5a3841a80e701cc541456d98aa15b46294619950a052c10c81f88c2f22a4055889a8c233b24765831f1d623ad2306ca8108d6182639b83fa8c0f3b042fb8ec28c0b065c0cf815d07a60b4a2f1c8e90a1623622e4cde71b92374a2c3c6c116761afa28ec675150511fe4c583651519002e0cf847f0b0e331423d851d0015161e0de800a88f70634658444d951e3a441808e92833f31dc2268c7718f211ec0cf8a8288f70424540444d95160c3463c41cb889a2a3a0cbca87032e172453e847b039516162c28a890b0e2a1a173ce6f1cda178c1738a868bc7178c53e451d832205ea28ac51d1511136628a84d907b51806542808d043e163a1c7c13d075a0e3a27ac519091613d22ffc3d3196517f61d6833e8bf708242e583e68bf3041408f889c8bef26a44d3815881532a0c368818501521b122b3c2e305ca2a6a2a6ca85011a153227cc4f91515150662a80db18a5074e5458a870f22105c09083e2810f145428c814e809b047c08288968077013401d803280ff01fc04381d280fb0f7403e83cc822304442a0452194fa159c2398521162e109a290c52114f917d62f88b1709dd17ce53f856509a60f7212eca7d0e6e11dc12e44ef95061b3c27745f195061b3c2d183608bdb26cc18c45eb950226c42d2825486330c6454545e98e661cf412f45e5849e179208ac3c9022a0fc22f3c13b1501179613182488bc723ec5434085813e0214216426f94fe137c13745e18c8e16cc31d45df950a080c09e81f48bbb2a3c09e83970709155e54382370aae05622bfca87046e15fa2ecca87046e05643c884168afb15f420b4591950e20642c845d59502191c2cf81b5161e10fa2e9c3911535158654282190ac1157e3238158815f22542af889f015e05622e8cebb099a15442e7cec91d9609fc7578eb48b9b3ad476241a39a521b7c69541859506110c59484448177061405d81a28b97080c0788a828b93072c01f81968b8f374c6f345c599ae199466c45c39d8226a4761418d99ae063466c44d59152135444d45c19d463ad212bca8909ce29d412b45b999ae197466c45af9a0234222d5c21f03e916a669486e31a55166e36280d30d7d165616680b90655164e4048b4b1015164654384751372150a2c7ca85040604c40fa458d9c3a38922c5ccd70caa33622c4ca8d1d6209fc25c8eb91d9215422c3cd8f04a63642173ce6d05ce39ba2c2cd8f09ce36422c0c89f015e2252100c20704022a6a2b8c6cd0ae115fe0ac81cd0f1e15f658784148af7168c4c483e281e3169454040eb98aa314c07580f102ad15c63698a9c8adf38f472940a7814e0204321456b9ca639922b4ca85043e15860a581f084cb) (ReplayFast.packedGroup 6 0x2a0c50e86df8b4a190a238ca810c9611c41a846dd8a0213c453f46b1998a1ac236dc90b11bd02d650e80b48db3083c0be46b187721ac2274c78d09d1076626381d88d630b4c2ff809a8a2f145c0ac46558caa19740ac445d88ba117a357c50b08da10c2343c80b1626203a33aca1d0bc90cbe7138e38843b0d3410e832f065919664cb81588b0b20740ac44b79062240446f44b38f56243c26f8a3f0ab9119e2338298894f23a441883e78a020e6648288de83d720c4482867483c70f9c35884a683971ac41cf81cb09661a1a04dc6af013619620cfc3e701361abc0f1419787ce026c35784b703d616140cb819f07323972302c6af0136181236bc6b109651196358846488bf0f9c22f40078d5e026c25b800689530f9c25442a387ce0a8a0bfc09b02fd0e261f3809b0d5e12dc1c4445d81361abc22e445581361abc22a42ed81361abc17643b981360ee21acc09b0d5e0d620ebc09b0d5e075a0aec09b02b902ee04d80ba85a71abc16941df8d5e026c0ef44838d5e120a005c6af001633ec689447d87ce1abc04d84b708f909d6358827485331ac414c46cd87ce384a35fc6af19f11af63578cf68a270f9c70a41d991ea144a0bec17d03b1111e196832f088d1ae6548844715ca0f8233dca8d0b66262421945498d9e15220ecc44507de0d3433d41bf8d5e0f9c04d81bf08be1acc0ec436386c6058c2fb46b79a6a340422946b5951e0f64145445788ae070a359c6451bbd1ac67878a411e210f9e704884b1c1508a6691836c817b2a0c4098819046e130405e8231161a08a205ec3e7017a1112357cced0a3a33ba356c6251d711aae3e787d1029d116622c81e888d72a1410d86610a5d063e28588ed0f9a236a090c50b0fa211aa082c1050242063a0fec21b027a080c046842503f9043e0878123031d18e604d8a7f187e15040ae456d91322d6c44b41cf813629fc61e856d02b9071604d81cf0c71026e6088c13038a026c53f46a992162042353c4e71bd50d7654488f5098e0d72352c3f905f60a6c57284468d47212c14d41cf839e02ec2b68c3e8d432a3c17d84250a351a7e542851d0cd90fee3e683fa8d3b232c46a83cc861f083c0fc40fd861e03f2219c295169e10ca34dc475080d13f63af84fc8d33070c6998d488d2f040c19241c3896e070a0f1c4b703c507a625b81e883a312dc0e8449b896e126a0d3c4b7034d06fe25b81be88bb12dc22e41d9896e0762349ca8b07f20bd419646918f8e2a1a30cca85084a1862347ca870d060e5c08a84771501155653e88f508ee10c2253cdd31bda0df424f8e15094e38a42558e3d05ce394c25c86630aaa11922d7cd3706da0f142d7468d95060d9c1f7413983ea0aec09c468b950e08dc0e6847504ad0d8e1b1847f02ad0c061808a8e86071224181461b8c362a0a30cca850c322b042b0466b99ae19ac66c46899be6208c6fa46879d3a3a8a24ac47f092914c6298875f14fd1a163e8848f10091a0e2f68a868d032a3421a8b61087519f6482867c86df3b04761899906dd19fe547808915ae0b4233ec087029e1f3446f43fd887e2c3c1fe467b864a04260848a828a2b018c03385148c9b239c15b463d8912192c31e422d8c92193411645d1800a056224ac3630ba108f6115849509ae08f233cc20903f117f62fe8a8c856f240415b46698b3e1b3c32384128beb023453e45e78b76104225bcd57041e35520bdc4b702f6172c666417b82f633922e5ccd719b22b84662436f9d820dbc7614573951616943c9826587c62d8419041418ae615e40ac403d89be01f201bc035006e0b3a01cc03d00720b3a044c30704c900ee0a0803a80df0224037455d912a2d5c44b45258332051c178418d9966113c5408ce119c6063466283b085772a1415d81f489e3157454244b58382086436244999502191c2d083fc892b08ac0ac87a1113d09be53f890f04dd07e654282c1158a07e21f4c499092a34a46958d2115d23452194c14707f20fa2059c427016610c20bcca7f187a071405d41738a4a2a0a00fca8b065205e40b9801f0249094e2788a8283df07bc12941db83de12d20e1c1c303b506f60de8ce4896f05ec673425384a612da1cfc2531d510a861508e4b1cc5078e0f58585032e067c1cf41e183c216140f18ddc8a9707846ec44e783c2375a150c2a109cd07b673381ec8a07026c2818a7e8a3f026c28f8a7e841f152c541873f041e29f22a5ca810e762a0a27ac51d0a95044e47a866881ff03fc08943fb8bb613d201dc08b0075082610182090b960fea2f2c5f515050bde17b85e48b4f2a1439f87370bce07d2225c839089501be006806e87a311bc1e8436f86e20dba2a1c5a71509106e20d8a8884af150c543413f8a3a04fc0f841bb8376095a227c479089d19de0e081fa8ceb23a428088dc8ce710ac54743a58382086c2c3410d821a0e9217eca8108ee09544d885ed15160bf417c4069812e01a2336ca91084a0f82334c4c70cc9199e23984148ccb1e4c50e88748c5b1e4c54345118fa618b446f409591be07d4288809514f9198e73281ec860b167420843038c9618fa056ca3f0cc62a32052c0ad158202920a3c303060a051a321ca830c860f9a2fdca830e76169432185fa8cc729041f482f51521198604b8099028d143e3c9850e819b29fc0668ab3019d0b9e17384b48cbf372c6e9465b863e)))) (q (q (ReplayFast.packedGroup 6 0x14ca318c51f011a14c2223c14f0f1210ca1b6c4c714f90a7e5408a85027a35044738cb303223314666817b0016027c54582fb072e33fc68683e903e61cc41b689010f8e2a2c17d8397150618c447388df0a3e0a7c20d8a7d098e04ec2858597029e1e241958446853f2a2c17d8a830c620eb40f9829f07f2111a1b6ca8d1da20e1417c87d31bbe14ec112890114fe30fc05d83b10d7a3424691836d0e06078425285330e32147c46f45338fa62a343d5872115160bec541827d102616241128ddf077e350467f8e9f1a2a190451f85bd0dea10ec2a58deb1c0212a429980650b161bb4169870d08a60fe422c8e1b1baa1afc6f384ad0e02389471f8e5303b6396c3318efd0d7114ce39085330829165e54186cf0cde165c221441b950a0ddc2ef81c109e90a7e20d8237053d18c61a6844681cb039462a453b921e14ea22bc3c508ad165629b84148837131420d429f8b26239c14f457b8b2a047c16645399c9e07b2299c22b0e4514b62a58dea89872a1409e820303fa079c15d446b8b621b3c296409f813e2a3c0f98728813f2a3c540809f027a2a1204fca87151e0eb43e38a83143a027c473879303e61cc45408a8509862a045428203150628743c981f9011a177c0e0846a898729fc3af890b11be147c1bb846b8f8e239c48084f5082a10ce4548538882b08dc2ad84890b250ce658e86c8853f122410a4253898622a443a409f951e29f454388e70e62027c3e9863114fe2bc454088e70fa62a1409e81f3056e29f454184c70226094c19c409f951e2a1c0f9873115022a0c14f830106262bf418a82fb013e0bec180831506262a04542813d08d5094e5418a1d115224043d1880f046e094c2d1830b0c85079e28f81e68673131c50e88e70f26142c283814f0b3a19bc05a84430a660d9c20a409f951a29f42638113150a239c3c988a30af610f438f84a7135626bc2398a7f082a198404f87190672142c219446b8f961f345468a7d02262a1447388a30af61c7c4d589af086606a436e846b0a4229fa219ca8d147e16f409d8681029e221421985870ec215c214fc29f14f915ee3c98a1d0af629f41bd84c711ce22a408f822b0f9611cc0c486db0a0e0ce236dc14f09da1674190429f950a04f41c286830226239c3c987c7053e0abc2638a1d096e08ac29985a30c8518c628086da83cf18c446f41d583aa079a394ca8d0b7a1ca22d3c1c10b4d1d0e2d9843a869729fc482834a8a5b1b2458e852c8e83190437a414198aa0504629473f95fe0f8239ec0bb07611cee6f587399c021afa39ace3108c11cbe7528eb51d960e6c0b881d50e5e079a0e5cdeb1c0212a425581ca81e731540798c528e671c04366868908b6162422c426f94fe12443af826e8397379c35f87011c7a072a37dca8319fe0f1437d4731951e1094542472f85320e0c7628ec704fe1cb674e84da8e5737242924729951a28fc3d586808e4f38fc72946558f5a0b72292c39d044a1c02210cb190841096e12d8cd6892b3b0424a8ec28a27335c32a8cd8893733fc0df4011802a004429240fd835e004407e406f8022004c03741e1893607820d3c1a703c1127624d849c84eb069c24e41dd84ea07720eac27503a912a628984a88e17144c71546bf8a2638a20dec1bd0d7d05ee0bd86be83a3353c0e846bd99c61af205ec0bd14f910e621c8a9086530ca454846ef8dde2a02274c83309d11abe3578a7c8dbb147c36e41fd835207f2352c6a515211456035851481130224547429f950e1a0c1cb829f04ed12fe1078744861f20f425f4305924a0c120ecc1d915110c2e28e830e81ff0c2c07f410b8212042a123cec11d8625944cc8246838735346a481d103850dfe53e842d0a2a0dfa35cceaf151a100438540b5816a2a0a2f9cd3308ad16ee08881588b6b38c471c443987f2083435c44338b7619bc36143dd828e0f821a5ca7f09be2a3451f85f307ba01f42008433087216d43d0834a8e4b16d4115407580ea053a391c4d711411c8640c84891021154e25c85528e3f19ec38ec22b0225114616984508e3724043424719950a086c0d4852e8e2f28fc26f875f0b7a161a0c6c18d0d791b366ff86cc8e2b198c389c6250dad1c461e28d3282f305e40e28601184d133611b84cc8e1f152436240e198aa03846294137826e07e2386ca8b065a2b34193432b869a0fe4195470b85663a7c37940e598a6038e07180e4888b04e410784448e130e7c75c43058cde0c122c2cdf31bea1a242c2470782f207142a68c268c8b2a1404881a483431b3432281a08e0b379c38041cb9ca638943318e3903de194c0e547039a9a074226ccce10d79096e12d8cd8897f12fc26c47019bfa1b320f1c3b105a5070e27381c303c5136633884d88dff16d44c485a30d9e104a37ec2d31a150f3e169845285330f3c14c46fb88a6116237cce390def37f43668e24852b100414a46b79a161ada002c00507011ade68a86411a3a1ada37acd4903850d661698d0b1a3903960728a9a83d30d640f446f3897218942a9c55308c91bc623983c886c73b041b18ec28ddf191c2d08406860b16ec18246ed951a16d44cc843a8dd7167c1f746e99436285c54e445f88b6117a373c66f0ce2053a20dc8a908350e1e5418a1d070d1b5669486d51a5500be0f8802f058110462db84108dcb2a04323859f087d1b8e0e085428dc3) (ReplayFast.packedGroup 6 0x1d6e5a483c881a7034c1b04655901a08e432a44118a8e10423acc6b30e011d5e547813d078509de13b8a868eab29f42868737098e2c7c19744bd88de12f23a9ca8108ee17aa240c64b090218fa3a1c9990e851b8e37185868ea32a3c1ec84fe8e9f135c45488a08e9705ec0de819108f233143838cb08e932a3c1ec82bc8e8f06a410eca8319fe0872217c207085d1d1616a8003030d07d60e081f48e7f1a0c0f9838a8c3f08ac3ce88310c3d1cee34182f88e6b290414e47318ba603a2396ca9103320a6a15cca4105711cae3e982ca8e532a440cc83568dbf0e5c318436d950e239c1b644659c4a38fc25882e709721b7c23246c794fe070426f83cc8d832a1404683770bb62a02358c55f0e6a39421abca910e7e0d5a128ca8b05ea2a2c0ab812504a118ee54783af060e0e2a083ca8b072e041a1f5ca8707d6105a302c1c50d61026e302809b1501050603380650a82050453f462d846e08e222bc20f058106f60de8cd702f606446598cb115be33621d0ca870bda0e82210c4571505077e2108a8883af075c0ef44a183ae1b021adc8e706b510f63168a8c81d3248c21e40dd8c762a1a008c0dd01d1003e0078010853b2a4414e83e486730ce4363403b84f600ea07ec00f01f9061e0c38e44803312840c640178032005c0cd471395163a7c38943c3938a0f0c5464725951e0af456b838c86d329041b447238e562a1a0f6c1ed1c9e39441df8e1d08c11c7e0b482d48d631ac40f147158c3a0af2388c7d307091bee40c841880eb030403a425184a21c32164c1490591061e723801d030d0f1e1e38a8280732a042cc8608806f00e401b83448ddb0d9c1ed43eb961a0faa1e3c4c1078d1b7e7648eb90c4a198c36dc5b51ca90c664da8318870b1a0c1c246d989b20f4c0c6467d869e0e12266c7c70999078e6628a8119620f4c0f1405b87b20b4202cc8b111722a7202bc05b00ae016433e46c994820f9221ec78b08790e2653e88ed0a41065e1c484d1032e1b161df8e1c8d032a344e286808d83077c37a461f92020b1a08bca8d02ae049408b40d18c3e0342126c90104991ae6728855e8d2f2a2c1cb869715151a2e54387c70d1510c6107820308611a266848d230b5d1a1e54689c50e51199e54187370dbd08c653e84c711d208c20efc1c508f2333426c8d0b03be1c44541425391ea094a31dc8190ccd115e17684568c7329fc61f8541077118c654782f3075e0e2a117cdc9045d13ce544883d09e518b6183833e83cf24140f3419b83360f4c540460194fe241453f8a4109be01f22b9c5a10e5a3b1a2aac573151512f654389b106d90cbe53e88f508ee10b2016c4bd0aa900a60df832e804f239c16c8448804b009c1938029004a060a013c02d004e060a045c23f0a9100ce04580328a4f0a8c255407d80fa0962074c0e90672149a291c523150d143e54388f50a1e2a1a2efc683071915ce50e8572870f131c1c34573951626c42b9427791ea11dc13b45cd950e1f340e341c3893a070a2d3c831086516865468eb104fe17322cbc6830719108610a822b084115f62be8a8681b303640b543479da20e6a08bc117068d03ae0758ec08b131624545458f80f601fc20345898b420f8c162c0dd01d21b0215ac2c5056a0f82299cd090c761bd2250c44f07a613620d1cddf094a12846f98df50d1237ac40e84e7034614a669981d08a23139c39d44d385ce1c5214fca7d11ea0a7a0f9c1f3151d130e53e8c290c7112fe28e852e8273147409c401f951e2a44418801e86bb2d5c1ae445f9c0212a222ace470395111e22c83c51505106e54184550835110e1128dca88370f1422c436d8c5a0fc21adc20f04060db4357432b811a177a17fca850362025c29742ef869a179214fc6af013908be6ef822508bd0876684864083cf137c44d41dd9c6238f20becd150df5040e04681e681df134c364400983ba002204ac89b1696226200fca871502027c54582fb072e2a0c04a8a7d098e1cc400f83af05fe1f4c54683b703e61eac32684a71202147c53f880f0ad20bbc1b3851d0db102563988a81013e2a2c1cb82fb003e0bfc077801f076e0ebc54687ab0e622a0404f8a8b072e0bec17f87d3150607cc51f8601012a29fc0e0890f09be1a1c2c388a110321c92066c4e3019903be5428219012b18042c78a7f0a3e242c288401f803e2a1a018c8e90dba12da00fccb303223314666817b00162a0404f8a8b05f60e5c67f8d0d07d22a0c0f9873111ce2a146a0813d0a662a04542813d11ce1cc43e3801f098629f436e84b6803f0eb448087c7053e2a04542813d11ce027c54582fb072e2a0c0f9873106562a04473809f15160bec1cb8a830e62131445486d109ae108c0be8a81013e2a2c17d839702c60a7c542813d0e62080c00f810902062a04542820315061b4426284d71152108c48087c711ce0e1401882b711c20254322852b038214743628443088228f450d80ef14b612fc1178a5c82fb29f409d82b70a52142c0be851d0cde0874223432b882a1b3c1958a850c62106a195ca7d098e04ec137838500620adc28f850b06562a0c263851d09ea06642d3817c865708740fc8597041e053c1ad878902120cac1924533951a3b441c282f90fa6377c29d82b7044a24043d58a7f187e147c390827d017613c440983b11a2a162435e8d211a1234dc38181e1094a)) (q (ReplayFast.packedGroup 6 0x8dc54342bb950e26c42ab4239846e08e44e2848908150a4e54781350c7505e60bd81bd032211e46628179196109a610783de84cb290414e421d83aa10ac00441e580d6186a0f1c307081904de54282ff026d07463af81d083c304f415d41dd833210941bb41d18922242c27b41cf998a0f4c07a41cb8d121c0a0e1ccff0d11068e271826883270e9c1d58a9a831b181422940f19516177c39280f1011d061e38f818682fb1eac4e2868480b30164722416d8f5610da0aac49f09461acc6f540158b46005420940fb99fe1a22059c1c50761029e0538a81151e04f454240a782da02ec61f890b0166071461480a702aa32cc0c88a810ebe124427b8a8501fe1c1c5738cc5199a13642898a870f8e12440358813099a1aa417c80fb0d060faa0b6c18d01fd04060b68a86814f055465981911502147454280ff03522b9c0c68101150602ec0bc8c3f198a1d7c66684d919b2162c305861509be0ce436881c5184e30a405d8c3f03e602cc48285630a7a14fc392873f0fa6029a0b6c2370de2176205eca8b0f22261c05e415582aa2a2c17d8a8e82ab2a3c183868681bb037440c84730eb504063148603198a336407a40ff950a35043a386f481eb333426c40e38e0607443a38d3e817b0fcc54540b38176071461f85011851023e1328a8a80c32a2441882cc804724043d1889480431d7c26f85868033348469b4015933a268c54e40138b6219a2006ca85151e003409e8a8115221dac0f28a8d060e1094541876d0026169439a829d02aa147c54389b10c1229f40468a7f0ebe137c1fd85870b6216dc011400d950e2a1428f800d109614c43b485f4801b2a145468a91151e1094183876b0eda2a0c1e28d150e9633fc6868d211a6e002c24b808f0a3e396c6e48a87001a3a740098ed11d623bf46a087c70a6213fc0468099012e387453e88ed0ed2006439d805b05a20be4149828509f6058400a81af0ba61ca414e81f9024211b41fa83f71c6210241078a81031a02cc21380ff0726057c0b68d090c0e038c32081c300c2061a00cca8714fa23b46e48d41150a2a345488a8f084a0c1c3b68a83078a34543a58cff1a1a348469b870309ce002c24b8275044a128c29887c712023b4477e8ddf01ea29f45418a8715222a345478307150a109428e80191456222451e836904fa17a42f280bc803314746ef8dc91a822a0c1e28d1515221d2c67f8d0d1a4234dc38184e70016125c13a8a87044a128c0108e471c62006207ac29d03f238c42048403041e1d4c0ff81010cde174c090848f031a342432086f51ba6072c7228e4705ae21e419880f5071504065488a8f084a0f841a68a7d0f8e240454182ef078e10540f98b150ecd008e2e98600803337ac70086bf054612b41738a7d1b922a1c5488a85151e10947688eb11dfa35040e58e3d1ba6394c37a86630e8e18940c6855313621cdc23b8ec11d8613ec05985f6801b2a145468a91151e1094183876b0eda3454768874b00163bf46a083f90db2003472d8e310a3e023c00c8d0f07d234842d7870303c2008c28e81af0e8e2a0c67f87730d6a1bd46848e1d150e377c68e822512021f1c298808d013229f41068769015a00846e4854b1ba6068c22a4023950a2a3c54884250536212c28f8a85150e14c4046876914f9008643c887d0dda09f2009c7731c3a3724010400d95221094006801300461cb2010cd4115221d2c0058a85151a2a2c547876b011e006468783e904ea1094183876d1a2a34842d7870309ce05f40108a8f15162a4400c8425060e1db410e40218dea374c6f6849f06fa12a47188e5b04fe3a7c7688eb11dfa070c7228e4703ba2a145478a8b0db22a440478019084a0c1c3b68d4105c20b6c16f82d7150633fc68486410dea374c0108a85011e147c54882a5055204040d786610a6104060cd82d3150a2a3c54586d915220fe41838425053a10243b7810102ae1a5c65881e30c620ebc08e85a90426064c2a1818314fa309c02381ce80430a6c0d780210d6a1adc54341dd8d7e38940ee86db0962134a35bcddf044a1c120becd4115221d2c0058a85151a2a2c547876b011e006468783e904ea10947188e5b1d3e0c1c3b68ed11dfa342c35b873304521bd47228e47077e1c0c2a58dd3116a38746f6837d093e12a435f8e3d09620b9c36b86250cc61b6c0be8e248e672a345488a85151e10943b58a8b1c62396c13f8e9f060e1db47688eb10e963bf46a087710ee905f66e98d15150633fc0be8453073a1d6439946d9952210940a8815303ca083414d4019951e109400c86d9027a32c236cc479151e006436c8cb1199a0e5c31d8cc48eeb38740058d0f1a161adc1f4822903851dce27f8a868ee313fc543476f854a1984298476d952206a4206418b94fe1d7c0c5460194fe1d7c300476b95122a1c27fc51f106219320d5c33709fd043e3e385d8820b2a343d0810f020a06aa3b4c8ed056d1d9e53e8901057a0e2c54387d30d0623b427d824081030204407423f89be241411f46cb82b2152426b86ca85df0bbc1f0440d9522103414e4731829e0b64398440f9c8a0b5c72343f387e62cb4207476591b62d6c46c405980b2391a121c8f504851a8e0f9838a8aa30a6c54444a7894e23b454486a307cd04060808550800b006c2e2800503351d8e52083ec81a729041f640c7818e034a3aec34f0579) (q (ReplayFast.packedGroup 6 0x8942884509950e239c34544fb9ba61ada14fcc290835044e14f811283371714335819a84c710dc131844e89ef31542c18c5281d703ac1ba8a9c89cf377c29684e683cb34ac0f28d2889cf1ce422181e0882f105c543419b8ba2066a269c3c51a2a1bf468e85f319fe0f3a262cdc90e460e7422741ab951e06c40d544bd99fe07a207dc41101f6038a077c6d101dd12c63318efd0de51176659845c83070ebc09a8182894728fc26e84a2893f20c438e4303950232c42e28302891f0b4c712406f999a01ba063c73f0ab502de06380b702b112061e2852888ff1c04227445384f20bda15dc52d08a507866e982ba800b1bf400281e088a31bf422842bb884e0aea236c0bf023d119670e846487cb26c423c438382760f9214cc2991da20e0a1dcc1b1035e0f620a3ca8b028e0cb20c0ccc5059a0ee40c0429585f60c1c14a8a8a834708ac0d1407180e23a8a22ac84b056d114e2e484528863054c542421590620852210c40908062a6a200c0191a021a221f3cdd308410f960a785d30f4e0d0a055c42d01560f6a1efc6830c610f4626b83da879b06c430e438d9baa0e721a2c1c103e10d06546834115fe0d121bdca85011a16aa12dc09b079e006c12d434d869a0d5a1bacec1134a3b0a1b6c45f04c6111a184c15b039e32ca181c73d079d0b36662845485771ce422982638d66379a124c20f0581090e54382d90486053a0e2c8ed07cd060637e85ff03c105d6546843b080219620adc1c509b21af42e580b2826f11fc038411995060f1434c408f88b2066c1e740718abe1d14727406f89b211ec05d406d8612098c2fe404d809a1374036896d12d21c6c276406d809a04640378a8900da1f4c5478a8711ce023c5408175106201c4180873b027a2a12038c36d00e2193208cc4dd09d9023e25e8a8680db2a14026808f00de2a244b78175060214244b48a8f075a1d743928a8109020e34341806d009a135c0358158811f1374276406f82322a14543817506020a7419e804d1522138c09b84dd09da056c54783ad04922a1c026813709ba13b40ba8a8f075a0c040378a8708de26c4548834d12860d5c1bd82a7054a29f430e86c10cf101be037813d071605bc0fc406f809a2a44271813709ba13b454781750bb611bc4d88a830b4a056c26b85eb080e183410780df14fa07e43c8806f02a2023c30e83d903010926540867f027a0e2c0fc816504060bc453e83d9041a142c476846d00d201cc2184181841a0bda08cca8303022a1c08c804d15221374276815b02ea2a3c33f827903322a1208cc04d15221374276815b151e0c0454085a513622a140cc827904c60a9417b8119049106060268a9109ba13b40ad8175151e06040268a9109ba13b40ad8a8f057609e40cc8a8485772a141808175009a13742768a8f075a1d74392893d09ae25bc49289690a1212040368a8705b211bc15d4181950219fc13c8199150905d65478a91084a2a1209bca7f09be0132036c06d150104660a4808e80db1bbc036837481e32a44212876c810f05d445b88b302b101364918925009a29fc043890b12d605b42e9848d0ebe0f3205cc7370ea501de23785ea809b2a445478a85084a25b44b7896b124a25a4180816d094620c42e986ab15062a243b6804d0a3a02c436186d1091e24041668810809b2a145488a8f084a0c044b5816d10622a244b78a83074a249425186ab0ba6212c480896d0ada127c4b4866d069a123c078881100ee147c285804d0a5e0f7c2b48a7d150218fc2fd80b901bd03c61808a91151e2a1421283e5067a19b41a6829b150625b44b789690d0a123c0788a8f150a109413c8a8707a22a0417f8137027a0f641c5816505e103c6392875d0a1203c45408181060618fc4a383750bde046432144a981660f3a20bc79311ce105a251c84902d90eae48083aa893f24044b6896b112a2a3c1d6896d124a25a434285d289072a0c2638a1d0ccd11e6543847711da0f2205dc0bb09b21af42e5873c88b732c439e445587fa333435e81cf19661cf21aeca890f2628741ae81d88397120c0e5417f87fa05fa229ce030d7d113e701870a888f380c25444379c021c2a0aac54b02a9109e2a58dec8847139c0aa442189ce37b20dec1bd1a19104e0de8d0e801706f4005417b82f63432208c17b1a1d102e0bd800a8137026c22941e18136342a0e2c1c5089d050e0e28478817702ec227412f93620782096c12f025a050c543825f0f8e15f2177c6e705dd016e02d8a8e83af075c2104387870e2a0a0e8c50103a1008e42280228487090c543406b80d6187a200c74315190fde10f86c686570cac54240a5814a29f21c9c4d70725079602f81e483c316942008793143a258a074c7cb108a03a20e5c3e90395069e10181e082f305e46a083f71a1e069c3818cff0d11072e0e581a687fb02ec23c40199a2a0f1400c43f78016343c1f442ed85da111a117c22f150d0fd674f84ad05ce15ac38943f387fa2a0204ac8a901560252181c9c5060502be04080ae836f271431e81b702b10346065891101a10fae30e8542864b0d4408486830649078e0f18a908763137c48288948103020440243ab8f8e10521c9c4c50da222a4211436395061314370401799ae336400b865d06c506860d0870086fb147c0f842ef829e166420842e1951e109438a42d38e021b34359845a859b) (ReplayFast.packedGroup 6 0x389471c804e80f701fc03d84048117022c25a40af921e146424683f6806b1ab418f8552804b02bc01a802514fe15345408a85043e02345478235029610942b483b703621d2417d8555150d02be53f8035150a02345468a85043e2a3c11a814b084a15a40d8805a806b2a1401a8425151d025654383631362148c2ec40478f5624043a74035806a2a1453f808d043e00942a68a810f562a3c0a5856903f614741078047147e2a1c2aa82fb106224043e380ae808f1b3c3754035804a2a1453f821f011a2a3c0a581fb041e15a428e854d1502045c61f8a7f0a9a32c405d81791a820ff42088a85011a087c67f86890e06110c547856901fe377c29680d1004a0efc71884ab0296033417583d5107e099c0fd820f0a3a2a3418383af1d622a0413f8a8708ca1cac11283df086e05cc2b7803514fe15340128a85011a15a428e821f029607ec107817315020d8c0a640359d3e076c25c814d0796285c50d8e9f150e2a3413f83bf1c620f1468a8eb119fe2a1453f821f011a150461f8d4102c622a41c986d101b602541f78a3d021200d402380cb12220b1c3d6833f0b7e0ce4076825f04ae11dc614809b08b208bc7138e390a721ab476482e5043a0a541d985a11d46396c3294117951628741b185f1150e26c42844035951a049408b82dd006a0c9a066ca7f0a9a2a14046821f151e15a40a581fb041e14745468025019a2a2c50e8134829b144c1c541358be22a041b185130c7503365428a7f043e02340a581fb041e15a428e8307004a15345408a870e560f7c0b9850900ba0e4c1e586d101b60da41f780cd0b32085c42b8859038d020621b808104c5034622f836d0103089432f404f80e2194c74e870904fe154a019c41d0ca60d92012ca8f150a29fc046821f046a10942b481b1029600941db83d900660afc5454033950e2a3c54284250296009453f854d011a15a40d8821f046a0f640fd820f026a00cc01f85ea804b2a1c61f8a7f0a9a32c405d8a8f150a0234212856901fe38741fe84110296070c07184e702f205541518e31092e157c3d5821f1202053454582fb0d223a7c28e82671da237246e986b71c4a38e425781db004a1cfc0408e5b01a20e6a012c14d1d3e30fc53f854d196202ec5478a85011a10942b480ff1c3a0ff4208814b0386038c273817902aa0a8c7188497043e2a2c2af8dc91ba61adc7128e39095e076c17d83a91da21eac544869107f2099c28e81fb150208247228e47003a028c06888bb05b60ed402f80030466013c0ab8149092600921cdc6630ca60a42104c5390522396c32940d1947e2a1453f821f011a391c16a818701a202c20a6ca8714fe2a3c2af8c3f0a9a32c405d8a85011a10942b480ff1c3a0ff4208814b0386038c273817902aa0a8c7188497043e099c18f83c51a2a07ec1078cff029a0e6c2af8a8514fe087c0468a8f029607ec2a68a81084a15a42d280e9094614740268547136208242f3846e87373abc7688a851c3a35046e48dd30d6e389471c84af1cb6023c33181ef0e120e7c764841d073610ba237c46f0e61157e61f8a7f0a9a32c405d83fd08222a14547814b084a070c046856901c605e407f81550362087c11a8a8d1da2016c5438dc91cb6094470e8a85151e109453f808d0ad206c410f8235151a052c02d8a87187e153465880bb01fe37246e986b71c4a0ff420881c301c6139c72d8ed102f205541518267078a34540fd820f19fe05342adceb1151a35045428e31092e38e4257808f0cc61c240f784cb00e2107474e821d0aaf09fc2a5414d99620532217c29504390b2622c842f00e338c47588e39095e198c35684cb00e2133a068c87d01a1028e7228e4705ae0b7c10040a18146028416483788aa712e42ab43658e12154a038ceb1151a3b247658ec11d86170c75a836500e10a4674f855a811f387454486530d723914723801d08c20b6c047822e850b16842af40d985220a1406c447b88f603d20b8ce9f151638e4257866302e21ab475184cb0ca6107472381d511760dbe14a836f0c6d160e14a8008899f10742674581852a075226cced109b22a322b5c0bb08f605fa2afc3b30529156e7518170896312ac2b782e70961155e20e85539d92133e26781d4815f160405785350b221a8a2a5c6370529133e1cd8294810f1b4c04341719d3e2a2c26785cf07360a540ea8171099613ec13f8eae8a7f3a8c26744439bbe12942218422819b156411589111696033444c44db84de30a2150ce4f0541132626d8ec6873f0e7c264453d873e3aea27dc6250991133e3128eba895f38fc72a44979c7a12ba234ce3d1ca9102e20584968017002c24b43e988160fa2233c00b07d1107677e84ce85cb3bf423442959dfa119a008c011151506ae1808294826b2b9c0d54133826a1b7a06ec0dd150d001605d8004825b04cc09642b990960ae206ac41d05c901b60368a8c80d7018c03540d194fe035402380d089b33724128417f82fe1362261c2a3095911965438dc909f510be3918e24829b1d4c26140118b4600441f1410191da0402027c9010f8e18b2019c04f029a09ec019421180e608421fac25f0b2509461128ddf0d4e117c7588a8b04fe3a7c77e8dd30d6e098c23283bf1c620fd200dc01b01c209421ffc68307150ea61c883a907150b961ca83ff05ca10ba289c6830a1114466e48a871bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x12a02bc831008d012e0258a8480ab198c3568051895a194c1738ea309963ad476584ce809702440ce404989961cba01ec9050079011e51f8046808703fc2e3404184a22a32012c47b02b500460128011151e012438b403781ea14ca015c3f907b900465428011084a2a3a008c02b1062012c012890500222a341de8a8509be00dc2a181c104322a3c165863b060e1f4c3418a8711ce237c28f81f7034a083c5408041009600dc546801105962a3c183863b077a010c52080d3062e0a3c1a44043806e2a340158a850096150c10c821f004a241441882cb0fa62a1c47388df0a3e069454080570c761a0c26f805100461b9a020ca8b143a105c291879306c617e40ac84f90b1229041478348806f2a140a58a8e80572a240258025120a2a3454284df006e0a9c15281450a86086401581a50c8a147c18883f70e6a18bc371402b950a012c5448037054e0a940a28543109600944828011151a0ef40218a8f0c76016c183811d05e21cd41d887ad0682010401580550582147c40183f680ab081c1d0810d0215010e542804b151200dc15382a5028a150c10c884b004a137c0088a8d077a0bd439a86e3076216fc3d683410c761ad418d82f0806f009426f8a89009624145468a8500aa150c10c8a8f060e1cd43718037034a147c31783f6806f012c0128a8500aa150c10c84df15122a3454783070e6a1b8c10f8a870c761a0c0408a8b069a07044828a810b4a022c01b8845015e1b9c2e984b5018202ea01bc02509be0204546804b15160d345428a87151e015431d868315120c1c39a8a810b4a022c2a182190dc616fc00882cb04f21f4c1098221043e070448283bd03ce0ec43d68341087a010c020856700ea2a2c54085a50b7e1a0c544820f040e17ec100807b016e0e8403982d70d3e0e8c01b80a9059d01d6160851f07ee237c313807d0ce203242c4878b0fd201d420340bb8b1e1522054c20b03750286764809587660342045ca8b0f220dcc1f181230ad902060258a89151a0bd41fc83e080ab2a140a58a8e809700445468a85035e06c4025805a80a3070426f855d09aa022c2cd854f06d5013e3a2856e80972a140a58a8e80232a3c02480110e2e0092024ca8503521862008ca85151e10940a580490a9a013c6ef8a85151e10940a58a8d150e08946e48d41078a3454024854d187a0ff42058275094a04cc74e8a8b1cb60b2c3e98ed11c6233fc0bd80190e061a9c22f801110623874288849705ce01c4712846501fe136c02540118a3a2a145478425151a01240998a8b0406052c543863b0d060b2c3e9805111ce13fc50e87930a4610cc00885d880a32a14547842502962a3416587d3150e012401280db1852012c07f8465044a377c6e48d41078a34542a68c3d07fa102c13a84a519fe05ec00c87030d4e117c0998e9d1516396c7688e311c3a144424b82e71c4a01c2027c1a50a3e14c2008c6770021012e2a68c3d004a243c542856b18aa314c0a085790ebe124427a82408093396c68a83c5150a2a3c212814b151a2a1c1128dc90c761a0c6ef8d41150232c40c8840b04ea1294027883110962a2467f817b00321c0c050804f10622a245428a8f084a2a34183884b108a2a0401284df029618ec341890f0b4a025402788311c3a2a14547842502962a346a08cb103220c1c67f817b00321c0c2888ddf150e08946e483c51a2a102c13a84a50546212c72d802509be18ec34182cb0fa63b4428e80811852056c09280ff00aa012402580510a0a1194079808d1c4a30f40ae855a812b150c1a686c90536070410f80af0dc6174c37380c3018216b4054811b0129028654584d905360fe407f80bb02b630f461480a106f502562c7815881032a042d28a870e6e11e423b836708820d842608369020209cc361404f9bbe2a145478425150e08946e48d41078a34546588191081609d42528e5b004a036c614815b009e35046588191082200643818cff1a121d0426c404f950a013c28f808d0a61013e54085a5150a2a3c212814b151a2a1c1128ddf1b9235041e28d15196206442058275094a009406d8c2902b6104400c87030d4e117c72d84df0c761a0c1838ed1121e38c40408a85151e052c2828a810b4a10945468a871a8234546588191004a036c614815b082200643818e5b0c761a0c16587d30a3a03b4542851d151e052c2828d41196206440128425151a2a1c06d8c2902b6104400c87031502396c68a82cb0fa6083c103804f11ce05cc04a40ed8cee049447385910f26105c09680ed102a04d4346408183e209242b48345015e01ec67f8d090e8211940408497022e008c373808a826b28ac51e823a824b056c07f8ddf150a2a3c212814b151a37243538465010238747128e311c7212bc54382251a820f140c8840b04ea129422f84970cc607bc31d8ed1009e01c41ca8e9c809f056c07f8ddf150a2a3c212814b151a37243538465010238747128e311c7212bc54382251a820f140c8840b04ea129422f84970cc607bc54482cb0fa60c1c31d8ed1121e013c0388e451c8e3a7445d82d707520c74210875f092213d411b8654822f1cd45448e1b077e013a076c4df047e1c3a06dc5010ed103461728580819b377c232804e81973ac42658a8d00e2107474e855703a901fe7648e3905ca194c0ea8ea30509013e7588a8d1c620aec2b7866303de) (ReplayFast.packedGroup 6 0x25c343401f9506287400f4097800210a453e8a8715062a14547813d013e07e403a85690132025c19b829d1cb6087c7688d411b92309c0a18cff028a09d40bd80190e06108c0ff829308061024718833102de057c0b2835f081e32cc07e815b0ea234246ef874109fe1a9c70e845f0956033419e81830926159200fca7d150e23b400084291506131c28682310f260ad4321801f0b4616741ff846d0225027e53e8a87151e00042148a7f013e1f1c253409f95062a1c53e8a8f000210a4545835d0156078c5468a7f120a29f4280813b013e062c24584ec815729fc5418717150e2a2c53e8a8306ba29fc482850107122a3c0008429151a0c1c39a875f0316008424585b10b6e174c12c409f951a29fc4828a7d0a0223b43af818b147e0d2c08286150dfe061a01ac15d006900ae4768a850262087c29782ff06fa026422a802a813b2a14098821f06fa12da04dcc2714fa38947138e1d045e034422c8cb30135022626b86d107b5021e4e287ab0cf616cc18082650d0100065438a7d150a00043e389010c5620c44258a8907f22a3c17d866c80f3212c2a8400195062a1c53e8a8b01722a140008425151d000654387c714fa23b41308a7f00021c64281876480032a2c3438a7d150e2a0c5428a8b00021f1c476826114fe2a3c09e81f900ea08946ef8d411b920f1461381431a2a102c13a84a519fe05ec00c87030d4e117c10281ff041e3b4461f8e5b060e0a7420484031c62030c480876500a6103c0c7862b0a06039425585d3109620c42b481810cde0d3470e8741078e179411c80cc80eb083c54481d9098e0d6c41c809d0dce02d2000c09f15022a1c03a8a830eaa29f453f8831150a021c0558737005a23d426386af151e109401c83190a1a1b741a785d502a6086c281823505f611dc21c837f0cae01e430e83d9000202240a78a8d0b320d4c3d581a2815702e4545409f950a021c03a8a83150e027c2128a8e813f2a1453e81eb14fe086c418871905fe140c04c84eb0a1a2a3c35083370fa62a2c04f872480732a1c5408477048603b401c4087823e2a2c543807515062a14043850d0d422a02043ca8314fa2a1c03a88f50a16141c418812315021cdc23b817703422a3451f8087150e20c453e88f50f121f2c2be87fd0c55021e0a786e70a8e0a042cc80ab06a610fc0ca823d02b2192411688fd12062644374808683432a0c5478a85084a29f409180750a16141c08f8a8b10620bec1d681930fa624043154193950e2a0423b875d0b2e00e41214123823e2a2c3508a84823f2a3c08f84251509047e541807514fa2a1c47a84c7106219943c98a1d04a62a3c0dc813b150e140c2858a85017204f422b86430b3a168c39882d9023e2a34183873a81931c5c53f407580ea2a3c5448a83150e29f4064812315160bec352884b054a0a9c0c986dd0c3a2a120c9ca7d11da1d941dd8a850a36187454083850e6e11dc0bc82550b320b62091ca7d019201d45438a8301722a3c542813d0dba23b43b287c7150d03265478425150901d654387c714fa2a3c542807515161094544829b109624043154075950e1f1c53e8a8715062a2454781a11d3a396c70e8d15184e050c1e2840b1b92350413a819314fe02e467f817b00321c0c21182a3150a10940da85030ad20204684874103c205741738dd3084e04f41be81c10a0e142c0fc820f187e38c476881230b7a03a439884ed147e161c37381610b3a0bbc27180c908b201d402d82a700d208441ab41239da237245438a8d00e20eb41838e25071614940b78122836b29f454388ed0ec9068654286a10171064e5478a85084a2a245438a7d0a02064c5438a7d15062a3c5428425017204f40d087d30f9a1f2c16886e709fa2a320d0ca7d150e23b4280876483272a2c14d884b120a0f5a01ac2e71c4a00d40b18662830f29f42908516815729f426086d1015504565438a8108ee1cdc09d875d0b2e06d401c847105b204542a483d102b102e605c8a8082f329f425d826c82e702bc74e417188c61ac20b1c5b5095d057671884968067198c25681ef097200ca03aca8d063e3abc6e4839d0342131424b84b105ce0efc01a8e1d00e903de07b8434823b121c37d40519d5e2a3474f8a8b0cc61ab4265811d00a1052e548842511da052c14d837d08a9055e61f809a80ab3a7c24b82e71d5e389402a414d8ce62a1209aca8f076e052c09a414582f60fa2091c0c908b1015671c81230e4e015209ac3d9057d04b619283f282533abc74f8263092e12c41738122824b0a24146843a81db2a1c23b85db01d900b653e85070059048e7578a8d1c8a00741df858d02e100a61c08028822f331408b40c9998a309c5408cb30166032208ece451c8e007420e88bf06de075208dcea30a7a02dc028841d1d62075418f854a806b2a34757803481930f3c2ff80c8822f2a0465883d3095104360e88100821727142f040499d460124270831f1d8903b62eb824281c30a94153861c81a32a1c3c989b104ed03266138a7d079e162c04d825b00ce0e02061c33103260e2a060c0e109ee061a05dce451c8e0b5c16f81928093012454640b789f6132c18f8eb080933ac402440af84fe196a054c1d10999022e2448901048902060a1830880fb0484177407b837a0062001c2d50006391400e82a9025101d671286631c7211a2025c313062a)) (q (ReplayFast.packedGroup 6 0x1c8c2628e3100510216059815b1a2a134c1e28dd303c215bc33182910ca638e471284bd0a49020e5428a8f027a00045488ae7036206bc350805b0d0e2a2a039c51d184e29f405380ff07a60f04039407983a2055a028ca8f027a016a014ce9f077e12b41738a8d184e29f4094856f1d823b0c0288999132e00a203ac4c7143a13bc24f405380a62a3a039c38102fd01a654582f507f20264330820d0652093c034407182360a42034c3350e19014e5428a9115122a0c000851d150e29f457381a9036206bc1ec8053150211dc39b806915160bec1fc807305f60eb403882e080e72a3451f85bd011223b409d811503e601cc2f680e70cfa10c430e820d049e020c0a3812d0c9605d2039ca81150e0954092859f0b32037c0ac82d906a20abc2a380f901ed01c615282f680d32a0c53e80b9150d014e54886a11522000457381af03620f6409e82d10d0e2a2a024c34305dd01161cb82f3071d00d670e80348067058c0ae866303de3ac40b88709019500c61f28a86805705c429f401f85e6146a000c0011521001654087370baa24043e38237075609f458a87a30482053c2cc83528007194c362817080032a140008429150e29f4547800311da001400f829b054e0a9430e86dd08a9007e5478a7d150e23b40018d411b92309c0a1801f1962056c20883e904ea2a045418737000210a45448e1b0092131c418850d0eaa3a7c76885030dba30fc2b0834f1cb633142ea83d3016638c437e83bf0a2a08a41c087030942108c6e981e1054612b42b782e70cc60a443298e391c4a149467f82ec800b2a0c53e8a87003e02e454540039a8237246138143003e32c40ad841107d209d45438a7d150211dc5418737151e2a1400084291a2a0064381842300620bec4768179008a30fc015829b07f20a7472d8e31054e0a9430e8ed100062a0c0008a8f003e10a401882fb00560fe40698ed1150a0a6c15382a50c3a212c72d804514fe29f454388ed150211dc39b81791a82372461381431962056c20883e904ea00643818423098e0ad4286832f0d5e140c46688d50ad2185c2878cc507a600e405986fd0bda1cfc3a082f9065a105402089990025000e70e82a300062a3c00f803100562a140228a7f14fa2a1c10f814a8007331405c83d3016600143a08dd303c2014c34182550212167c2cc82d90d1e0fc41c0814908360c9c3918e2500aa058c71c827f066a000c01940539b9207841518ed1150e0be41c5846500820cec02a40339d6200ca015ca85151e007c0188045187e29fc5418a7d150e23b454084770e6e05e417d8d411b92309c0a18cb102b610441f4827500321c0c2118d15000210a45448e1b0056131c28682a31d3e1abc768850311a615a472d8cc51c620f4c01c80b3077e145425586fd0bda0b9c3a08dd303c215bc33182910ca638e471284650a4a0be420d834f0baa0e02022ca8314fa2a1c4768a8108ee1cdc0bc82fb000210a4280875504ba0e24544829b07f20a9c152884b01a6129c30e81e705b21c4416182868063007c5418a8714fa02e4545402b94fa0344544401f951e2a140008429150e29f409e88ed003e1f1c01586dd006201e415b402b950e2a1400f87c7151e0e5c17d8d411b92309c0a1809f19fe051413a817b027a000421481f903fe081453e8a831a2a00641e2870308463b44350838b1bbe07cc11286a708be01a414d83f9053a00ac72d8e311096034c0408901094e342461f87411ba611940388dc91ba6377c353846504c601145438225184e050c0a282750846117c13f8403074e02ec19d80e50ade3ac41288053006501c6546868701161eac2de8129048e10d2034ca87150a007c35082251a8237246138143151e027c67f814504ea2a0c0bd80190e06108c6ef86a708be04f400084291da21f1c0fc8a7d11da2a2470d80750a223a7c718809d077e125c040856f1a12076c3a084651c4a38e429c82911cb6194a029c09b1c71007e5478001085229f45438a831516007c02481e30d0d0126544883103b1007e54586871a8237246138143151e027c67f814504ea2a0c0bd80190e06108c04b80811a121d046e9842706da33147688a7d150e2a1409e8001085207e45458075078a345474e81ff040a083c183829d1c62100c20480c300a6103c07284ab1cb60b9c00f8e5b000210a453e8a8715062a14547813d013e07e45458075060e0a742048205080607fc061805301ca103c39a8d411b92309c0a18cff028a09d40bd80190e06108c04b80811a121d046e9842706da331476883c51a2a083c47688d50a02142c466837d187e07040c68459098a1c8c03880e9009a16f419d83830dce0e941ff816108d6022427180bd0d9608e4239874907920a9c03480730109007e055831f0e2e0cec61f8725071606343e9816f02be116400f8cb319ae13143918e1d037e15bc712817108c2198c751839f09a214f402480a081573a7453e8a87150600042148a8b1c623724613814319fe051413a817b00321c0c2118dd3084e0db42558e5b05ce3b4447680ab150600042148a8b060e37246e98ed1184e050c67f817b00321c0c1e28d151d3a083c33f82f90fa605bc0af801f1966335c70e80b303c20f3c16440ab819a1f1c25b8e1c80e33a7471884ab05ce2a2c67f8c2714fa3ac403884b11c4a389c00b8e1d037e120c65940979516) (q (ReplayFast.packedGroup 6 0x1c0c21180e50d32078402a80ed03f2028c2b780851d6216f438b80a481db064407a841108021c0c6e483e71c3a07841e28d15001612742118a871cb629fc61e8717038a3ac4614841b0195033e548815302a20834229872c814b023454886a105f60fe406a828b05f209ec13c868307221ca40cc82a7041a150c017829d0492088c1d2842108060cf406b84e305d20b8c00780cf02120a0c12a82fd02d600fc15580a481cf0b346628a8119620f4c39e835881cb064407a8cff0a8900460088a9081c7023428f839914fd037654382251c3a1be4047403799620644540856f012e3914723801d0b8e22ec0cd8036805700ac03a40d18a8e101a066c52703c20302065c09f071a030a063c9890025030e0b180670109021e0398087043902f603a807f017a170203cce39095e198c0f78653073e1c2403c40c18ade021205fc0750b0502f60b98e9e8177009423340b580de119a058c41308cd0096012841280df01bc20940ab88a2046204bc56f02c60efc04b40338066058c71c81ec815324040be40a185ea103204fc38d091d027635684cb00e6002414a807500fe3b0c2e181370b8101c66a08a8508c20a842e0807f00e2087414c8ec50992170c2c286d5033d01e603a80790b05026e03a80790b01025e70e86f6810b198c0f784b900e6021410e40958dee01cc71c81d50ca6021e14a85c100fd019e7188066810b1ab4041c0750529001e0eb82ed1baa001a012c143004a0202037c2cd07fa01ba03fcecb068d01e676482e480eb3b241a340739da21072038ced1089901a622f849680cf111c24b40558546125a025c4470955011e37e822880830b4c227403d85a6389a019c7011c4d00c628d8066805b021c54640299602012a00fc01f151d006e01e8a7e802b1b9c04440059d623a9475a8ecb0ae60252000c0291506000428e8a8714fa2a145488ae700621b3c54784f50ec21d340168001150a2a440d48031150613d43a687610b6229f40148ed1151e1b3c54382251bbe35046e48c27028633fc0a28275094a05ec00c87030d4e117c573851d027a00543d58a3f1cb61f1c480856504fa183c3198815102e1bfc04080ff1ba611941318005098e13fc3748444800b38740198001150a2a440d480310b62019400a80290f56017c54789c503562b9c09e8a8309ea2a1c53e851d036206bc2b2860f0dfe2a2c1cb838b06660cec480817d1b92377c6a08c27028633fc0bd80190e061a9c319808101fe11946e982631d3e331472d8a3f016213743af8c3f0b1609bc7688169044a051413a84a508be2a2470e815d00d200141fc8693052e0b9c7188cb300360aa47228084806738c402a402d950202e423b87370b3e004c54586e506c2095409382fb069e18843118711010500560008a85152206a40188a8309ea1d7c61f874d0ec2162c53e802904de3b4454382251bbe35046e48c27028633fc0a28275094a05ec00c87030d4e117c1e28d1515ce14745468e5b0f8e0054662808101fe374c232826304a219d42f28a19142a057470e825f019a389401680c108ba00ca00ac74d0ec216c454786cf0c66184c31a81330b262a2c40a85e514320052018ca8700522a140008a9115062b9c53e8031151e0bec0208067008e2a02033ca8f072e04f41c581f30755011e09d809680833b445438029044a377c6a08dc9184e050c5428001152233fc0a28275094a2a0c0d4817b00321c0c573851d14fa130436884d7008e2a0465884770e6e056c04d844101fe166472d88ed12021abc020842d0ba61eac51f80bf1141011e5488031151e0bec7688a87005208946ef8d411b92309c0a18a85000233fc0a28275094a2a0c0d4817b00321c0c573851d14fa17743e98e5b00ce01d4418804700822a3407f81330101019e53e8a8700021474541802915222a1457381a91cb6019c02e82d509823b441128ddf1a823724613814319fe051413a84a502f6006438186a708be387428884ad0112074451f8c3f00e603340204035951a3ac413f84b90d5a38c403f4031950e0004541851d14fa2a2c01887c700e900c601887c7150d00c65438e1d00e208dc53e8a8b00f2387403880291a822a0c0008a85152206a4613814319fe05ec00c87030a223b445478a8714fa2a2c74e82251bbe37240a28275094a1a9c22f813d150e08dc5738031013a029c18384651cb600d203cc02d150101d654388f501ba01d2038ca87005208946ef8d411b92309c0a18a8500022a4467f814504ea129454181a902f6006438186a708be29f454585111d3a0f1468a8ae70a3a0174033809b05aa0e0439b8cb3014e11947128071045e01e422c40719da2396c0384079984e01e453e407182c6198c0ae81db08c605c4038409d950e23b4480810101ba031a04dc4c1083d02662c580a8812f048404b400595160bcc54387c7012e11ac0098355013200142a386230c42093204cca8b027a0e5c0fa81670495025e4808a870f8e105411b875708f200141a7873e810726dc1fa4053950e1f1c080402d950e1f1c018402980522a441358a8e80532a446138143010632c40ad841107d22a1c0298a8315021d5461f8a7d0e6e1434000851d1b922a146a080ff035206c40d782751ba633fc1c38d1508022a2c1e280e30846109c1b68e5b005a142c5478ed1026a0bec1ec8cc5022e064c1e98459075a) (ReplayFast.packedGroup 6 0x25c71c866303de12e403981d5052a01d43848653011e0b541d680cf08ea192c15f840504f609e40cc824881c72a1c23a84850a9e1a741e440d1950e26c428440b1950e012c4d880e901621c5c53f8a3f0b7a2a3c54882fb029a2a1c1fc80d101c602944e283aa81c71a1c02540e194fe150461f8d410935029606780a481a31c5c53f8a3f0b7a022426b851d0d3e0e9407085428183239c3c9883103be10cc06084750c9600c406840b1951213cc47387930a8e1734182873080f735043818cff00f5026e6e48cc5078a345400581bd0032127416685450a52108c2938a87196202e439e8c2909a607a40f0809f00af15bc71c86630ca607bc1cf804f8e12026a025c14d150e013c02580571502038c54740579b92053402b8a8700222a2c027804b151e038c6a08cc5196206440e780b104ea104c1df805f00ca19442c58e9f1cb62a440d480ed14fe30f4079814d00ae0044248875f021503ce39e8a8d1d62011c0f187031c3633fc0558e31019903b6046821b035213c4134834f0ba9015e027804b150e03b402b8a8e81db2a0454780e389fe069a02bc04f0096015a06dc64f08fd015e0088831150e3a7c5458cc50f8e01f46e48d41016209d44188a8711ce1f1c08181a71962104c71883d3077e396c06c8e1b00ae37240588275082638c41df8831150e396c25980db151a3ac4614827f016633fc02380ab01c5015e61f873d19fe011c055870300ae2a34758827f0199015e4808a870f8e239c02b87ab138a1c842bf40e38e06033206cca9103520bec352829d054e0a940e483ea81832a1c47387cb0f1215ea025c04b151d01f604080ed059901ae38b8a7f147e16f426b8089074a12fa025c06b027a080c2158011198a0f1468a800b150e013c4738e9f1516372472d8a9105f61f1c3508ddf044a01f45468eb104fe20c41df80e3096e07d46a082c119fe09d427a81bd094a00c400c83930e0614ac3538c29010203fc2e38e31009502666628081059a03d46148099187d01f60358a8b15222a1c3e382fb027a080c215804f11ce20c4071805703ea00c427a82c080d701ac70d8dc9002233141e28d15001632c40c88a8107a603d42088401093a013c74f8a8b150e396c41883bf01e6013c1df806b1c3637240088cc5078a34540058cb103222a041e980f50822100424e8a8711ce3a7c5458e5b0e2e29fc61f854101ce1cf429484230182078426182e701b23abc13f87c7138a015c48087ab0e4235042bf801312ce112c07b813b00f903de614841b071a123c393866309f601cc10e829500ea14fc3298e311c7103ce5468eb104fe350438180f30d3238c406640f3998a32c40c88a8107a603d41ac80e7016630fc06d8c28819b108c06640d99b9233141e28d15001632c40c88a8107a603d42088401093a1c5c61f80e70a52108c1df8e1b150e1cf406081e109863a7c72d87c7138a015c48087ab0e420acc0428e310add030654083d3078a34542f98cff079d01ae6e48011198a0f1468a800b1962064454083d301ea1044200849d0856013c74f8a8b150e396c7188831077e01ac5468eb104fe08943e384ff12023504381842301822a4417d83f9019e0be414583910b2209ec13c81990e5a0fb439a82c105620ab420484030ab208042d880d9004229fa060cddf0d4e012c2e3869919fe1512035c04f10622a042158a87002228fc38b8a7f0f8e05b418689c500d6015c48087ab10ce219439085350b3e061432186bb06160d3c0db404b809611fc060404f951e013c2158a8b15220bec0d48a890d4a0a94153861d053a07242a140ad8c9e1bda027ca8701e61f1c1128ddf002233141e28d15001610ac6e48e5b120203dc71880f315162a4417d8a8907f210ac72d8101015a1cd451f82a5035e0f3475880911bbe2a1c1128dc9002233141e28d1500162a4467f81bd003212742528a8b04fe0bec70e8a891d3e350407e87030406041c28881f500aa13d4027808482032a2c13f80f3120238c454387c70856396c07c8eb115220f145458a870022331400680fd040604f41e181a503ea147427a859481ef2a347578a3f0b7a14ec3d58a7f187e09f4166806f06ce100424e84a5011a350438180f7198a2a0465880e707a61cf404340fd9bbe2a1c1128dc91a2a002c6a08275094a387474f8a8119620f4c0c880f508221004381851100aa021467f803681f32a1c3d5827d06ce2a1c29d8a7f011a16f407b8e9f1bbe2a1c1128dc9002233141e28d15001614ec61f806f059a100424e84a51c3a3504381851100aa0b9c545827f1962039c39e86990b8e1bdc04b8e390cc613ec039821d052a01d429f8cff011d03de101813d02720692079ca8b15220bec54483f9085603cc0568735147e0a9415381af151a0f3402d40f39b92004466283c51a2a002c5488a8b0d4232c40c88a8107a603d42088401093a396c0798e3108560392079ca8d1d5e1c5c61f80e70e7a1204211808681db30a40e28c3e810f38746a0869903c20f9c043845919fe0f3a043ce9f1c62387402a82e71516027c06581631c723b04761866306e2266435687450996194c04340e595222a2454582fb019e0a2c13d827903320a7420180d505f20e4420480f307f21ca442587d304fe37240088cc5078a345400586a11962064454083d301ea1044200849d1c3a3a7c5438e5b1a82)))) (q (q (ReplayFast.packedGroup 6 0x35042e181e51b922a1c0088cc5196202e41818c2908b203840038041007a030a024ca891c3613cc50e88e70f2620c41df80610b9a139402485b10d9e221444182c50d86070434a804c8093012449d8e9d1c620332026c13f093100ce101813d06ee07d427a40218b6200843af84df03661cd2011c3ad0e91006e011804b029a2a1c72d801b00ba00cc00d8023151e012c0a68a8701e62a2406c40339d3a03cc5448e1d1c622a3c54881a903c62a3418f8eaf05aa00441e98dc9150e33146a0803306260c5404881a7196202e40c88c29039e009405d80b304ea011c38180cd19fe02aa019cd41151e2a440d481e3151a0c7c757801107a637245438cc5053a07242a1813d196202e40c88c2919fe073c01280b303961a2405584510902033200dc04b00462a440d48a8f029a2a1c00d8063006605345478a910352078c34340339512287447382148037056406f84750182023428f8a7f0ebe006a011ca87009626c403680571d3a004466283c51a2a002c54783d3009605346e48a871cb6013402e814101e60b5470e80751d6200cc0a68e31150e0fec5488a8f151a0c1c26b8e9d0046372466283c51a2a002c6a082750ebe3ac45468a8701e6387436884d71522396c28e80ef044e33fc2df85b7037a174c00c87030846149c173805b1bbe144411287c70ade01f433180ff0d5a171c05b809480471cd404480230dcd00ce53f8c3f011a0b340378401093a00cc6e48011198a0f1468a806f059a1004543804b01e638741e9814d1cb638c402840339c6235041bb870319fe32c405c80e70846193c61486990a4e106c00380e103c20b9c04f803308c205c435684d1016e0012026c0571d3a2a440088cc5078a34540058a8f150e012c4d885a5029a372472d858500b229fc61f808d059a01bc200849d009a11d43258d41018203fc381851d02aa0f9c03b864b150e11d454889b10b4a022c058868680ef2a3475880b11bbe0eac3e38509046e08cc24485c7025626fc70e8419079211fc37b806711ca23ac0b18571010a3b0c1ba894d01260d82026c011198a0f1468a8059187e01bc166840100ae3a74025815900ee2a1c025815900ae26c42d281ad009a1a1a03bceb100ee2a1c4d885a5143a239c418822b06e6074c46582c680ef387454382d50c0e26c41e9810f1c623724662800b093a30fc1668a7f0a822a3c5438e5b11da30a431c83590a5203342f98cff031901b654480f30a110146662800b093a2a4416683fd01f6108c29382e719fe06bc0d88eb1151a350407f81e10ade193c33186ad016e01cc0ea829500fe17043298e390dee027c2e384591bbe0f3c028845a80b706bc0d88a8d151e016c03683cc80eb135c38b85bd01d228fc53f83a501120234195851d0dce09a403b40598b0a015c74e8a91002233141e28d1500162a3c543804b136216940a68dc91cb61c5c482875f09be2a347588075011a38c404d84750c9612146a0827519fe06f400c8703084602bc70e80c10162377c1d585110f8e08dc08e86a7025601a41e489bf0aea23ac02c856f0aee03ac042409b8096015c38b890509be38c47588a871d3a26c42d281590c0e0b543c8808f1c3a026a060c9b10b4a0ddc2f58407069e0922058ca8f075a0c1c0d881af0e9201441a78406815f2a1c47387930a46062446a85628137004466283c51a2a002c547804b1b92396c6a0827519fe06f400c8703019a1a642a2808100a630a2047ca1d106204441f1407580ea231c29840758022012c02b8e3100ea38746628c3d00de0b34200871709be1d7c4828e9d078a345454389b1029a372472d80e30c0e0b54662800b093a0b347588a91151e35040068703019a020e34c80ff06ee039a03ac4df0ebe241454389b10b4a287447387931062038c2dd83e280af2a445478a87009626c42d2814d05f603040588eb1151a05340258e31150e396c02b805d02820b540798075150e012c0798e1d1c6202bc0088cc5078a3454005814d1b92396c0078ddf044a07446148081004a100424e84a50a4e020a03acc3f1b92004466283c51a2a002c03782cd0802127470e8a8f15220bec05783d31a821c0c67f84230a4e020c28d809a80af02c47588a8d029a012c7188a8f15220bec0578011198a0f1468a800b150e26c42d283d31b92396c2c28031196202e40c88c29039e0094059840106b212742948423011e37240088cc5078a3454005804b150e2a3c54882fb029a00c405c8c29004a32c40c881cf080212741e980b306b214a4211858501623ac45468e31015e26c42d28e5b01a201d40a680d11c3a2a1c5478a9105f600c405c8c29196238c405783c51a82015c463853080af33140128191039e10041e98d1501660d642948dc90d320f9c005849d084616140f08069187a137c3af8905150e26c40a680e305aa372472d869903c2015c68a8dc9150e027c20d8c5518a61f1c2bc85d8811f29fc047807481832a242798a1d0181020e54382251bbe37246a0870319fe14442a2856f0d32198c2e381ef0dee12e471c80730ca607543848082801f2a441fc8a8f05f60eb406782bf071609ec13c83230e5208340cc8763001e16fc01040f3943a239c3c985a6811f2a1c4d8850880eb023470e801107a632c40c881cf1a2a0d645478a91078a37245438d410d3233fc1f381e1079e01a422c838d013e) (q (ReplayFast.packedGroup 6 0x64461480f50166045c055845907ce0e3402080670516003c1c5827b04f203841c88199007a0a7416080790812028a004ce9f05160e2c3e9827b04f21a0c1c8872d0332212c069829d0582039420480a311ce11246a08011198a000c5488cff037a00643818dc9078a3454658819115020f4c07a85450d320f9c00582750846109471880131cb630fc39e83cf08b20e3402080670ade0b9c3318035007a027c0708e1d185220c409d85e30071001e212804507720dda001ca8b151e000c00b86868007000c54380090a7629fc0468a9115162a3c212800700660052004ca8b151e002400b86868013000c38b8a7f011a2a2c5488425000e00ec09e8377005206bc0d880230d0d001e6a08011198a000c38b8c3f00de0b3420087031b922a4468a83c514fe0234212801f07ce002c13a84230a822a2c18f8e9d00262a1c72d8a81196202e41e985551852106c70e838d0082027c033816305ce198c27d807300120a54070802a80072a340018017151d000e5478003150e001c1128ddf1b9235040088cc5078a34540058275094a004c0028e1d0f8e00347588e9d15162a4472d842506ee01ec3538511003609c4614808101fe171c03386f705ce058c3318e311c7200c200dc007150e004c0028e1d002233140068a91084a01ec2888ddf1b921a9c1128d41078a34540058275094a3ac474e8a8b1cb630fc00f85c700ce1bdc17381630cc638c471c8030800b24043e388e710622382001ca87000e08946ef8dc91a82004466283c51a2a002c13a84a51d622a3474e8a8b1522004c72d8a81196202e41e98a8f032230a407a8425060e0094059840106b21c0c67f86990d4e045c2e3845901b6019c11782e7007a058c33186ad016e000c01080268007089472d8a7f187e150423e8003000a38c40cb4007951a001c00b8a8e800f2a3c008800d1d622a346a08a91002637245438425060e001c0108cff004e00b41bb40079c622a345488425078a3454008800d1d6235040098dc9150e396c6628a7f187e0b34037801f08021c0c1f380070076077413c867e800f35040088cc5078a34540058275187e01bc16684010e06108c53f8cff0a823a745458a81196202e41e98c29003603840038041007a019c71c816305ce198c0184027998a0f1468a800b04ea06f400c8703084638c45458e5b150232c405c803f15162a044d885a5120a137c50e879301e620c4187808f0642056406f8027018a1a6a01fc3d3032230a470e80f50166045c05583e708b23a741c6804100ce0b9c54580ad019638e40b18ec10cc60272018c085013a3b0200bca91060e03c2009ca8f002e004c540814d034e023428f85308047008c547402f951e0bec018402d877219fa00bca9100262a040a68017003b2a3c019808d007d005e0088a870096011c017814d002632cc0c88a8f150204f4183802d002a3ac41128ddf1b9233141e28d150016104c200849d094a080c72d8d410e061a9c718800d0582029c67f85c708fe019c04b866303de005c02e80f305aa387437b8e390ca61c2426580730092075200bca87044a377c6e48011198a05340258013196606445478a81027a00b420984011a821c0c353847f012e0f1468a800b093a12940338e5b0cc607bc1018015001a07d475889010f8e0eac0188237162a1cfc74e8241082e014c00b80850d5a16e470e8c2914fe30fc24a84cb0dee03842a0801d1c7201c2024c0bd0529005648087c701d202a451f80150471011e547802f00262a0409e8203029a19fc13d8279033206740fc803f81920032017c687009500b65438081059a02646148c3f0e7e0744029401789be124472d82e7150e1f1c1128a8f078a34540a6802d1c3a1bdc0b18663010a1ab400b84cb00e6075414a807f0b8205c41178459079e02cc0868c28805b240454387c711ce03cc05781cc803f0b346a08082803734546628cb101720a7a009c01f0096006c2e18a8f150e053472d8a9100263a740178c3d007e007c5488013150e1554544814d0352012c00d8a8f03c600b201fca8f152206a454681e315120efc70d8eb10022331405a806f059a0f4c6e48d41001a09d40d38cb10e7a011c3818e31019a33fc055402f83fa03b2009c01f152206a4025801b150e26c40a6802f151a028454484f311ce1e4c3e385cd002624ec27482ee805f019402f8a87136200bc5478a9105f606a4206802c805f2a2427988e70f2604bc2e684ec803f004400d864700961bfc7588013198a079468a800b0b862a3c54389b107a605346e48e5b152235040068275006632c405c81911852073c01280b308020d642408699009200440a68a8f00362a44323804b0dfe00340198cb10322073c1e98cc5150e02e46148025080234540598359090237246a081e50d320f9c005827508462a341838eb11cb600840268a8f029a004400d864700961bfc5468a91060e008453f8cff0a8230fc6e48cc503ca34540058d4104ea003475880130b862a1c4d883d31cb6253c4a88e31009e2a441fc8a8f01aa0c1c2d2800f003e0eb40678a7f01720af41c5827b04f20e440cc83ed018209240178409080600fc321856701ae1842027cddf044a0de42528c290102009420087030d4e18e41ac8699031a171c22c847f012e08bc0348663007a07bc71c84b90006013a026ce9d151e29fc67f8541187e) (ReplayFast.packedGroup 3 0x1c0c28880091b9235040088cc5078a34540058275000e377c5438225094a000c5468e310026001470e800d152233fc0de80190e06144402a84250f8e09fc7588e5b040604f41bb803303ea1474017805d0a6e0b5415c807900fa010c37b400981fa3724662800b04ea377c5438225094a387402a8a81196202e401b81911852198c0e78117016607bc2a285f30972171c03980dd0e1202fa003ca8f00062a347188a9105ea00341fc8013150e10941d680cf000e00246e48d41002233141e28d15001609d4006800315222a3417a8cff037a00643818423084a033c1d68e3104fe3ac40098a871cb62a0465880b907a6))) (q (ReplayFast.packedGroup 2 0x2404002800901f1002e00880070e2e30fc5478d15078a37246a08a8107a633fc6628cb10e7a01bc16684010e06002c13a84230a8a2a1c0098e5b1d5e1a1c00280868013031c00a4007951a001c00b8a8e800f2a3c5438013000e001470e83c51a2a000c5468e3104fe00447588d411cb6331467f81bd0032) (q (ReplayFast.packedGroup 1 0x1e003800315222a1c38b8a7f011a2a3c2128009003a01ac0174009950e001c0018a8f15221094718871714fe28fc2de80131cb62a0400580a50f8e) (ReplayFast.packedGroup 0 0x5428a830002000c5448013000a2a1a001ca910006001c547842501b1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008808000048080000000000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008808000048080000000000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008808000048080000000000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 175, 183, 186, 207, 215, 219, 234, 242] 0x4040008808000048080000000000000000000044010000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437831) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x5a034)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf7de825a)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x114a27)) (.fork (leaf 0x2022043c861) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b324a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e440879)) (.fork (leaf 0x15229c52889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10e615428)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x122814)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x103e00260)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x129822)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac738e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1378be)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61cc31853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14620c11803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfedf625e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15626c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe35bf37c)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x113e2043e)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021e434839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124818)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x109e0c264)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16625c49883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b8a6)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb7d68236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x121e3c272)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce38c63867)) (.fork (leaf 0xf61dc39853) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc4581300)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2102202402803004)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe05b9370)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be35c4f897)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f891) (leaf 0x151872))) (.fork (.fork (leaf 0xd219422825) (leaf 0x106e06262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12a8a4)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11a804)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11de34270)) (leaf 0x1141dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 3 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c54869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcbd9031e)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2844f89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1308b0)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11318d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe65c5250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c668cb)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1368bc)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac738af)) (.fork (leaf 0x104a07) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12589a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10c611266)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023e470881)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf3de0258)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbcd722e2)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x125643484)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x6a054)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622a452889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x110619268)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x15a29416825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea5cd252)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc9d8c240)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x1b626c4981b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xffdf825e)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe45c1380)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba354668c5)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x114e22442)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd8daa248)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10ae0e264)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16a2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf1ddc256)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13a844)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [73, 109, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61dc39833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644a889) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfcdf225c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c59873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13583a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x10c177) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd55a3246)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15629c51883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1328b4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a22c448889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee5d5254)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11fe38270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xea1cc32855) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xcdd94242)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e26c4b81f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x102dfe260)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe75c7250)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x117e2826c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1de39c678af)) (.fork (leaf 0x1021fc3783f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdc5b124a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x87)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d88a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x10116f) (leaf 0x13b846)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e80c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x5d03a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x2023c4768d1)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1348b8)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x131832)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb0d5a2b2)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x120810)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xff5f725e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2444688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe3dc037e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x114621440)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd7da8248)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba15426845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x153876))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10a60d264)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x1a62cc49883) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf0dda256)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb8d6a236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x122e3e272)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11f80e)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22644b889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfbdf03de)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12781e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd45a1246)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c48821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10760740c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xed5d3254)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11ee36270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x121892)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x420740c815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe6dc6250)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac668cb)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021fc3d86f) (leaf 0x142854))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdbdb024a)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ce12422)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x85)) (.fork (leaf 0x16e2644b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf4de2258)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbdd742e6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x126645274)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c71867)) (.fork (leaf 0x1e61d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc357f2fc)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x73066)) (.fork (leaf 0x110197) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722c454889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x110e1a268)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x105e04406)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xeb5cf252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x138840)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a473869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcad8e240)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1005f93f0)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1288a0)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de39c678c7)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x115623444)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133836)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12c828)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbbd702de)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x124e42274)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758723e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12f82e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11361f26a)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4346)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c629c51883) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10960b264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13625449883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xeedd63aa)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1398c2)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d638c6586b)) (.fork (leaf 0xf21d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xced96242)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1035ff260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc8250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1be36c6b8d3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x2022043f879) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x10314b) (leaf 0xdcdb224a)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2bc53827) (leaf 0x185703604))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d8aa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbfd782ee)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x128649276)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc157b2f4)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf85e925a)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023c4778d1)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b3364)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a453889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x134838)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca15422843) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x103e003fe)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1298a2)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc29833) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc8589310)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfedf63ea)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe3dc024e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1de3ac578ab)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x11462126a)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1161ed)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0xd212422809) (leaf 0x124898)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20230440841)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x109e0c416)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16626c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf05d9256)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb8569236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12263d272)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe0dba24c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f891) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x107607262)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1a224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xecdd2254)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb4561234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11e635270)) (leaf 0x1151dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf21d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x121812)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4d81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x101dfc260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5388)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c668cb)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x116e2626c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12266)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x5)) (.fork (leaf 0x111195) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf45e1258)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x125e44274)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c718c7)) (.fork (leaf 0xea1cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc357f23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x72064)) (.fork (leaf 0x10d197) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0x18624c41803) (leaf 0x143856))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x110619430)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd1d9c336)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x105e04262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeadce252)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb255d2b8)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11c63126e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9611421803) (leaf 0xca58d240)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19222424809)) (.fork (leaf 0x1b626c4581b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xffdf83ee)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x128820)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be35c678c7)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11562326a)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b452825) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10ae0e41a)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf25dd256)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba56d236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a8c4)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [69, 109, 13] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc6d8623e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfcdf23e2)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e634c59873)) (.fork (leaf 0x11e23445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1358ba)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021e43b859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4246)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16629c51883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x108e0a264)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xee5d53a8)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x139842)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xce595242)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4781f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x102dfe3fa)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1111f5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe75c738c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1de39c6786f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x4e01c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbf57723a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x10416f) (leaf 0x13b8c6)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61d439853) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11e88c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023c4748d1)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd159b244)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150870))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1318b2)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x12223c46889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb155b2b4)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x120890)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f73ec)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe45c124e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x114e2226a)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd85a9248)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xda19426845)) (.fork (leaf 0x16a29451825) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10a60d418)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x110a1f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf15db256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb956b236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12363f272)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61dc39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11f88e)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfc5f13e0)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x19226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12789e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd4da2246)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x132834)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xeddd4254)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11f637270)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d439855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcd593242)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba1540e815)) (.fork (leaf 0x17e27c4d897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1025fd3f8)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc638a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11d80a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x126e46274)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61d439833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc3d802fe)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x79072)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe05b924c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4c821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x106605262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12a824)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb355f2bc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c64869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c4d88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce19431823) (leaf 0x130830)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11218d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe5dc4250)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13683c)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3ac738cf)) (.fork (leaf 0x102a03) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12581a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1338b6)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c8a8)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbc5712e0)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x125643274)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe618c29833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12620c09803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfe5f525e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13623c45883) (leaf 0x144858))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x113e2026a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd65a5348)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c62cc51883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10960b414)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x112a23)) (.fork (leaf 0x13625c49883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12b826)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x12163b272)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1035ff3fc)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc838e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13783e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de33c5786f)) (.fork (leaf 0x2022043e879) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xdcdb2362)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15687c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc05792f0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x128e4a276)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d9e7858ae69ecb3c2c5724f639e162b8a77ecefd15993d8677e8aca9ebf3bf45644f5d9dfa2b1a7adcefd15893d667848a6a9eaf3c245344f559e12299a7a9cf0914c93d4678a8a489e1f3c3c51c4f4f9e1e28da788cf1114553c167888a289e37286c78d8f0514193d3678d8a089e9723e42844f4991ea13c27a3c8f509593d16479810c9e8723dc0424f4191e601e279fc8f700a13cf6125890a9e7724344648f398d46205a79bc7531e6b1f643d84f338bbe26342ee4f318ae21772797c5e10ad216fa796c5510aa6246a6f6cded1dad3cae77084eb0e96139a794c0df11f93c9e5ed8ee517b93c96567856b15a13c8e325864d0c9e194476e87330e6a246a790c903043615ec31f4f1f9006201476c4f0191fe17042df86f5050200fc47d4efb82ba17026e2c907050637141454efd95823b8c5614f0b95be2b84783c57d0afe240c08f890c9e072b3c4a48ad09dff2bec57e8f0d8276166447f4f1995da3bac5774f13952a033454b4f1d9e3a2a9c54a8a971e263c7478b8f09154e3c6452d8a6b14fa3c745548a85151d3c4e537894314e13c6654b8a9514a224ec5294f1d9e3a3c647848a6d1e2e297c7898a4f1e1e28fc7868eff1e063c1c7858efd1df636746cd89ce9df73bec4ee4efd9dfa27aa785cf0b13e93c1e7838a029e073c0c5094eff9dfe288a786cf0d14613c667848f171e2a3c3c7888a81150629bc5388a6b14b629745288a53149628e45158f191e0a3c045058a0d140e27ec72c89f89e33286c50a8a1701aa3c6278eca8515253c6e78d89f71dbe27e278dcf0113f53c6629a88fc9e1329847748a629e2f3c547898a4c9e2b3c5478b8f091e0a3c0450e8a1f142e282c5068a0713f6395c4fc4f179e2228b278acf0f14753c4e7898f111e1a28ba789cf0f14793c465128ee7144d3c3e5198ee114693c3677f8f0914413bfe7818eff14213c0e7838f0314013c1e7858f0713e53c2e7858f0d1b3636644e64f0d9df6276a785cefd13d13c2677f8f05141d3bfe7818eff13fd3c0e7838f0313e13c1e7838f091b32365c4e54f099df62762783cefd13cd3c1677f8f0113f93bfe7818eff13dd3c0e7818f051b2e36544e44f059df6275a781cefd13c93c0677f89ed1e023c0c6c98d9113893c0e77d89d29e033bf44f04eff9dfe3c046ca8d93138d3c0677d89d49dff278c77ec8f713bd3bee47989d09df300244c2800a9def00244c1800a9deb00244c0800a9de700244bf800a9de300244ba800a9ddf00244b1800a9ddb001449580069dd7001449480069dd3001449380069dcf001449280069dcb000449180029dc7000449080029dc3000448f80029dbf000448e80029dbb23e447a89169db723dc47989149db323d447c89129daf23cc47b89109dab002c47880089da723ac0054ed191d2002a767c8e100153b36443800a9d9722140054ec99106002a763c7f500153b163f9800a9d871fc40054ec18fde002a75fc6b9000d3af635b80069d771ad40034eb98d66001a75bc6b1000d3ad635780069d671ab40034eb18d56001a757c6a9000d3ab635380069d571a140014ea98d06000a753c68100053a962c780069d4716340034ea18b16001a74fc589000d3a762c380069d3716140034e998b06001a74bc581000d3a562af80029d2715740014e918ab6000a747c55900053a3628f80069d1714740034e898a36001a743c519000d3a1628b80069d0714540034e818a26001a73fc511000d39f628780069cf713940014e7989c6000a73bc4e1000539d626f80029ce713740014e7189b2001a737c4d7000d39b626a80069cd7134c0034e6989a2001a733c4cf000d399626680069cc7132c0034e618992001a72fc4c7000d397625080029cb7127c0014e59893a000a72bc49b0005395600384990009394e00384970009394600384950009393e00384930009393600384910009392e003848f00093926001848d0001391e001848b0001391600184890001390e0018487000139060018485000138fe0018483000138f60048481001538ee004847f001538e6004847d001538de23c80089c6b11dc0044e3388ea0022718c461001138be22f80089c5b11740044e2b88b60022714c4010011389e1ff80089c4b0c940044e2386460022710c2690009387e13380049c3b09940024e1b84c6001270cc2610009385e12f80049c2b09740024e1384b60012708c2590009383e11c80009c1b08dc0004e0b846a0002704c2330001381e11880009c0b08bc0004e03845a0002700c22b000137fe11480009bfb08940044dfb825a00126fcc12b000937de09480049beb049c0024df3824a00126f8c123000937be09080049bdb04040004deb81fe00026f4c09b0009379e04c80049bcb025c0024de3812a00126f0c0930009377e04880049bbb023c0024ddb811a00126ecc08b0009375e04480049bab01b40004dd380d600026e8c0690001373e03380009b9b01940004dcb80c200126e4c05f0009371e02e80049b8b016c0024dc380b200126e0c057000936fe02a80049b7b00a40004dbb804e00026dcc025000136de0028023000d36d60028021000d36ce002801f000d36c6002801d000d36be002801b000d36b60028019000d36ae0008017000536a600080150005369e00080130005369600080110005368e000800f00053686000800d0005) (ReplayFast.packedGroup 6 0x3d5453a512d9eaa3d5c53d4f559eaa44b48978f0f1e2244ac78d512fa23e291a896d11514ad44ae50a84c5142d44a65e68eef179d449e6038eed1811449660a86dd182d448e66787df1999437e4858d35216e34da815c90b2056357c86f8d5ca05740ac4874f519afe3bdc6c051219b0e3be46c44f599eae29fc7ac91151e2e296a7abcf572242447c7a85121a22a296288fca411202290c7ed88fa9dff3bfc482511d97f21a945fd511b837e240a88ccfef1db21b343d8511792160ca47ec511594a23f945295113988e316c62e8c4d189e31044b88c38a2233b74887cee91db544362b885daa2171a3437f5109a1be222c21751078c9e19347d851058e3a43f2881c849136e210a880c621120143fe68a83931a2d43f63918edca1f70b1487cc71b120d43de68a83871a2d43d64808e9b1d2e187274fc9011ce23b7474f8ea30c3943ce2ec90e921e339c476e50ef8eee2422876c619120143ae0cf8918a1d3175474c85d8a1cf0b1c15f8edaa1cb19c42ba85d4a1c72e0c5c286631201438642189a31095437e21d890aa1bb10ac48750db921e23243fb889ca1b323fc09c83c702c5435e2dd88fe9e1b3c3448250d5920e0a2c6e2890b06ba0d5470f8df71db5434e1de83c512314346351878ea19f046c0df50cd8d9e1b5476c50cb92160cb41ab90c986fa0dfc76d50c7814a029c76b50c58e621cdc76e4e7f91fa151473f8540a1873dfc14250c18ef2242285fc439066610c27fec78f1ffa1e1285ec85710b6242c1248282a1771eac3d68edca173242c85c8331108142e642087fd121942de1ea8859120d42d60849000a167242c1bf810906b142c6485837f02120d6a857c905042a42b60988fc0a157102c2038ff2a1530ddc4a68370a14f1f5c3f0891aa14b039476e8eed1f21428e5c181d91709428663a876918ed3fbe3af8feea13f1b0c76c502b9aba357c81588af121142762ee89890bb5426e3d487a31db9426634f890ca12f00b447d50958ff61fe476c5093966a2d2a848c5931f8d423e46487590d3e42363c789910f11422e07188fca1131dfc4844ff78d4621e47fb50478656411a843c78f13261e32842c69f1db1407645f901ca10707a448250818732246283fc8fd042a039283ecd471de6352283dc95b03d141e647e820f01c93ff67418ffca0ef24141069014a0eb0ccc21750738d7e1ee2838cd151a2e20bc4188edca0df23f4836c21d01c941ae07288fca0d33b74346877ea0cf1f747df50658ce219d479450638656242a830c8fd1272037a82fc597108d3f967f2850511f941766388c86a0b7165c43b86c11089416666c8ef119b5415e43b884ca09b35a4826505591fa085406f505392e610b2828c6471205413e1998426a047408c6b9504da04635c281bd0371211412e2c985771fa14126338867d202a240a823c439085d411640e890ca087241c75c8ebd0ded40fe48181b5207e2402820c24d121540fe3268646a07b23fc2dd8e9f0b7140ee486881913862072813c8c9204d40e634a878ca043235c810503785ea25a417b50358bc61772819c5bb2063178c2f3891aa05b3bcc816502f9a2a0e0468b502d87760de41ec8402a05735742208d5ea0531c3c4c6870ca04f1a8c3c250258f4a246a811cd6d1dea35ba810c57b0c7940463ad9010a03f240c3a98fd3119a3f543218e9b1db94076463891aa037182c3048ed8a0331afc7f850178fb21e3280ac90503523fca809c597109940463ac8ed8a01f1f8c3da500d8baa267c2eb500b8e2a1c5c48d50099d163b72803c8ff0b72267c2db5005917a231448d50038d361c12800c35912d20d6a7ffc78d137e1e1a7fecebf1db93fee5c181cf17093fe608e83e503013fde38389b10e093fd60f589049f0f3e1c4844ff383ce24127f8c7530fb21eea7f7c75d1db13fb642b859710ee3fae36088449fd31b1c4224fe79dea118a7f2c0830a0e240a7f1c905042a07c27f0c1f112093f7e214890e9e87240c2838f429fbb09c41368ed69fb701dc27789089fb3242c1aa835d1bee0df476d4f9984ea3e627ebc3e507ce17527eac7851d621e2a7e9c903119a18f27e8cee30c0a15942b04fcf823a0db27e6c90f0c0a3f2e456889e9f9317cc2fc8f9c9f8f15dc2ea4fc59dc615942cd85609f871a7c3c24fc183e2257c0f54fbf8f1a26bc3c54fbd91921d043c24fbb9f7624640cd81850bad3eee0c4819f0bad3ee6455885f11d93ede332866712353ed638489ad0e193ece3ff88011db13ec638c87131db93ebe482846d036205240f34fad8dae21bc3824fab8872109a7d4c90709521c6437e4fa7889a10927d2c7d50fb6246a7d1c45111ba240a7cec7951f393e863e287bf12353e7e48688c10d3220a440c4f879f0e1df47cec7991db93e6e41a85d89f3309cc76b4f979206113404081be9f2b177c4cd85d89f27113422786429f23039c0748eda9f1f22dc456842c9f1b1cfc3a18ed89f17240c0e4894f03893e26783863b010211540df4f8792121de475b877c9f0b23ec1898073017d3e0e47d831300ee02fa7c0c2cb05923b5a79ac73d1e693dfe15882b71db53df677082eb05b201ba7bdcd8f1b3d3c9e7938be69ef33c9c5f24f779e4e2f8a7bacf2717c13dce7938bde9e333c6457c4f719e322bda7b7cf1915e93db678c8af29ed73c645784f0b9e162baa7b4cf0b15d1)) (q (ReplayFast.packedGroup 6 0x33527a7d05919c1447e88f912319a1447e82c8cdc9ebb3d7488f911d1809447e8938c129ebb44946104f659eca3d7488e8c029ebb449c6084f65a24a307a7b3cf671eca44746004f65a24e303a7b3d12518393dbe7b78f67223a2ffa7b3d12718193dbe8928c1a9e4f3c9c7b7916517953dbe8948bd89ef33de47b7916517913dbe8948bd69eef3ddc7b79165178d3dbe8948bd49eeb3dd47b7916517893dbe8948bd29edb3db47b78f5f15ae3d9a7b6ceff1605445688a8f6d1eca3d7456a51159dfe2c027a9cf53222a447c7a78f051e9a44aa93ccf0f11f549de6618cc124ee330418a8cc2a4ef1f1c4844e019c0a242c771890d1c0238341aa836d0ace3c1c2b05275920e23ec01d80c1017e0a0449a90e6a14b140c47e8fe509f64292939c44d08a2434448652719dca1b3434e8686a4df241409c9132a21b17848864feb90ae3faa8a9c90b116222b48a9835ca4db3b8c1978107020549ae770809d010201ba83ac90f087241d285ac90b06fe42d2934cee504820cb411d52679dc604fc08c81029df33be447750439192243446688cf1f9e240a81fc1a9207d3cbe79788fe9e43083c790512f9d72241c75e912f208549963d989950f75498e482908312a607b2930c9010c46263c310525f921e10bc4af8428a0c341848455001a002242a825c80120954976216890ea4b710944875259885e243a92bc36d121949563228902a4a7190448152518c3e2402927c61d120149363118900a497190c48152498c7e240a923ceef0cfd49162e088fea4870bc448452419dca1a1a91fcef3111148f640c890ca477208448652399036243277acef511c548de77686baa46b205c4865233903e2432918cef708e548be06188faa45b3ba4290522b8ef624227a5cfe51e9548a6772823aa44f1df448452259dce136a911c6ff120d48861aa890aa43f3b8c081521d85de242290dc2f31211486617c8908a42f3bc419352159dd61642909cee100dd484605e88faa41f031c47d520d817e23ea905c0c111f5482606288faa40f0a0c48352059dbe00aa901c281120d4806776826aa3ff0d7448551fd86a6242a8fdc359121547e61ab890aa3ef0d6c48551f586de24328f9c377121947c61ba890ca3df0dcc48651ed9de6100a8f5c16911fd47a60b188fea3cf3b9c03151e582be23fa8f1c16511fd47860b388fea3bf3b8c2b051dd8386240a8edc1c5120547660e08902a3af3bbc11351d5838e240a8e9c28b120d47461448906a39f0a1448351cd8b7a23fa8e5c5b711fd47262df88fea38f16e447f51c58df2241a8e1cef711d9470637e8906a37f228c48751bd9df223ba8ddc89d121d46e630d8900a36f229448751b59142243a8d9c89f121d46c606e88fca35f109c48751ad83da24128d5c1ef12093f067e08904a353151c47e51a79dc2139a8d2c54111f9468e2a488fca343150c47e519f8a8a23f28cecef908f5466e1c183891231466647f859710ae16f28bfc8ff0bce21742de512f93661bf2787c03f007a241c25588fe9ebf3d7c7878ab5156e2ab45558a8511f603bc47e8a9515362a248978a6f0a4e29c2787cf0f152a45fc47d8a85151244bc53780a314e1465e64f909b194146560b088fea32709dc13c8ed6a32323fc86b903d0bf63e727dec6a31f79463e3d889b30f6d463659785e91661462e19b8ed69ff33be4235847a9b7f372c6df8ff8a313038447e4f318bc23cc2874cf9521d2179476e51879b923b6a8c2c871230721244da8840a25744ac50c4f0f9e1e2a7a815d02b1ac546068158d60a2ff3c3c550511fa23e291288ad11514a945f648380391b960a128bdc90109da45da8bcc6fb120d45de480864f0c3d45d61f683dd123145ce62682b9189d45c65c18653170945be480864d0ad2188a8b6cc9f0f3632828b5c0810fba23f270cc9070506386414251698bde067476e91679dda3b6a8b2cbc1226a2efa8b1cb9117262e0c5c28b7712c22dba8b0cc4d0e36313a8afc63d120545761438906a2b723ec05f893d0179456643d83e71219455e08e8374a2ab241c145892f050d454e1248908a2a3240c0e3911b06ea376c864510b9f62442c76e514f915622a448d514d921622b4458890904920d5280ec90f203a246c45488a0a29721dc8668840a2931e5c3c9891aa28f1d043a28fa79f4e243a8a2c90b048a0df41ac514389de450647d80c7125e030a89fc90b049210e41aa513d9206140c7e9513b87d604cc1dc5139894e1be289bc59b0b3a3b6289ac9050426086c481867911f944ce48281f9210544c648281f903d23c6e0d981b11dad3c4e28185409e1315ec2ea4fc790e23f1a78bc3050f36242278ac90b06660f041aa4f1d86e224327abcedf09453d662d0859f1db13bf648185730c9a1902785c74b0e8e3b6278ccc4d057a313a781c7b513761ec2896d12d1e063c647858f6115ba3bf47ac8f571e3a3c5478b8f09157a2aac55f8a6f150a3c4c5378aab148202bc47d4f13949229747898a7114de2ab45558a5114a6032c29688fc9e2729ac52c8a6914fe2a3c7898aa29eaf3d5c53c8a8515193d665428f59151e2a9478e8abe9e073bfc583512d96362c648968b091e062c2a896cf6115b23da47b88f119dfe2c127b0cf611e223c3c552912d1eb22a42788cabb1e1e2a7c54a8a9715722ab44a28aaa9e1f44b45428a8ca25f) (q (ReplayFast.packedGroup 6 0x4e148e58904a72f1a543c78ebb0e1d4e569c68f9d0f154e4e1079014a7233ec476e938f8d2a1c3a9c6c99309f64d3a734d1c71cd247229c5c85110aa246a9c4d13710854e1e280915ea33346649c2c99721ad4e0e4388f08a70323fc25488570bca435a9bfccfb1a1a347a9bec6a310de1c3a9bdcf171db54de6964928f20464a4c9bbcf71209a3d7a857d0af12094dd61bc8918a6e7399473791a0a15f07e485753718352240c9a38993266d4dbe3278edca6a74d4c486536d842e24629b5c20f11f94da642b93678b2e21c4422536596c22dda8e5d1cb239a07fc7868fc0a6c74d744d59362a6c3241c2549360a6c712ec43b870aa6c3215c9afd179135247029aec4bb10ee1c229adc4eb234d4d663719028a6af3afc3c6535589863fda804c8fd0a061e2c7ea900923514d4e1bc83df23e14d4632784fb24954d3647e87e726994d3e7ce8edd0d2a1e3a9a6c8fd0a06130c8d2534b920a3fcc4a891aca69339c486b5347920615bc9a2c64d24a94d0e47f856924c21934751890323923c3483b4e6ba38a39ac911506992123e1c7ce84ed20d14cde0d49337120544ee1e1913aa68313fc8d3533f87b60ee299ec5970b4644cc47f533b920a07dc1038fc0a67324140fb820523594cde2b7903ea66b240c2bd850311ae457a97ec8b725fa2422743d1b91d0e4402999c7290e4a246a98bd317120543f687e865f0cc24cca87ec65d0cc2198c32f90fd12354cce3938edca663241c1e3803b240d4cbe8ee894b23b54cb62b992549d933b0c48d8ec91d962112995c8672653213c425532791f600d407d920aa61f10e498751eb91fe47a44a391eaa5eb3ec432b92f4a64b21e4784532390d6179c2ec53218e0a1c2475790f2a63f129c7ab531d865e0cb476b531b900e243c1a287fd12194c668e7896723a145668ac83eb1e933b747d886970e1d4c4648493111e91442e8858906a62f13dc3279051133a492a98ad2fd087246d2989c32912154c4603b88faa61f4bf48d9518b866a462a986c20b043e2462823d047121d4c2e1219228a613045c90f530786860d0476b53058306061c76d5303920e0924980c3d3240d4bfe21c8430a15342a448652fd8882242a97dc031028e481297cc3190f9a242297bc60112014bd680586551f614bce36d87b0a5e34bc43e3831512114bc63e589069f731f1c3e1890711f60f1c01d91ce9e7b3cf434789069def1f2477b86671f71483e47d920f126e482a977c075245d3d3668c8f4ca5db33d468552eb99ea341a88fcce9198a447a974cca319694b9e63d8c94a5cb31ec64752e398a631a2970d12518794b7e6148c3ca24f30a46215129a252449a93ecb89173d4a165c48ba49eeb49ec5b94f7396ba2dca7b7cb5d16f13d6e7ad8b4a9dff3bfc5935283961e2c9a944ceff16414a365878b20a5174a2c9468ca4a5174a1c9458c90a50f4a1c9448c7ca50f45949438c6aa2cb44748b28c54a23b449488e8c3ea24b44949418f6f1ee62fc2892d12518554a0e9418f75250a2eda941d28125062e82940d27f25022e2a93fd27b24fe2dd293dd27b24fa2d7a93dcf5b24f62d3296ecee50d3a1c3c37286869eb73d8c7ad8b369ec73bfc7b18b229dff3dac77f8b10a5b7368c6d08edf00963f7401552d99dc2029403981a700dd444616387210e560afc88851698bd606648b452d78fda1f4a96ac88109614b4e46f88baa5a3237c27952cf91ce1432966c8e50e754b2e1118086a0570c8403d4f518642014a86fc47107f5445623781a29ec33d8454d911521be2aca7b5cf611ed63d4454e507da0fa40aa948d29120554a5683e9294a5934a4494a52c79a263492962cd111a494b0e6898d22a583344469152bf99de340295eccef19fd4aee65e8f04a573327465852b7993632c295acc9d195d4ace64d8caea56331c464452af98e6321a956cc4918bd4aae6258c5ea553312c63052a79eba30d2793cbab1e4d4a965d68f26a5472e045ca52a196fe2e5294fcb81172d4a765a98b68a5372d545b5512da25a2d0a7aad12d16813d867b08f5514ed3d865398a8a9ef735dc7bd4f5f9aea3dea7b4cd771af53dc66ba8d7aa5334a645954f11a5322ca2896d299225a2cb27b6cf6d16254a6694c8f111ee23da47af8f6115b54a667b68b16a52f3db458a4f7b9af23dea811cd6b204540ae6ad902aa52b356481551819aae4602949cd55230141f6699907ca52334c483e512b9a5e44aa947cd2d22553d366958f4ca24734a47a64f0599963c127a7ccc91e9d416666390592246334a82cd05919bd4a36646928b98f24a26633928798a2459661d911da24a309a7aecbf71eb93d965fa8f649ecf2fcc7b3512797de3dba892cf73224a449c5f6911d17f9449e8938c0aa24b449460c4f27977a3c9a7bccbbb1ef13dde5dc8f76a2532ed47ba4f73a50a3dcc8948bb322ca2f0a894d12917a14a165ce9283970e4a065b8927f96b649f65a4927b96663d6e58f8f639dfe2c327b5cab122293bfe86f8eff1ed63d8c5698aaf1eb53bfe77f8afea1bf2a647a8ca73150d3d4e5038f52a24328147a94f7b9ef644847a88d84a24344846c64f7b9ef6437c7a88d82a1bf44846c5507da0fa351486f8d3ca0fb41f46a7512ba256350c86f8d3aa25741f46a64f4d9e9a350486f8d389e9b41f46a54f059e0a448c66b4f05a0b2338a7a7cf4f2246) (ReplayFast.packedGroup 6 0x52749e393cb224a310a7b3d3c71ecd4a06a4e93cb25022e927b2d3c71ec94a9e9e392a69e2352747884f6da93a3db277fd3cb293a3bfa94cd49d25314a1e9e593c7293a4a1c647511da93a4f1c9e5911ca5c34f2ca4e93c725c13dd6a4e93cb1ee949fea4e93cb24fd45969e5949d278e459463454e5a796527494454e3a79652749408b9ea9c352749e58f5a9ec752749e58f629ed752749e58f6a9ec352749e58f60a4f752749e5927b16f14a767aa929ca5373d5494d52c9a5f24b2283ed2f920f94a5697c9294a2574be4895528fa5f24a3a95fcf25257d4af679292bc9e9f49dc7a74f05a4ee32fc78254df9e4a33aa820cf2519d93cf679e9041121153761d390b71089536e291875f0f61536609f81411dad535e08e91d4a9ab05240a58ed6a9a7168c8a554d1a2c62d5c5b054cf8cc2197c76e54cda956485c48c54cba41224b491753e18d3a4f82a64d22b1352489aa63cc4d2222313aa62c4c310f21c12a61c2570f1d530648382b7006e4742a5fc87112193f6e7ed8900a97b13ec3c454bb920a04d489954b99206232c2bd9254a96f24140a194b5841a46aaa59c905041e02848d654b1a79652747b1918d212552be48281f902723f82a56d1cf29570acc15a8918a9531f0c3d954a7896612947ab54a58c02240c0d5820d1fc1528e8b98c41184630b2a4dd02325264134a4d5249a49226948af512d8c0624029c4c857271152663608846a943149c9074f55a93a3d54a508b1d293e526489654a19e2244b2a4fd40f16113c96672931b19cd52764858acf15a252747928900a93b042c47f52f990ee34fa9e5d12111f54f1e9e393cb121149de47d927725f2241aa4dcd7d1ef552667b69298a92f148c27e91a6a92b2414050821527a54e060fc93810b2e23faa49cdd91bae48baa48c0a1026e517aa47c139291b0f8c1dc548b8fc6514aa44c525097a4c7aa43c8fb014e07e4017920ca90b4634585548387c6495a736c1371cd9520616e82d5241951fe7578ebb0f1951f60209097240951ee75b8ead0f1951e674c91cca8ef0fcc1f288449cfb2404481864f22ee39f49255475861a0c5c48c5473828605144215471a5e24992857c905014242baa37c8cb0fee229aa36ced91eb251ae29284bd1ead51a655680ef155550fea1f9232a8cf39cc72c8ed8a8cb148c2928ed8a76f24249db8906a70f240c9dd857b270e3d628ccc8ff0bca165c8cc54639db242542bc8fc4a8c302e405a9242a6a34d44481545f809639b2a2ec8cd11ba4962a2dcebb1d5e1e3aa2cc2e705da48baa2bc90f0ea651529abc8ff1db244dc2b28e689cdb00bc9024e639cc639b48d04e619cb2395c8d251a9a35239848d24eb39d664d5aa2ac90f119a46d2a29c87709863d64990545187ca0ee2a27c8572025513641f91baa8971a8c4115449a16e242aa23c2432881511643b84c30e09510e8bc8eb5238950d647f859728694eae76c8f590ada4eaa750d1b91d424942a20c25324514d16710830b1db543d6480890321ea4d12a1fceb3246950f648281f902723fd2799c5e10ade3ccaa1dc2bb1db550e62268430a86f020496c543591fe17842b48f2f130e4912744c07324d53a167428e811ea54e6e482820d27353a067408e8923414f8e46293e2a867178476e4e838f0a4e5c3c78e831db950c62f185d8a85f2334a16c5030f094b1e68792c726f250ae68f8d21205e340c68454298d124902a13c19127814b5e96b88629d0b3a1473e91a0a84b342468d5423970619645c25421a31a2ce2a0fc3cf282d50769ba8fe7887a3f9aa0dc9010c9e13b47a95419920219943259260a82f10fc918541598fe324c6534f539202493c4cb92509ec32a147b05121a2423c3c7a95413985a3102a08cb2f0bee2cc26e0d22f1b824832a07cb2f03162cc2a06c8ff1db64c1401a91eaa817399438254098e324d8aa03d375121950167ce908d1f7e1a6427c8edca7573c7c9d554038ae248cc75285dca8034f2422691b4a7ff243478e896b23e14d86254934926c14ff648088ff03fe4ec42b48ea323914fee3cc84f90f154fe667b8d08a7ef4e148e6538183fe07e49c053f59ee23d7a9dccf090af64ee29bbd02323024dda9f9cb2f0bde2cc29f8cb5916c14fbe01791eaa7db08547fa53eb89823b629f4cb830cb62e1285dcc9f217632829f3ce831cfa489a9f2d24b1d36457a9f1c8731df14f863459240a7bf082410c9374a7bb07fc0fc88ff10ae3cba9edc1a5034e3b5a9ecc2091fe94f5e38489ab0e154f5625c8708a7a724140fc81311fe94f46480864d2761416e42b905aa79f2cbc2f58b30a79b2434682902f2582343468f9378a7972fa48208beaa793232422a890ca5f3330497c8cc2a78f2fa479e8beaa6eb0dec9ba53c58f1e3a0c3c253c39706197c5c253c183fa07dc48c53bf8f1e1e2c34a84fb1db94ef64668503227a3a6c92553bb8af621c478493b99cc617729d2c64b27494ede34692231d7642229dac4c311f94cb6481864d26594ece7ed920ca76324040ff81f9220215a447f53af955a2aac07a80fb1db54e9e9d388fca75b085c1f7919ca7573b642b191dea7533b747ce86950f214e9e10a91b0a74b194448d53a3992e32aa9d0ce711cca177a9cfc071242543ce7278e4b1cca43ca9cec905042a4e6e0a18ff2a73309549144e679cce397c8d051cb91fe)))) (q (q (ReplayFast.packedGroup 6 0x1cf4ae0878b1cea140c3c795ab225a17f48d790dd1db225ec84c55ab8e7a02a4ad595b50e7a02a4ad595c12b62510c78d8ee51db2242ca3c925f1eb236ec787892d03fe07dc0fe81db11fe56f48c494631c6a501a6ddc0a9245d56d6ada94cb11fd3f1e48195bb0352148c29290dd29963e8c22688ff0f1e1e2c48685350a6e1a7c76c91371f8e242c83b8dbb2b85573e48795cf12064b64896895b21b6240448688ad280246cc8ec88031e0e047474f8e751ce64d04294878d11f641e4a65922f098a23fc0ff85971d4221dc34a95d31db93a7e78f8f590a4a14ac72d88fd20f255dc49987bb10ee1dd438287090bb61a5474f52d9ab9e240c39e92d91cf239cc9a090db11fa574448652d9ab9e240c48792d90fee3c7c486852526d63e2a96cd5cf1206243c39e88fb0152240496c94cb241248bc4568fcd11fe3c3c8db93c923b6423c99791dd226a07740188f07120e4cf43e193dd10ae4e82ae9c5e50bb557461078f8aab9f243cae786011201573e4879457115a2402ae6c8b52385572e34c93bb1db956b646b95ad1219572678f95b6ab8f241c1e491ff26ea1a8c48655c59f5a2432ae1d1af242654daa3cc1b32a6e242aa21cf0f006236e4017890720d623fc3e18857226a165ca2191991dba23fc481864d0ad251e492a55c191ae2434ad6890aab573b8473a8e7326821e2cad5922f11ba36e486e81db20d556fea7a9220ab7b47e48ff94f5216e471aa1cc1a9287142167d1844d0f1e229c4868605210956de45695b6ab7723f448181a9041e49cc8ed55b981524822adbc6012a5156d68d790dd12f63e8c486878f0d3e56cea318ed8ab6306a493990dcab5f1cf43d85211a41224fc908553786720cec76b508f9206476c8ee820f11fa51b4772908f2a6e3b5aab7c9012ade46e2ad6c8dd119a497c195890eab571e2c7df945d260e2432aacc4eb2ab1518e7228e410bfa518aad4c0ab015a3b5aa79d4f311f5569e47e91891262422aad2d2772579568e6128c2cab431b1c483559fab1e43ec48c559d9ec65384849940f16395656aca916d1211566e47e9189126641aa82ccca729bf537c65b9058ab332cbc0c98b30ab2f23f40279054a65f4cbc48154338bca50caacacc9f06163282ac9cdb51b664ebc47d55918da21f8c3d850fb989a43ec627558f989e3134161958da2c2241aac5cb0911fe2c748c6911cab1331344b88c4ea5d34ba479255878eae1ec284fc6c9213d56163f1958389861c229c7c7d9271d560647e87e323493eb63518facaaff03bc47d557da496266492952fda5fa2402abdc90d06fe04549ff55798b3e21c43fd8848aaef23f410791889e7321bc79c5575826a04dc76b54cba99623eaab9c8712ae33d64420556f934a43b2ab6d37501e603e48644e1d9c3a3b6aab5c90316da45c4ab4cb7717193dae47d8a851ed5559e947937fa0824dfa6ead2f111f6377c6ea803b2acd375648488fb1bbe01d401794cb1bce40dc7058dd51dad559e3e18906aacb3c7c36c92409df319ec77c50a3a1463fec48c4e17a4ae385c8f855638bc215bc2ee5561920219347a9555f9ace3e8c6b2555d920646a49f29008a04340844814fd3920614043058fd2aab71d443aa8ed8aab31d5428091a6aaaf0b2411f826d288155560a58da104ea00c49f455538062481aaa8c0eb01da466c7c8554f816e02e470c8f90a2c72e4c8b18b6d16ed4e868bc944327423b72aa6d1ab127e3fcaaa5c1a9035646eaaa4c7530fba463aa54c74929514fa676b90c72409508ea1193e91db942061c68918a1ff345468b90ff2101551e5c194cf1709551647f81f923d1550e483915d12ca473aaa0c9070782430aa7ad4f50ad623faa9fc09d013e3b5aa8ec3810736243476d882f2a3954f61878918a2fb38648be8edaaa7732ac68f8cb91a1a3d3ca9cd04119f554de08d890caa6b046c9ff5533921a0f9492b5531921a0f948f8552f9212091c90d552d9fca1e12a95c7d90f0954a646688a6a437242490c89372435549e08b911aaa4b243491d899b2471418602290609fb73f6c47d552391fe0f1c01d9194aa4300dc861c90704de430aa8fc8ad237154767738edcaa37241c485824921a9546634f9240a2333cdc3ec86d322313fde3ec8ff6aa2f240c8ea893923b9545648383132661544e47d803706264822a88c31329d5543e438950d8d8e513aa85c857109954267879006aa0f3f948454f3b90f23cea868c7d921a1541634f86a123e5540e01b8edaaa033fbc45354ffa5e21f0c92154fd8d864902a7dd13524a953e6084837f06bd53de7948dd9236153d6085890aa9e7028c29388fca9e330e462b8c5922c2309496f4e6b91fa4624830807f008a4322911d2231cd63aec76e53418a464d02a77c90f27921d4c8da512da25a06ac4814ddfa41a377c90554318cde50c299fc3bb267d53b65978b310332067476d54eb920e09241e09206a9d346546f991e8a9cf3c1c2bd8f1ca23f03ac0768918a577388476d504f921e10e48274f6b9ec23daca348a949eb712fc98f51d1920e480c4b791d0a5134bc43f487baa58f3bac76e52f992164be49635121a93a2c7447d9121150a4a2484994851eb54f3697c93cca6f34be49bc5291a5f24a4293bd27725753c967929277223d3d3697c8f4ca2474be48915059a4ee416294bd49d252d44a69e39128a24b) (ReplayFast.packedGroup 6 0x24248b88b57168a3194aaf916d191631d465994f3203629bc47e8a97120a2e6c3ec8ff10f8623ec5428907184a51a489090a9292a498c1be837b06f20dfc9e88f91298e508461c96252b2d448694c8a6f1ec24a5c5428eff173645c45b68b45257e2d445b28b7b17222e9c7bc95d711f64a749508f271eca2414632916d19164484afd8f73169e49f45b091292ad62e8c7bb8c2f188e444c89392a918de4abc64192b3192e569465592c12b8a54e46868d1f2b163134627872b272a4f44b115625863e0c749e05623a68e44d48d6558ba5322e6c5378b4518ae31b463f8c93194e537c67b8d091a3644ac83e902327ea41348c091231e9a349c975926f25d2562c97192e4a18b31348628c4ea6ef15a432685e12429508694c8b6d1ec24a5c95f8b5116ca2dec5c88ba71ef2575c6228c5b18de320c64b8cab2b8a54e46868d1f253a4a847938f65255a417495995a5258223fc584942129622d3c7b98b6324fa55ac8948ba325be3ddc9718c2d25ca31049748c5725d631b463f8c93194e537c67b8d091a3644ac7a6907d26ed4d8e8799362a0371494291901b1e3e229ab10c2c9121222b4480536b9bae566aa9ec31b2a79587e2bc91deaab31b1ca5455a1a16e0f4cad08842ac2b108c20e82c912123b94b0a859711fe556472e961f29e63c7c291936b1209587eadb8900aab32404aac8f58ac2b585447d536ba6d64d2ab0ec60128dd584eb09890cac2f1b447f856159c1e380c1648757083a108c20684172c2a2424b0b8900ac3714947b356198da23cd2b0bc9052b6e3c7c40291190db623343008f8f121653cc2928e5911fa083ca56939326964e8447f887729ba4884a7a9101238e5064328862710a221547d291bd1f421eeab0ac9090c1623ecb0a888d12162404aac934109d62414a7988fd272652b49d0956f29ea488485b83a710ee1b444225615ab6e2402b09c3f11f9d584685b890aa5332ec49d08baea57f4afc94c960f16494a6694c8b3cac1f2cbc59889591639547668a951d1a2d58362a785551db948a61279228ac171a9412987049f9f24342268fcea8bf04f4a2f560991f60c4c01d915aac0f06240c28918ac0b1e144dc8786ac07212c4d08840ac03240445686011ea557fe2d985b5237157f678d9537243d57ee59c918d2be557e664195f79a3e325c68695f599565714a9c55f396164a0c47f8b391676503c58e928ca0f7241483d8ff4abe324243e39226abdf19cc3f095ed91a646f29c9d39312093a867508edcabd7240c4658601265a4dbc92a55e9a9e63fbc3d855e79eb21752af2c4c32bb5578e89a820d2495578643b9012a04b1e7481255df921a15ec4389234abbb3e7476e86990f1d576e3388f089ecf1d4c3ee87b0a53f2414841894123554a8e951929f17062e145bd8b6f12c22db2820d5370872497aa56c1a92965424643c9090a6874d0c48050d3920e434ca5655bdab7a242a8a8d151121949de93b90409e0b3c1482052bd9e0a4af27bbcf771ecd3c467888b3ca57f4a6459f5041a0824afa7aed04119f93d967b293c71eba30daaeccf651865575e7b28c309e9f32ec7a74efba4f23beaaeac8dd08aa240a9d0d3a1040623ea9d0c8ff0cd22402a20cda9288147767218e3f0db655ca997c8fb01d254fc904544f90e21fdca2753fd83f24ff2a01d40312194dc68969370a6831cf42759340ab6f1d04adb4f399e72243277cc8751df153be22694eea9131654a444db981ae36e4068920ea8bf027ca2f53e18d7a4f829ded3bd1205511e1969446a5f709d497d5157921a11348ab508fa5fa22e2a31ce4928c5555e1a09556a1031d549a052c78e42439c39592c6a1ef345468b90f7210154761ce951caa9b553448254c9a9922422736c0a71cd93e2e2ff84e909ea469a9f1c7e527c54d7e9af8906a83f0c44a0f55d1921a384c70f836ea6334c644834f419fb63d02a10d42125074a5c9414e9fa26a3f02977d2ef11f5462647e807f2311571e48590b72b8d55662ff9558ab5f1f64ad752d9a26a083c924d2491205501e10789029b771b6c36c8ed8a8f323248db5443879e0f2448c55b1915a46d2adace2712314266487846d235d571665c8f4e9f9b243c4028fccab87130c2ea55aba6361fdc8d755af8da256baae0c141240b013490250bf87ae48c2adfc8fb00624822ad7c2e105be0b8c18582ff060e378c6f48ddd1bce0b4477495aea8834c1ca2055bb92160f2cae3c37923fd48be917890ea10b1304990522f8e8222b47e3c60128a956e63a088cd0f1557263a095c8ab9f4c74a238ed6a8a7511434d9452ab5f1cf4ad795cf11f656bc39e80a92b723f1c234846512be1eec909922f0f8607dc0ee93c1120e00c44859537210a104c8ed88cd2b8e1e3a842c1f72a6e497c7d195c70f1d3f1e48095b901521cf47e389010e7a421448088ad1e1e02a439e8edf0a4a3974add94cb245e2334adb860103fe07dc0fe878f26361fdc48586a5121a56f49ba844925fe3c6c3dd930b0f861dd448391b904fe56fa842d0850c0e39d473993410f162334add5085915a02a439e8f1f2b6e240c0d494cb11fe165c485908525fe42fc19594bf21713f1e7e38f0f01521cf4ae0878f0f161a9428188fd2b563b7c72e8e5b299648bc0ff81f703fa242cae181b31e36076ca9b9229231241ac92f95bd1c6a24cc9ba95c4ab57)) (q (ReplayFast.packedGroup 6 0x243430396a92c421a4cab256b392160924b5956a9921a5a9cb548e430c02181c3a98eb12cfe44b473b8eed1c9e39548db96ad2d065a6c34c95250f123ff44178fe50fd223ec48583c1066623f4137890508da52cc05081f703fa55dc0768f91016e02e46f7844b088a101486991ff049259f2b59c43923fd5ac612491d2ad5f00dc14656ad921a55ccb55c8711b763a44a1f56a990f21a5c36984c10e155a9e7578ebd2a495a9612491fcad472e0c0e98b84ad43075c5ab8b8516c255a2b4fc8fb00ea0c4ca654ebf841e04e40fc80a108da07ca758ceb11d7e5492b4ec20f014252bab4dc90d0d32549475f908cad335a3447e8a9728d23d8ab43c6d12d0d5a5e3c489bd0f0d5a5676c955b24815a4e86693d6ad2342347a58788ad1f3dacb46ca6f29e629c2b44cb6316ee58ba73bcead1d725492b41c90d2d0639dca928ebf120e5a248c2512da25a2412b45c4c30fce1c42b44ce7b29fa3d62785cf0b24c95a1e3f18710acf3575c6224e77920e5a0ca928ebf2cfe39dc484873d2cf939de4858439066639dc44d87572cf2241273bd5251ca6243475f8e7b120e53f473b88fb0d923904846878911fa18cc7a592cf0c1e5a1c2368904ad0f2414a56912d03f21834a2788fea9fb1d44a7e4e77921a3b647488871287d559eae295669cf739ec73b8788ad0b1b143658ed8ad071a64486568192f24372877c90921de26ec915567f921a240c2bd8871287d59f648487c3211159ee4829679a25a4262a44c6c9291159de8889028a4674e8494f5267a60e499a822d045135e48ca99ac9030ce24cd2b3ac90b1db6091c7ec567391f603a46e94dc99b92374ab38d4f52add59bea7a914cacdb31348738c4eacd7316c8898c4d189e58c461687212a8e59a67bb8b8d1745599e62692c7189d5996211841d2105598ea6f8cf6acc35194ac8565f91f623fc483831300760924a749274acbb241410781f91f823f84480912d1f955946b2891baacb7242c195913e9d43242c084837f23f945de8bb8ea0abf3041c9104de3a486378c90c4f79823649b27bbd2991eed3c9e94c92a316fa3c9c5c892a7174e4ab47bc905d2bae4acc62295a518b64b0463795f926f144a694c9128acb34a647bc52a5a5324a92b2bd2991e4d447694c911ca5c34a649705165a5324592b2ac90b08720cac8ff5653919a18048dd5651934e46dab27d12d1e363f2c480564d86262422b25c86f109559268c5964787820ee2b22c905041a3fcab21c7e32641590621b9230ac7f241423694b69ba723ec01a920eaae321dcab855298ea654a26e7cdcf1ba6446a9bfcfb509763d22957cc2d188e444c9548c6f255e320c9598c972b4a32ac96095c526fe4de27e5c90f0e923f2ab1ec8fd009e4e9ab1dc75323754d7e7248e450986579a9f8cb9122c645c49f854fb9fea41eca7d510b920e3ec488584a926bd58e685b931b2441574e25d95d2ac6f533c480539b91ae1404b0254b7920a52dc49f939aa10b1b4c8425635965e17ec59856338d2a1e5484353c3a7862402b18cc4d0e56313ab17cb8f16ae3dca9a6d34d0ce223f2b16c6d309821c12b15cd0306c63412b14c6710af61922a1dd4652a91547668a8d171062547278ccc4d189e3c64a1d5627a48a261c8e44f3fa44253d6a7a8900a0e71f0c8394f51a7f64d3a7a2c4bb0bca1762aafd2f10f864cc29cbc5e30bce3e92a8bceed1db937be481820f23b637bc88d4df19be247ca837c0b70172481a881cf9d2bba13ec7df558b92163c541e08df79bee47fa784d10d226a3c247ca89030bca083ca0288fcabb712f4aed5483a9062432b11c5e12399508647e890300fe083c83c8de523b55856486811d2a6541ce3ec90729c1f1034211841d0eae0b244848e031c0e382c7078ee52c2a240c3688f351fe253cc97887c311f65084b11958b2736498c83b8845108258443fb9103240e43547e788fd016e01fc0bd906eac473b947078e0b1c0e380c16489092c2a241420e842312061b4479a88fb28423fc43e192f129e61f6420b840d0eae21dcb1187f711262234881890b11fa52cc9c989012a2e4e840fc94dd272e23fc90390d524423ba4a7a94331df5588e43b8ee51c1e382c7018dab1b4a0b244849615120a107421189030da23cd447d94211fe21f0c3df87c525e253cc20b840d0eae2104426926f2c2223fc9038dc510a243549108db3120253d4b1190052abe149472d88fd041e01fc0738f452b3641ac0878f511e7d588ea7a86650bc63beaac5c87f10de3f3aa10d4f326794486482814520ed406e03f959aaabf3e3cb1088a6a207586c3ee88051126226478f946509fe42043db87670f15586e36d961a9cd71b1c3e192649e57181c7955625909e21a44264e7386fa3e42a8bc1f911fe4e840508903041e241c480890d2a2e4e84050820f1202243430385231ce646e4a7a890b244247e4abd837b07925892a8bd5170db6586c72c95bd121639ac1bc890a9cd755ec1bd962586fa3e44b128e6aaa2f241c480890d12063c7c76c86052a2d588630286071db1545e7e2856522023c1c92b95172c420f8c88181d7006e58447ec5621920e24344818f1d24ae545c1f191031bf638c4b08915d240e0acc7bf831b039a45d2b0ac423082e10743ab82c91212381c7078ee52c2a5884b0c89010da21804a37890d119a242c8178cf31a0a) (q (ReplayFast.packedGroup 6 0x3e9433391c2ae075cac481890d0af65c0a792d5d31db95caeb7e89052e4e243447d83af075606a4aa68e37041e081447e972b120a0ebc47d83ab2e4e06a4aa6820f11fa21fc1028e372dfa5434792890aae5b165c48688fb075e0eac896954d226a5cb49c1972f120217fc2609094ae5f165c43f83af11f60eac896954d226a2434b96857b0bba3cc448085fd0bfe36ec42685ab0b4e55bc2768f08ae5b0ebc47d83ab225a553471b96fd120a5c9c4868903041e081447e972b12060ebc47d83ab225a5534482820f11fa081443f8e372dfa5c9ca868f2512155cae41e87f90ff6242ca328f250f861f743de4f25920e0ea41cf83ab2b3a3c9421a940583fa0c6c91856f7920a0ebc1d5954d0352240c486857b2e0545661f5915909723ed43958fb122a9456676e91590d2e455439096f69cbf50cc76e91cb1cbe176ab4dc2152d353c2648688d72b96577ab88d1352e221f747988f09096e5012adac5fd0bfe3b62792c39f075a241c8aa8f252b69419e7258f9d09f2419ab4dd71111f95bee46b8f312772440aa27c79929915bf64829727121a5bf4a2796fb2dfa23ec47f890503f20eb41d783ab22664a7c47e955f29e61f743db544f920a23ec47f81f9075a0ebc1d5912d22664a7c47e955f29e61f743db56fd920a5c9c48696fd120222b448687f7289e2324453544f875e23ec1d5954d1c6e44d448687f7120a5c9c1d4839f075a21fc4478895120258743038605120636eca5b820f040a23f42cb944f24ca5a6c48391550f8e3ba4713890b21aa10cc21a8f2512315ca647d890722aa450470f8f90ae4f243c48688c90fee240445691b6adcf4334b7356b597065ad45c250f38b2e574c4cc90f2ae4b26642ec5721921a1a64b905711841a5c42b91ceef2715501e482912d0c02501c7f94e25991645b4712569b921a5a6c874544fad0a513aa14c6932851542e360950aa3bf15d48ef5715a0ba5c527a8c7e71ea143a67988edd096e43a2b6ed1ff23f64bf4b6e5721905e48f2b8fc65d12355c7647f85e10ad24912a5ec79929794116486857110624112b8dd1352a995c667718dbaae2f20bc91b5715a5665692b86cb1d2e1943ce879935cae075c0c48656df8d465b7ab86d4e52e195c4e39e93949c4b4acc71295a525815c469e58902ae1f5ad476d53f5a0fa46049fa570da1265214b3e570b8fd646f2712cc39185e444c62096eb29e2320c71257098bd617bc76e53c9a79211348db57078fba1ef2712cc972de232ac63f8e24ae0b2e0c5c6570391ae3ce2b80cee91db95bfe2d896d2adfb44b4b7dc1a91202240c456946ea35724140fa820523555be697092e2add32434b748ed8a1cb130c872537f9f624dfab7bc70b13161c3ab7ad2fd1f1e0d848ff56f3905e3b72945c7211db94f6648281f527b14f2e35193caa4b3243c219844324b15276327864d274a1c7c76e53f5a04641349fa53cb8fce4f1e28188d72c09389664995c5194e54e4a6f8d0d19ee347c68492951a36408c89593f525274a4c8264f2590fe3c9416186d12b094576903915d1c4a56d2792c3e9295556764878433088a4972957c433086a2462b5dd2fd24413dae3ee87b8ad1b5a347b556b9ad725aec957567dacfa5a34ace5299ad725a34b3e92991e4a4f1c9e5949d251632d2793d6b92d763c9a97cd6bb25f152c6b3e968d29614f36b5d93cca6f35aec9bc52e3ad724b8a892d67d2d1a4a648925281ad1a59f494052b1ad724ac282ed6b920b93bfeb468efea50f5ae4b46967d25324a1a970d68d2cfa4b827bad68d2cfa3dd293fd68d2cfa49faa72d68d29c9538eb46967d29c55386b46967d29c13d8eb468f629ec35a347b05093acfa424a93dd67d2d1a49ea94ed67d25393d56b3e8f5516a62daa811d6bb20454136b5d904cade35ae463656efacfa2d42b76d67d169d5baeb5c8c6eadd342542bc9234adcf1f9c25f8704adcb47fc1b09258adc71a8c91d56e1921e49644ae91aea6df19349b752db80664b6ab6fc8d72bbd3cfe928926125fa3cfab6ed4f5237145963f394449c5b488471691faa23b59f4b5c968d223a4b8cb5e9164a9375aec94a949aadb7130cb6cce7f26415b5e43f83e510815b563fb9184ada7130c43b85d8ada34a147bb56c991fe00ecb6456cf8fc61b4478156cdac22210ab65c96d24055b2647f8107232b0f4c8ca56c79c425b166fd8edaad873e64b2456c189523b72b5fc90707a6480aad8c90f0e9256c2b5ed58918715aeeb5d890d1aca23646b356bb9aca57546b356b998c61d5c632529bacfa2d4494d516396fa458ab5bcf072baa20549ff56b58ca6075c4815309820e4c22b3ecb45225a2d1a967c90316de2deca684e7b9c821304b495681921e5a0492d56a99b8e3b6ab4dceb1121a5a6cb548e7aad2332acab35525aa723432b41c6cd0da63b62b54c90d1d2221c4a1f4e7b921a39ec73b96a9121e5a0c48583c10666549489696a9121a21c4a1f857b1d625a44967860f0c19549648486992a4a20bcb5950d3a4f2481ab55cfa121115a4672986990e7a5a4273dc90d1d6239ecb4d96aaaaa70c4caa94e7b921a21c4420890d1cee3ac4438943f1d22168434c8e7b2d2955de42b905ead5f0c4cb574f159216092478a569b8d3239eab56d2df2cff49f48945541920e3b6c01b9540ad535aa448056abad562432b54c7531cee) (ReplayFast.packedGroup 6 0x5d6e43f86d10fc656442918525212a5d044205759921647fc4a391f8a5b702b496d57578f7e1f5c3dd50c1a5fa10e48605755a2e22dbaba9c4c1212949f693e9128a21f345468b9071073a0e6c88757519dda5832b87cb83170a074cb87574facba23f2984c12f26115056a0a94deae7f2dbc5c6962f2e7e551aba6cb83170a551c0eb81d322cd5d2e5c18b8503ae074c7bf57499eba3432ba3c721057e5d1689490f724fb4e3493e5743920e00ec1e99673062644fcb5996bf1bbe042470f8edaa3f747ec4bc91fca5173134627963125155d067ac869d29895cfe9f99092acbb2414050965cae7b23fc0fc9194a9e324148639132ab135bc4ac494f0ae773104b955739955a03f455557378f861b1c3d9535f8aea4d7a8cac8ff00764652b9ac0f72ad95cce5d39658ae634bc4a484f9f9b963872b97cb392dd95246a489206a7730f4c4855383826a3de2b81c20f1fc15b3e8b48b30a2b313ac740572b98ae5bc2b7dc90f115a181c8d9508b8076551272fd4f32ab14e1e775960ca9230a3c90153eb852e0a948aa4fd7a51a424ab7ac7c324c93a062ff9496ad7331d4b5c55e7abf6345aa9dd2c1192e54ea824d09316c53c96b1c8844a71b424c7b9504da24646068c0904cad5b5ab49715233a5be599c9715279985e3102712cf732cfd59de649928598ae5bc463f50f7965e2cc4a768ee92e1154eea9d9378aabf54e46a9955e9e7f2e8c7bb5515a1262d8c5bb555f9a1a347ca4dd28f29355b66b088848a067243cb108fcaabf70e6c1ce8edaa5371cac9ae568d91f60e7c1d69155184a241cb469297257e4a6cb77972707ca2c7459295fb2dda2d9c95183e318720f8454283af075624145cd9657254e40ccb6c88ff2662557ca8a803b03f20c3c18d8c7529d23cfc47e8a9728d202849ec929f295a24045ab970d287a43dc4818b6d16c23dcc89a917122c655ac942927d174e3ddc89496592bb23114954905d18ea32cc36887d92c2e4dc4b3b8d530d4634146798e249e7f1b4493250f38e424e3ab6cd72707ca165c81983e30da2241447d839f075a0ea41d783ab10fe1f6448096d901424e4c481963321e63cfc42887bb2abe4bc4903927924664e3489a89990cd619cc7e08fa1274222ccb8e941b1e495b6643f83ab075e0f8c1f286d10b2e1f6448088fd0986511434d96d929e6148ca3290492bce522c2b28e932da63a442768e81202616ac92656d991fa130c482934d120606a4b6c5233920a02849c989032c66240489692332a9a5bd4b8e9135272a3b7431884ed0bba169cab74f3f920224140509393120658cc9b783e51e7e2414050912d0bfe17f4919954d22663cbc89a93951f3a18c48438fd70d364faa79fd38d226a26647e093a11e7e13b4a1e8f2f1e494e3648089032c664dbc48280a1120e0f941f08f33272a3b747ce938d2baa3ba4276941b210e414479f92fd0d4a539c9d0890b222e43547e0837b006e0c6c104915cadb3553489a96d8a06723ec1d6890f206623fcaaf9616a0675c9c2cb88fb120a0f8c48796fd0da20e7c1d683af07563fc43df87c52abe4bc4903927912023f34917890320f64e8481987d90da2511434d9660a06723f4a0395b11f96231445e883720654bee024809f25f54f863fc93e0a61306b4984540b921a15cc418923ca9f715a49305397915a5872b7bd11f2b3552de3ec86d10f755a6eb8892e4ae5b22d4459891aa5c34b8488e92e322e6308ab93d727121a23ec1d5972d11fe5a6ca5b949512064f2c47e569bad3624342bd83ad11f65cb447f955f120a07e4b9383a9073e0ebc1d5887f11ae5bdc9cb912d266a240447e80a11f8253ec89a92d90c9a193c7f285012816242ca488f1b1dca4e1caf3936f2206131477697210fd247ec72f908aa72f0ebc1d59083253e4e5a72fc1091f215bde48281f9075e0eac0d4907b1d7e4e5ea7988fd0fba1edab4dc3ad11f65cb447f955f120a07e4b9383af0756240c0d4907b1d7e53cc47e87dd0f6d5c4696f92e2ad771a2ca8c572dae4e243447d83af075621fcb9696bb07d652dc48197112d362412b88d54d225a24044c789052796235c35188fd297a0284a058fc1274245bab7ec0a129e6564447e54b7920a06a4a5b56bbae5a4bf4b9388fb07520e7cb5d85972e5a5bf44829727121a0ea41d5887f226a5c440d48903120222d44599396ad772404b5d898f23fe53d448283af075655340d48903225a24342bd89010b2e21fc46b93352e4223f4b7b80a1106e3f04a1e93a122de49843278e5ea72f15ec2ee93972df55c4689a92fd120a49747d1971111fa083c4808903116a22cc2bd96fb272e1772b96c9052e4e243447d839f075a0ebc1d5887f2e5a0fac368972b2e5a2414b4d890cae57553489681a91206506cb9589052a9a06a4481912d0fc645649e88fc129e65b3ab95c8fd01423f049e8940b8da2235c3ec86a326fa502caee572d920a5c9c48688fb07520e7c1d783ab10fe165cb96972b120615ecb81883727062404a0d93b90ce223f40508fc1287a4e849e88e5f1c9e243446b8f9d0d325c84b4b91fb0c4a5cba9dcd72b12065cb4a0d89012e0620dc486859710fe3cc49dc8f9f1db95cbea7a9260a7072434b8188372e56240cb96859710fe44d479893b91202506c7cf8edca387396c84a4f9f921a15ec2ee85e70bc65bec7cf87db1f42))))) (q (q (q (ReplayFast.packedGroup 6 0x5b82b72d2fd115a5b929aac7e726a9531635187e729895b46b68975525015eb62618e7eaf574d44bd1544f89da513abd4cca71e9d5e9eaec8c44af4b32a47a7526b835e49aabd0c9030ade1934bd057a39f624e4425d93d6a0a3264c8284e719ce2176a7afc4bb0e564f5aa1fc57b287d5b8e48688c92dc53dc67b88f5ead5b424cb5657058ae248f2b56cf732d595d1e61289072e565bc46268c4f2e8e4b7ab9fd73f2e095e868288993268d5e7eab58f3eaf3b2ab4b068aaaaf3726aca5e579989da13ec916579786d60da492d579592f646babc9cf3f2d715d8e48383cd2ec55e467b0928caf1f3114ba2cc5b2ddd58c664592e4a427020490952f99872309448397332bae3114954905d2566569479f8c2d22263104b778c9719565714a9c92f919ee537c6538c9318fe5cacb788c4d189e58c496f8721057e508cba254b5920a04c4a5a578da6de493abc5d72b2de258c496f95472cfd38964808b5722e23892afec3ab2bf95e2667892eaaf0f308c71952b1993232aabb5c6a52151389e46a970aa1732cbc0cd8b309c67449c8b0972aad4306bcb50576d81ce03ac074976cac5f1e643c656a1920608747cb573f96de240cb9f96a12c5d57f648295fd2c3253cc3ec86d10f764bc447f88fb03f21f0c483803b1bbe482c43f97771c6642e447e80ed01d603a4483890b07a65afc713976aad9f5b3c59755fdabfa1f0c36387d90f75438e5c18b8521c619747d24f69aaea3f027b2d5571f0a3b5ab84cb2f2e122cc2afec8ff11f6241c48583d327d55ae67c096b89b4f2d5c88e4dab9b56369cafe52678362369c93355659c86391cab255559b4a368caaa52a5a54a3d92b2bd6571ec94a9eb2b92a6a047408c7b44f71a0463dc2b75d6eb256144a6b758c84addf5bac6414f119e225bba95fd2bf2ddd59665d49658addb2cecb7655bdaeb256f28eed1dd121d4106820890ea8db36eca3653abac424eaaaa9d553120d3afe0d48ebe9cf738fc73d54ada95a2412a20cda5288157be43e95eea8a30ca409983c328a1587e36e827aa2b31d2c8ac530986764c2277dd4f51df55b1e6f496c6a3f742548fd52db826e4b6a8fdced923f617f4a7a961eaefb5df48945691992e5a42bc2c395072e3e42aa5d54b1a2940aea9b91dca3f747ec485554b9a2e20244188ffca0c323f40749060aea32ab45559751275d500e48688d728054d6e280935aa9c7538c89455e7abce345272fc8271a2d5ae664596b8a937347c6a9949aa773446c6ed91d4adbf5b7c4865769aed25a228dbcc8b19253dde7758f9caa77322ca9d5281a5023ddabbbc90d11fe2414bbb8131236e23ec0fc93b91cbe241410681f9026242bcba78fc09cbf243c46487f7120a39ac72f88fd2a963f8a9dcc903277248bc480574f91fa53ccb4253b991fe23ec8db9777215e23f43e186c724c95a163e187dd0f6d477621c8f812dc1524648185790bfa494abadc7d926f95b9e35196e69e1345243c851b7921a46dc48388ff11f600ec48281f92eee3c241068131121a42bc7e088fd29e61f74bad87b725e252441e9890aa36f243c46487f7236e22b44804f09921a240c78487f72b6e2402784c907121a23fc47d803b121e2414bbb90af11fa5d6c0fc88ff120a04c478494f31f8205cc8f5890a9e131f7448387b725e252441e9890aa807500c784577792022434bbb87f723ba232447f887f115a56dc45389030c0e18146dd96851082168c47d93b92e9d5ddebbb87c30d8e1f643dd57438e3212ec38857759eb23f0428092d8ae3f2e0c5c290e32e3d5bde0de96f6af033a9491e51b1853e0a8c8d85685ad0a5aec76c5777920e23fc47d803b120a07e4486977712160f4c3fc87fb121e5e04bba890f120a5ddc47d890711fe00ec0fc890d12164c6c43f8e332e86241c47f83d327d55d0ebad83f50d461f6436896fd11fa0ff4b1687bb2e8640aabbad4ad11fa5dd4bbc5783a1263dbabc0c8ff121a21fc4819731120e242c1e993eaae631a8c3ec962d27364252abccf7321ee424ab2ec7d92c595dde4878905121a5ddc2bd890311fe23ec0fc887f2cba02841078fc10b461b44420565d921a5ddc2bb88fb11fa241c47f803b121a21fcbad965d0a4655e46dd96112e624992b2ec7dd120e1edc978949107a6242abbbc87f121a23fc47d8f3911ae240cbbb965d0b461b444205777920e23fc01d890d10fe23f4bad97770a4655e4b0893eaaaf355e46dd884aa0cf3944833577791fa1f7448387b725e25ddca48577f920a083c0d4934aaefb2d5ca71577b8f861b1c3dd57798fba51943db53f5a51e448c9fa5773a19a5dca9dcc8ff0fee232445688a70c0e18149dc975a9e831b44bb9515ba6de494a815d02b25e242548ad8ddf1dc23d02bbbc3d312155dd69789491240e1b74bb955df921a235c34f87f92bbd5dce3519164aee3240c46b85030ce215ec92451e3aeb210cc88f51e1a3c224b48f155f3abe65bb2b78cc592de15dbea7a924eaedb03b4bb556c991fe07e409a96c8aed7242c19592af1fb15da6baa8b8cae735ce485153b9920e00ec6dd926525e24ee4a485767822a3b6abb2c7e328894d7e338935eaec7389c9015761a9da05348a2575fa6de492a85cc6d1120e23fc47d803b27725d74a7485a3217242cab50d0931dda5a84a76575dab0a49949789274a70f2ab45559387275d) (ReplayFast.packedGroup 6 0x2db45858f6d257e2d5c5b28b7b17225ccc47f940f2d1e4a0cb978b612ad63cfcaec8f5525424a9461c8c4525522ddc693890b19e645b4a4c890718461f0c8b08c2d2cd63104b75972b22524ad4afa974f2e4e0fc45b68b5711fe503c585968f25065cbc5b08b771736240448191711eda4afc5b28b7b17225cccab58f3f2bb230e46229499184659ac4839161185a3104b95912907ca48bc485832b205e1f648b686d106c6235c35193e12eb21c1497e946f1aa65604655916d120624048b88b6d16163db495f8b5716ca2dec5c8973311fe5d3ca0792832e5e2d84ab58f3f2bb23d5495092a5187231149548b772cd65bac8b08c2d18825cac89492b5245e33cc95e87d90da2349c65990732b8a396ca9c92c326f2347c686962b0ba639e4bd555f59966585cad28d532b0257d2a4cc8fb11fe5d3c48583d3120a04c40ba908aa8df1804a3757278e7a5c9a8f1cdaf1b5a36c4a06550798b65baabbbd67f22e22402b93d7272eed38964808f751c494f368b08c24abfb57f49174e25a2e259fa845d08b11fd3c967928840a22711b43a4890eaea71b44ba99570ad1313ec929574f8e7a5d3a8fdc0a12879431661c91612e21527638e949c9e333c6477490c4adb3392c85d562b9eb23414b1590952db247ea849cb612ad55e4e34d9164af6f140c3c551bd8fb6235433991bc9cdb0e04b2a574fae9e5c9cbbb574f91f65d3cafe8903245e2402ba7c8ff2e9e23fc73697b712160f4c48387c3203139b6481922f12015d3e48797552f6e242c1e989070d8e5d3aac0cc8b192d5d3e47f890b121e5edc1e98c2317362c2c7b68b1d164a5a3c94696ed12062db495f8b6716f64fc4b9995d71eaa4a8c9538905120e5d3cb08832b1aa6349c8178cf303f221fc659916d0fb24584ac0890b07a6241c8b092ab1846251c1e883cb121e0cac6a98cf3173624148b68b6d12060a941f682ad055e322c736979302a22cbc84996891e7e30b488989011c4a5bac71992b32252569464b8cab2b8a54e49e693cb06c6541c8f188fcab0330e4a049581225a420ca5d933d026e0544a4c8b2f191658ccb989093284634145b196891e4e3cfc63a96b91f55560648583d3120e458495587d9120a5d3c61196111aa6349c6798b9b10fe32cc8b68b6d120630e46228c5b2dd656042d1815129322cbc84996891e7e30b4620972b22524ad4ad28e2525be4b8c6408c9919565714a9c97312799560661c8d5319e6242c48281f91736240c7fa913512022d5cbd58b6111ae55ac79f8c2d18825cac89492b52b4a4f34a9c95c51956322c64b579392160cac8178cf3173624148999131036251044808b5708162d848fc956b2c565e4abd5d7a12f5538965b68e2512054ed69da9580a047408c7bd57b7af6e52dc9f5550792061a8c46b97712a0e1e12ba7c0a12e9d52de3e194b6af6f240c47f9755120245c45b68b0b1eda4afc5ab8b6516f62e447aa92a1163a2c94b47928d2dda2d84ab59659254a32cc8b68d2719e657f4bdb890700762e6cbdf9755120623fcbbb89012bfa2c74585968f251a2d5c7b68b252dda2d84ab5917116da4afc5b28b7b172259647aa92a1254a5edc483803b120a4a046798cb322da3094aeb8c39188a4aa45bb8b9b2cd65bac79f8c2d18825d1c89492b52b4a07e4b7297b3290231d2bd9ce0b120a07e45cd8cb316da240c485832b10fe349c6798c7f193232acae295392f6644cc8d681371c6e587c645827d25f2437c6a983f7081a56eab72d755120621fc47f890b2eee0cac48095fd2f6e241c01d8905250207e436896e52eba0c4cbda913f24064ecc89694f51ebe43ccbc6575dabfa242cbaa9777065623fc48096e5120621fc8598b1d16165a3c9468b571eda2c94b768b612ad645c45b692bf16ca2dec5c896591eaa4a8495297b7120e00ec482928119e632cc8b68c252bae30e462292a916ee2e6cb3596eb1e7e30b4620974722524ad4ad281f91a4e31d463f8c9919565714a9c975d2f2e44b48ca864d2f76354cb0b840f25e248849d9976eaf772db44818c8b25f1465647f975510fe240c4859777065642cc48095fd163a2c2cb47928d16ae3db459296ed16c255ac8b88b6d257e2d945bd8b912cb23d5495092a52f6e241c01d890503f24a04bae8cf3196645b461c8c252bae31145bb8b9b2cd63cfc6168c412e8e44a463a8c7f193232acae2953925525bac95a95a52d921f643688d27225a06cc8ca85a32aea078c77297bb13324d747ce97b1279a354cb0b840f25e23754738920aaf771f64368890326c65eec4818fad2042131485257bba79a354cb0b88cd25e24d44bdd9202a32b241494088ff03f200ec368890b06562404859887f1fea46548f493d91c6e53d471483f72eda0fe48a19115249e5ee47ce936f21de3ad49c75797920a07e4483803b121646b471b97972c2e4bc4bb197bcaf7f481c3e383132c2e31d46a98c8b25f15ece485832b08465ecabded76d24155e5e6a99797279939c60748fd8af631f6443f83630d46235cb1697b10f214d769ae84bb1ce15eee8798edcaf733b9c2f781a0aebb1b44bae88fcaf6f1f64bbd57b592160cacb2a836125fd5ece2058d532eb20d8c9e655f5abea4f32bd8c50123f55ebe8a4968d8f1626ac3c455a79fca569abaad7552d194a06a7980a126995d563ec86bf0f861eeab70d2fd115a)) (q (ReplayFast.packedGroup 6 0x83ca5788ff094e240443786d30d461f64aa691ad1e1a4e84260971d0e225fa47d858258fee4bccc11ce5d230560862369478a1b7241489681a921b5607eb0d88fcb03b537cb18d6311951606e896954cb033140c73050dda9e63f82bcdc4fb0f3223343a0979b2b715e56487979521b9605e485832b2ffd60563d887bb29e64bc487757ff92163b6c86497feb02710e4485515f9e0e04748af5811816202cc921580f9d2a4982c06c21d009e0602b3ec90b078642d2877c8fb1f2243bc76d570dad1e5c32a58d4b12cfa23fa92ac3e126e95756aea88d9121957c6af88f3d240d496e7298e5128d25e7447e50d3920e09bc86952419fca4902788cf11165e4afc7b68b0b1612255c5985577921223ec48383130f9d5da6486890311b6115a85bc90b216e21827a3c8fb1e1e3d1ab55d6ab12114c7e84f931eaf971b04be556d1ada22402bfad7f512095386a709768a40b369490257cda9c25f32751cea311fd3ece7238fb2adcf38fcb7354bf86664c6c19594bf2aed59ee300967aadcb09bcb724dab9b4636aa9adc74326b5513ea278908ad771cfcb5d5053921e414c92d51bf921e46fc4df91b2aafb55f4481526b859649aa934c26d24d14e7e04e939ea49f080492754978ebe525a828c90320a24952a2fc27928bd389e33b8e26a4cf368c93355658eba55929bdd37b193d4de69bc95f2a35724140d491aaa8f351e4487580b9b6236b4a7651099b6e36cca7656a5a5fa22b48a6890912ee5a926f6d6111e454ca643293289b7b215c2cb88449c1b38346de8dec9f473e8c8845787af0e241a6e2c3c11b893d3e7a78ca7195245b463b92e4affb5ff44845809a25a3e8c44a925aa85b235ca164fd79dd6465ab86d70d1fad601e464878eaa1721dca8555cf8fee3c7c4868edf2b9e242ac02cf3d2eb1600e48691f3129e47babfdd56d2ff560066f08dd723b15ffe1239758a6f73284aca937aadbb242c7ed807521925b72bfec23f24855cd61a88109069e486c6f192baaadb55b4b9a80f121915fee6e992ef21915fe6a04936f2af93ab67568eaf2381478647f813312160ca41e1900123c20df475a57f781ce4bbabfac20f27b63fcab73c86f2dcd550e1e395429bd337a46ee81caafe700dc90157f18fee5f8abf7c7e31e053c8e7918844afdb4694077854aa11723fc1e3908a9f3f378c7cf9218afd7241478d95a9273949ae039926aafd31f6446486a30ea64f12bf3ced729b201340c056b1920e0f04b58526984a649a2bf2d1b719595f8e43786d12c055f86b97918d2be53f5e58e88ff161246347eb4df19be2495abefd06b1e523f943f488cd0ea61e12beecca1193e199433397db8f3e1e9c48d5535921a1134a9a57d99f46233492d54978c16525ab45c8792d15437e7c8955121bd5f5e2368904a53321c43fb950ca50f4a1c97492992fab45b463b575d921a5d7476d5229847a48a2be9c90b1db609147ec4f4da5d63d32be8c8fb006e5f3e074920aaf9b5da479f57cb9e3e215caf057c98fb2421abe3cfdb237149063ec9026ae63243476d90c92e6154b6a96906aa6b31afc3ec90190d364d6492050038fb2400abe2cca929bd5416a829240af87242c124958a9f871f747e1551faa3e2402be0c11d043a072abb1c8fb29d25d8abdec4c50e095d8e7c8920e9d6b23ec0c193051f2243be03a94caaf7f464cbdf539f80fa4e7aafcd5f9121543566f190d4ad574524b5557b99bc245027efcfdf121d493e18b94169fd33fa4791c9c11085442e48386bf22155ed6bda872d1e45445648290c7269606cc7b44f0b9b763c2a856c90503f242b2831d31b2c0621c4831890ca3bf17f48ef5205a9b248129f8cb61259e2df49f84f69920a07e47b44e299e0e15ec88d51e98fb21b443518704a63f3b64a32931ea14b23ec9e0920ea043092417d5769ad1e4a5c592972f16c649ecbb48900a82b31d46509414ada349fcb684fad96de538a8f0d1e111fd5ec647e8a9728d25392862cc2321895ede3ee97b6a9db53b48c688fead5347aca7496a8a1b7243c3a990daaedf44b489952f7a25a591497b8902aa23544448357bb8d461f9c382541787a2505a8cac3c7291d5e5e47e87dd11fa3e8c22689030a064022bc6c6a524ad5e26a1297891a395ed69d2872f1e453f7e2268fdeaebb432486fc25123e55c1e39e9706a5f30e3c1ca911e9bef37dc910561f9faa4dbaa40c25320855ece82e92b2adcb0ef415a9154a01346a48045747a60a0602bdfd45f1dad4db6103936ca96f2ab42ab8aaaa39b17948e654bd91ae52f2708c50312053a8e480856923923a8c9305663992644ac6539663284954c6486811d2a61386e70d8e109ef75044b1a95dca6934d2476e4e119c2247d2b3bd4df2cee329a6d5c105022236aa971c7e32d063c0a7d5c7e91f7d50964868d05205e5092b5cc39123d93c9e481821d2c55508e0769216ae63044ca9857ab8226060273cd4a71db158ae481844d023a446aa6bc903089a535aab4d5691e7d4de6941918d2e5d3ece7d99518ab031a943c2501b91fa039c80d546fa6ea5daa9f0c90d02260dfc9ff4e5f9cbe34528c4c8fd01ce4622afacb8d2cb159ae98d8840af1f575cbc75499a742483aafec50324955d3e43f890312025d3c39e95fcaad723ec5429698ae4f44b49a5574f8e7a240cba7972707ca24041f88b9b22e2) (q (ReplayFast.packedGroup 6 0x4fc28ddd5d5082646eac62d4d92c89630e7f29016b1830f641f08918b17f1f8ca6d570dae1a3dcac5ec6dd2c220e9487058bb8d3e5a527ebcfd726f558b635188792c595f6ebed8c9e9caf395c74d552b8d4654aac5cc90d04a20df4c01564183f611941eb9640a557243cbca91af121a4c6c1998e5ca5534aa495596bd188962de5ab93f0b16b5a3caf99092ad171a8cb4556838fc61a74b418704abcb21e4af2528dad1e4a32c59c6c12f4562c63609390ae7f5cfc79f5093920a2e6c8498f3eb15f5d9443b8eaf2b0962b6592972e9d9f5cccb2c909317313b067688ec11d9e246ac55c741279162a648382752aa5461e6da8db71b62242c21c98169c33482c70c9186a96b06a4a5a58a7837206dc0c05439865650e2c52c8c90e82229ac51c20504222462b54d20b1bbe5aa26e2cdc5120d48e64869239138248f2c50c8770da22112c4fc7d90d361e12c3cc26f30f1619e8939866b033390c47e867128da1f74c0c589d8aea4922c4dc6710a064922c4ccb7b17215e5ec4287b70eaa36ea812d0251db95e2e337867b1235625ec4b978b1205625e48288fb29e602849a653778ade4ddabc5c90f120a243447d978b036253cc05088fd0da21f8cac395eb12155e2e48288fb121a243c0538f812f16241447d80a729e6028447e80a50a06243448788fd0ce21f7478984bd312e575422697971201625e4878f81120a4104485578b920606a4af5890aaf2f49242b785752ab65e5ab9dcc3922c25ceac33d8672f15625648781a9310d3c4e47e86711e255e5e47e86712f2d624e43b95c2ae0358d4b805331920e02948638f99047e4cc2c48c047030e0602a3cd479121d623e732870eb11b140c3ee8fd4b1173b749b784fb0c915e36bc6878cb1133f6c9265887921e113482956cda6360e84b6657e7a60a5f9ac42c7b5137a1ecac41d6a330715f6ebed8ca0b04b1b44c125881ad465d428b3d6a322ce551ac3fc90d2e0a47fac3ec7d92b0d61eeac38f03209e2422c3cc3c1291937b6483824923a65ac46f65877ac220f044245875a5fa10e48df5873920e0c4c01d9302b0e30f041f583b8b0df242421e83072439403e35f900eb0db5754466925cb0d7240c08e9150b0d340c42ee50098ae640228cfc7c7240d3d5e36d8f56aaa355441c2838b223d440638d82bf120d3a6e71f8e412d061f643824e979d2e3a6a8b4cb31165e2e0c5c296b50cc245a274dce9b220150fea1f890caed71c347da976a9cff39fc8cf8e6f1db9619eb5e972ab0cb615cb3f586398826086b959821189d615eb5a98569b9f373c7f0509fa8ca427c3da563b921e47c4aea963ab0c323ec47f8dad1b6200d4b548dd2a16b42d4c14985f9b6a43bac2ec8ff120e0f4cb5482450562480ac2dd5d511925a02c2cc90d06520ebcc015857a2e2551c4818ee72d463b6ac2ac5e5096a176a7cac4b70bca3e52b60c8ff2d824fdab82c8312e095c6eb8d9248a66b44b40d49334af334dbc7ce97991db95aee3fc96bab0a744d410a93bab0a3243caea88d724ba06a4481584f89f61e643c8584d921a235c351923ca40b029c01892049f87140c46b8fc2b093612c89b98490db63c8ac25c7f90db2212ac24d137212a2122c23c3c110e2417a8ecc90f0896243c23481a924b937666ec8de523b15c06a08970129d9468647e84c30fce19c428191a0b08b1b442cb88771e49610e3a99478b0831b6436d9032b07f210cc1ed4db1e3d461e6ef918726315e16bc2911ea12706a44808b57212548c60fe9230a0bf0f4cb08905f11fd5a7e47d80e72d3d60ee43b8f44a7ef23fc2cb943327ed60e68cb8ee726f560de3ec98358e7a5dea7fad1351fe960ce7ce86950e7a5f22c18d3511f6160beaea88cd20a560b64878f1b209d60aea438f80b05342d4bff4ea590ce21cc9d251e1abaa26fc83a503babaa4c5297ac90f1e365e52786c183021205aa9eac71927a93c5e1238f17243957ae487843906563f7aaf7c90d089a0cacabd50578da2415a86dc90529b241dac0fd6111e460f0448556e3921a21bcb715119a212531a708c8fd226a083470891a4b047608c7208e3f223160963fb8e5d90de2102966d2cd0e71608ec1186d31dbe390c72094f328ca396c72e961725e26092a3cc8c928f2269c8dd5821ae565e2c3908c4ca64b44d410a9324b04b241447d89070d461f643a987f710de47a4420884d0e2209bc15c9449239e4554485824904822424b27982511fa24143a99241041e566c48080b7115a6084a59582592064e5c480582390de1d4c3ec9823304a240cc0f86d30d4638fc72090db22321eec72d92f10f921f043e18711121257bc8de89030af657ac47d8903120a02843ec87530b9a1c5c47d86a311921714335891b1e1a3ec497a882b242a40eca7a91e10ad22402af7c7d90d461c4438987170ea61eec3e189090f92241447d80a111924c94af7857b226a19ac2ed8f0d1f6250cc7758ea511fe208c81d81f9295e59ccc0a931b225a36d448593152ffd609e9d081f920795fa67f094af274240f2af5c7130e3257ac4804f0d89f640943c850db8ea61f6472e92f2b0471fdc979886f304560963ec875310de6094c0f875311f6436c4378905041e028436986a30fb238fc72094af11fe129c78689551fc244643dd93a11cb6397438886e9207a5fa47d84f0d91f6607c48280a121b6) (ReplayFast.packedGroup 6 0x6496487846d31293bd677a87a50f423b72c91d28d27195276a4e936eb2431d54a95591f8fb21d543d857a38fb25e8ac8ecfe509fe140447e8903041e06a488d591b90f21a8c38851f9a3ee259c8fc52bbad6637dc95d563b921a04748ab963ab2331d24bbd5569984a241cba296ef298e310488496a3185a4124ab44f619ec25cbcb76960f2f21610ec848b252dda632c5859790a3174a0c824918d1615632694e98c8a9a33dbcb6892a3320e53427f1cf6f2da24a8c96794d0a1bf437c486586bb0d6243277fd9091dfd5bbe62e96eea253317489456eb98ba5baa954cc5b22515766aec92a8b21b576462355d7abae4aa2bf0d5d7188d59665c796589e7f2e3c79f58fd96f62e4a788cf1116c937fe7888b669eab3c447aa52bfa57e2d92b68d2bf16cd3dbe95f8f54a96352c47b74f73a9623dca941d4b116c55a3eb479282a52f5a3c94b4f619ec24a0ac69c26f31a56316c6289049ef355d47bc52139b42484ab41ce492d0561c613798709e2f3c5c48456a5ad4a242aa70d4e12da154663fc9518ab430f0cad04e099c1237fc1b291fea3671d249cb589f8ea2627aa5ad4b512095fdebfb88fab0673954c19585191926142b82d70512193cee79d890c9c23085470850dda25a4372902c2712409417e1e0905ea3f747ec482526d825e49b2908d21111f540467219010aca35944487522d89f648b2b20c3112c815aee36296baadcf3904b7356e5adca241a6d5c13f1b554d6e2ff935aac6f3934b1b51139fca54aac7dc7dd2ab61ef2c8bc6f30de2471a93dc8fd152e51a493d58ff9f1e41a2af9cb2522ce5cbac7cd2fd2801643ec878904b2031bc4870590fb21e2a547b09901252e4afcc7c8b5716ca641c9528b9b2e656406c878a951ec24a5c95f99012be663fc5b38b9b2cae5ccc5ab93f0b2036404c858c25322e643c54a8f6111fa6454c7d94f32a916406c858c25322e643c47e99010ea6444ac80c6c721c21bc43a99264a6f321dcac25113b2163094c8788fd222653ccaa45113b2163094363990f11fa4994375911312120c4c1d883a308da119c2358955322e2a547b08b9b26f200ec0fc920b1bbe64048d99153229a242c084956d31fa24344389584a227444c73558c9a5466322c80d297257e1804a529901163a595c59297332fc26432c7ec46d1f962424189826f26f20f1c01d8f7f051a092448558fba6f2633e0fc98cea6f32e6c94b92bf16124de4c7f8b672cae5ccc5ab93f0b22f200c402990f11fa642c61294652a9147b66f991ecb21f642c612990f322e5a3c94b92bf173663ecb2b9733252e4afc8c68b5716ca4fc4b9798fd29123c7c2919548b1fb2a14c7e58ddb1ba2e6cc7f8b672cae5ccc5ab93f0a9a35cccb2b5917b21e2d5cc8b990b184a645494e8b9b31ba2d9495196572e66641c9f8820f23f62c24b479378b22f2d5cc8780a1321630945cd9915322e44b4300890316de083ca578b091eda4afcc7d8b652cae2decb9994d12d1e4de2c8bd90b184a643cc8a846d1f9624241898b57322e242c1e08b9b01425a3c94b92bf31f62d94b2b9733320e4fc49bc98cb161207e47f181a723163f2c484890b308661d448697d12169645e5cd92fb163a5a3c788929731f62d94c6598c9b192595ac8ac5973227215cc88c6c71085643ec87968f2be5643e5cd8b0b1eda4afcc7f8b672cae5ccc5ab93f0b21b2d9c967590bb2164afcb479296b2173d545ab8b6525462e6c95359099ec24a5ac83c90316da45c4c4c590581ce01d40645167ad6a602cb1a9166ac53140c46b9628b20709148aa59019eaa4a8c5ab8b64b1ff3d545b392a29e1b0f4c78658fd91fa2a5ca348efeb1f73d549518b5716c963e65b689031eaa4a84951917116b22d92c7bcdb51b6e36c4aea88d72eb9386e486832931715746ae88e1b240549b608c926caeef49fcbbb50c5a18a241ac7acc3918825622c79cfe52baa5a32b13d62711fd5b8e87396beaa331b3ca8c55fba19257ecb7158f18ae23a0ec478e829f5b21e47a28f311db954b679487e92a595ddebbb8facaaa7241c1249552b1df242418992430492242ac76c32b216163ae9b7924ca9ff0e048ff5179920e47048bc8f3d29fd63a687392029e9b3d348c052478cca491ac73d21d268a1e2ac72d6212681638e47e80a1041e406ac70c83d30813ece47e80a120c1404672490111f65637e787803b238d54fe47d953f1f2201d4adf58818a061f743c253c38952435aa71d67f29c64f0cc40563198ee4b9cb18588fb11e1c12bd1c6bf2f4548b6276864f0f3248b2c4dd89b12055626ac4972aa5bf23f40508f9120f15bc6b9596f12d7a4b7a85fc31b040242fa8cec31f07da4672b26d64d2ff944f648186710aea44f2b09c90d04a6584a7a4c8fd0a4613f49da4f1391fa1f747894fb59f623ed443c84bb1e91581e18182fd2c0d637695f968f252d636e36f86eb0e116366137814330e13de69ed8f791dad635e7a289992ba563569d091acaaff2ab4abf8aaab1a7242c12483c1065237dc7ec8f7f2d5d58de72a96369ff3083c1f1831f08a63fe2909d3db2425592e368964aa19f240c22690ceaf274334bc951c59e7a4712afec8cd2bf93f8e0988fe2b1a31c6c384546b8b421b6ca3558cf827241eac66cf1b08da49babb2c6d12ec962be36898aeb1972c748c698acb1934fc4b9958c796ae)))) (q (q (ReplayFast.packedGroup 6 0x66ce35190cd0fb24e6a86fc90d2aa20fc486f811327fd6086b9598211ca64e1ccd94fb18d823ec4ce14ea3a0ba4ad2b09c90d0682584a867c3d3219d65ce8cb85f332e566de4838c23336d3a1e7348e871d463b72ac0d5d52b02600a996c90311ae4cb4c1859cb8fb21a6c388519d889208848ce59c992120c4c124828d338f3dfca55807530dd5a86481811d2d41671648693072c263b5a721d09b2d2d6626cc48c7eb1e330e45ab9118a8235044c7855f9abf2242a936c1b124d966d661c8a9711fa66d4721557f98722a5c47e98632afe3dcace1c87727ad67064838249315166fe1df843f062e48c2cdec90710ae442acddd2fd1ea55ce6b9c8eb89bb33764977578f9846241c61c91612f1d442e48387c3221566e66129412b28f651cb3f59b7985a5ceab9cd6692e723d8acdad7112c6e5a8ca635517a82258d4a8b59b39ec664a2a1fc871287d650e9549943225166c69578fdead3f242c1e9969f30515dae9ba976ab35f30e4bd3999e9e773dfc79d8edab35b1bac93a59aba9ea547acd4c6d12ead669eb3f9588b32b2ddc9419995209156266178c412b113c360fc803b1e195be69e696f8b34b3934b8859a39ca639549c35637970a58dc5c14e559b6e36d4b364e4d9c9639349454e539ca6395494559a19b5a36bcb36599fae8a4f34928599d955a5392a8bd51729d9666e6119787224e44a2cccd6d1316e3b3accbd55732795e8654288fb1ec65e84ba850fda1fa4982ccad1092ea1664e483803b06260924c39896d2d7d664688f952cb31f235c28099209f17556c7c5553b9aa654eacc6d55b31194c4674393112add5d1e9dc9746b0cf59fcc334f8b9f163b62bc1d7831e7d3ce6b788c7eb2572c94c95532d9206235c9964e9d90ba435abc0c43d23f93a6674c97809d732dbc75c523b921a1a8c437923b1d3a3ce2cb6d9091c3e65aca0788ff16124a0ccb64e979d2e3a1c76e55f5b2d645c4afa596ba09265aa70ec90908723872cc5d72b2251511e13b9446b31359b4b9559879bce40dacc2c43d23fd660e9f0975cb3032d5c9f85659b2f24a0c5bb596b96de2ddccb59658b2e765cc8cb597f849210e46f1597db27a65ee484831300e66582a51d7a7294565e6b3491671e7d65a65b79969120544666129118a4a330b4cb8556996de240c61296792ad26514a088f3f18595b8619596e124a1446688c986328224e3288ccc25120e3104c31972b22324e32a75c907121644fc0ab94eaaa331cfca8c59779212092421c92191bc6581a70ec909120e092490c96b11b8a378c70e4eb9a0923ae2cbad0492f0565ce2fa97dab1d763ac481569bad364ba2cb8d90d328965be2b49626b2d32d5c9b29968b2db2dbc5bb89032bea59648b3996b96ae4e32cb4cf3f22ce59a2cb3c86710a22112cb2cc25152e3d8447e9945185a55fc941979eabf30cecafc59639f320ee290cc909049210e490c59619212092421c9242b2bf06cc0d89192b0fb10e4c3e925eb2bb24341bf832b022a113478e4def835237bacadc8fd00fe039c83559598ca64982cabc90b2a6e47facaad2f10f75550eaa18906b2a74c6c2d183b3108163c67b9967f184a241cb88911922394b36a2483c321c150863a088a69e972e143088900b00f5c44b5196b52cd93ef67ce98c2addf32ccae254a3ae8a528cb774eb996ee3cfa8ccc4a9233141a639e9068ab5311242218918a19f09241464e1b921a0f8c70d51e990de47a279dc187008e479a920d90716b24fc2bf0cc2d2fc161c619998709d4f06cca6a4e43aafe4472c23c7e728594d66b3f91672ef93aa661791269fe744d47f957739e3655327f7c9051fde23f47238e492ee53fbe3ff8fef1d524d6446498471206083c0d48e43089a3fbc7548ea710f21ffc34e92411c52208c79d98471c86240c226820f03523fbc75492411dca433cad48ea71c521f6434e887920521ffc4118eb90dce391c7de4f3b92123cec4855359a6b2241a7ded4c510f21c14814988f1d063ef4c0393c5098a3bac2b88f4b0f26508487388230a163b3496658479fde3aa47538f3d1c860cf443c87ff0d3a232c2bd8823308e3fbc3ff8ea926b1611e48389010c02611c97e88a6a9ff44d4ac658479216611ca7f4f3b9e7a611c7364fef8eb25462721c69d0ffe390c7248fef0d9a21e44648f3b0fb263c2ca8cc7f19025c4463b87c31849653e48691f512f647baaf6c86d2bd94fb648280a127d965367b9938d2b265b3ab5cc1972d7156364828fe112aa46b2852c8fb223e0284852566dacda5632ca5d50732865baaca4d68f31962c2ac21cb1d3085651eb80938cb28b5d14b779943ad7a3102ca0cf732cfd64fe63a877318ed41b647e8081009e3e4404e906cb27b481476b5903920e0ac4c814fe783a20e5c7f3593ba742420ac9cc14b28f964de1878ddeac1f11b419983b8a33744b40d48fcb12015bce3e392649e2b53d448584391e295c1648595a1305148f6486923d2e0a5bca710ce2123355a3eb47972f2dda583c9465935a1625f4a79fcb57120259a479f917116de4e32b03d607260964ce3ec8e82b263111422594aab25f3dfc01b9318b25b59fca76938cb2575cbca4f8f60b2534e34a4f8f72b24f0cfc1299482a38324341f19802a117422c6f99522ac5f13e4b174ebb8c522db275bceb71d76470270fd6d1259d466e8cd8e1f2845) (q (ReplayFast.packedGroup 6 0x32cc4af902f1a0a349c63b8a97321223f48578b091ec25b445cd813f02823e04cc095eb2e665344afb905d2a5e23f48578fed11fd54be4838c2506260924cbf8b5716c25e7ccd78c2d188254bca248cf31bee6624aaf552f828a6282a4dd5c52e923c14962949aa8df23f4486919d009e0cac482821501424fb499d954d03fa106486f95972fbe0c74a3750db8872241448196a128720b2486d5a0791fa681c48390af20b623faaccc90908725664a9794ecb40f31dc5cd8a9711fa42bc5848f6132125b4448280a1042a2d5c9f8973331ba2434bb995f720ba30e4484824906262d84195902f1a0a10e469388ff28d2681cd05890511fa0854486977318ee2e6c54b90af16123d84c8496d116ae4fc4b9998dd2bee417461c890906262d848178d050872349c47f9469027e05047c09439243265fc4818b6d2f3e45c4cd78c8b19e64adc65995a5150a4b047b9967f2b1231fc64996ad2b8a549468f928f20fa3dc4826942519ee4164be28ca125ca1ea4b339a092e21682e9f6901526765534a0393a112062db4bcf8423083245c4cd799ef243233cc7ed916f150a322c7b992b72cfe562463f8c932d5a4af49608cb32b8a549468f928f20fa3dc4826942519ee4164650983906120c040898df706fe47c41f79442b413416c6125773921224146d0955733f65dcad03cc7717362a5c47e90af16123d84c8496d1120a2d5c9f8973331ba2d84484890d06566254bcf95d920ba240c8b88b6d191640bc6828d27187266bc95b8cb319e6569496098191ee250749478d1f2a4a57149d192a1193e3284aca8c93060a53b463f95892cfe55ac9c659d799e6675ac96cc7712124164be28c9f194256549728305325a4312ab3d6672a3a559aa15cc75214249cc829572f9916421c9d190a12b8a31fca9c8c93303241648118cf7283a5cbca15928ea23330b4ca591192566650ccb7d5a532dd681631b86390f0963c66128c2d187259e4c789942b40741b4ce25a01a7465694ae299db99e6242c4868d05205e676a810c439204164d648583d33269582e854887f2c1567fe48584392a35444e40791131e4d532e486844d1dce43248ab90a910fe1a94c4750b7a50a557a96bd2d7216d661e4848075330e532ac2fcdb330bd67f66d98db530296796a1299e4af574c14bd58edab32321dcbd159f5b3ea241a80dd01b121a0fc447e804f33064324aea844708a66644c01597d9b4224247c0997cb3f704fc6d089092aae3e04cbd94d8b3f3406cc5c890d11fa013ccc190c91db657542239803031a66463529990aa5f56a417e952eb3ef0f048a958478d46611aa11c2a10522508a741d40b1d05527ea4f98aca9235244aad59f5806e36fc8e84de9921201d46f4921cb3e7507481159d9b0326762cf8d41d1ee1557e95b8c932b4a5ab4aaf59ef92120c4ccb04dab9b5664f2cf6c90b120e092418984390d4621bc36887d90e1e59acc0f8df72576439cbf959eb806e0adc90159e99216243419590c91fb2455cb089476b3cf324c72692849dff3d84a4f8efeaacf4b04ba29566aabf4b04ae2955eb3c347bc08999e0b3cb44aca0e59d799ee675acf1c90900ea0c2c81b59e19db60c14a9759d9b3b23dc2cefcc7f25856776ae28d0333b754e4aaf59d9a51e5072ab3d8192746559c811596fa74665baab3d56728395a46b489292b3af33cc485972f28564a3ca0e8f7120fa6756962953933a740bc68159d199ee5cbace7d25708a64dd2afbcc39255a4f34aeb580b9846241c9f88b612e665e3c95b92c32b4a31fc960973b259230b481197832526602c884928f26f657da961d2b719265694950996fa582571496495252046347ccb755a7a72a3e743f489ab2b4e1e22cb7d28f252565ce47f919732e665bab76cb252dd94bae9758d1c9ebb3d7496159cd9eba343aa9cd53925855cbea9c8d0ead5b326465652b7992e4ada950cc9719593dbe7b792a09eab3d54950529da53a4a82951cf6f254548167aa92a2b0674a7495152c99aa24b2294acd5125294a4e6a89292b033354c96456839aa64a52a0ecd532525469e7ed91a6b0fb61f44874e399c725072bd0d7a12ad554fe6d2953ea313406c8c45361a6c2241ac5dd8bb1db1672e36699ca9e1b04c4786597fb2fe2422cb4d969120137be6f78902aa17165ca8552138156484a723ce472d0538fe71f8e41303161e61949878a3c31d5c8f059bf88ce66fac9cc27932715ae61e596b8a3f347e44855927b24e2432a58d2832961393e72798329b43368490254a3a94666ba941d68f25055606ac091f0a1f30b1c87c57bd887e10f488f9458ad335a6482d8b0aa3134624cad87e92f794fbe3f49188acb32a5c5848f6111fe2a14ab596589d6b07e4098824704863ad49f78f78ac631b04a048fd6a6c3215c9b04f3b80760dfc1be956d1e754c36486811d27fe0dec1f8935305660adc986986aa9bf039cbe951238aca49128c0c8fd01d2010ca9651c390de580c8e18704b30724341f89982afcb1404ad952b996ae2d845b78b77121624348178d05184a241c63b890919e665a4ab48c2d192e446495c8c7f2b4a5f9464992c12b8a54e46868d1f251e41f481191812246509467b94df2c62329c65087a30f520c14c2b97012cce5ab2c02c1f726e962c69a898b09f53242c8cb98391f520dfcc024eff9dfe5cbac18c7a3270d) (ReplayFast.packedGroup 6 0x165c47e90af2b32669447f890710ae1b1c791552faa5e02e4a9659a5ab32242421c88fd215e23fc482821501420c4c12499a5009e368482a933b1f825da483b926b31c611a4715875705923e042088dab1dc6045c7bf93670dba1b1c6dd94c12632647476d80bb016e3c5c7d58f28a6cf5da448299a51b4223f4484926b2a6e415485788ff2b32028499d82151f8241dc2348e2b31c60b246d58f7f04920c4c21c936711fa42bcacc88ff10ae165c79153678b2e607c901803701764aec90e4e2b91fa242493581fd1b42013c12483130872085405099ef24324104a3080bb1c5664c4794831d0da2510c901885726cd5da648288fd042a028482a8fc1334a3bec6d0804f12120c4cacc84391206235cbb4875705920b2c6d592caaed324241248313087223f4050921932f665fc82094611c563ca4835831f2ed23d0ace3c90904920c4cce352cb91fa1a8c868952d016a3c5c7c85769aed24b2c22c5055b34a24146d0890904920c4cacc8439028a04fc7c0997d243265fc19c826d20aa4c2ab65c8572892435282ac8fd009e028436882ab20aa03a4c0f92ba9df7013c4848249062642bc47f8905042a02841f899fb2aae3f04cbe93a10232499c2cb818129ea17a48e496271df65124b6590bcb34b242418995990872349c63b8a9711fa42bc5848f6111fe64244828215014251a45cd91e90fb21b44351886f098a5d6cc4799a51a06388c3ab82c9059632cca6c8c8b1f8254bc5ab890316de3f8c70f97332bee580cac387bb150a596482e8cf32a96470c3758f73335e39d4612955f28fe30b463f954730cd388ecd28d032b3247a4262886f0da230e44848249062610e46938c77152e642447e90af16123d84b6888ff120a0854050946917364864cbd997f16ae4fc4c6497332bee4174711886f028a3faccf64e23a6763f040fe94611e5241ac542956b1916388c7f293bf27421f64acc886f0da21a8cc4791e9098a24241248313087223f485788ff120a0854050946311ae54bcc909697313e556c84d91371dbe395ca0595372b794efe4818b6f32d241dc7b999af08d2580c65990ff19e64c6caaf925f18fe06ecac48b832cfd3c06a2192bab34b566443786d123d213144848313087223f485788ff120a085405099a50eae0b2416594d91f8254bc48181a92226580acd2c32b0872497c1b3859706561b44c0f96b2aa5f1a8c3ec88fd11ae421ca9691813266039c05a8eeb1e2e3b6aaccc8fd215e5664483905b11fd681e64f8ca106020c249e05599920a23f410a80a12b323f0499d9a072a5e1074209846508d2243419590af334a49a4780997d06f604649ff59a5b40e54bc20e8909062665fc48288fd0142486464590af16120854acc8fc133de55ac5428fdb17362a5c7b099092da22d5c9f8973331924e843a98cb3121a0cac21c8d2718ee23fca348c392bee1f64368905d334a23f4857905b11fd6696cd294cb277e4ae2cd2ca971ec26424b688b5727e25ccc6129679121a40bc682890316da669ccb291710c0245bc7b98c7f256e59fc6798c932b4a5ab496095c52a4a347c947907d20464134a128cf720b26694be253bfab5a18048b7909b277d66968cb99a525c9669e7b08b6112062db4bcf91711ee6669aaccc905340e07840a2952f083a104c3a988fd215e23fc05087d90da2655470a905b120d385648497f7121a0cac90c97d1219242a470a8edb022647c443f94dd2d6554be4829a0708ca11a4486832b121223f485788ff042a0284a97804f07e2566499d949b0eae0b2420882cb21be565cacd87e9063a3f949ba90a923e21a9414d81190f1a65f47c093e9120e51f478786c710ae660c75b8ee927ed526e48288fd042a0284acc8fc1267654bcd03846508d224341958909087242bc92f84431e02241c47e90af1fda23fa780d3a107e223f40278909087223fc10a80a10626092493494ab28c265f4acb811924ce0c742cb818129ea510c2f48f00ab3354bc47e90af120a2434cfd89071fda23faa97c909120a243419584391916681c659895f205e34146938c77152e642447e90af16123d84b6888ff042a0284a348b9b18721f64368952f26762d5c9f898c92e6657dc82e95990eae1044caa8a852ad652c4a4d8907184a0924ab489092936241c1248c25152e23f4a3490af1612241410a80a12a5e2d5cd03933b2b322a14a5886d10fb21d5ccaa841118ee64247b096d1173663249f897332bee417461c890d0872322c659846508d2257c8178d051a4e45c4b3499af185a3104cc48b6d023a37a47f3972b18fe33ccaaf598998ee2a5cc848b091ec25b445ab98c927e25cccafb905d150a52c48b89669335e30946168d272afe31fc679955eaad3240c5b799692ad204746f48f73185a4adca65986318fe324cb5695c51e0a4b04c0c9023283a4a3c68f974920b2327c7eb82cf01d2544a7f3c90d2cda567ccae81d11fce0c2435298c32f81526e47e90af1fda23faacccc77152e642447e90af16123d84b688b9b120a2d5cc6493f12e6657dc82e8b6118722424486832b0872322cd038cb308ca11a44af902f1a0a349caf5925f12062db4bcf844322e266bcacf92b72b3223f48578fed11fd56664838c25062665fc6169599188255ac9c6972b2cfe31fcb888c9325ca5ab4be2949aaa5f30e44848905121a0cac21c8c8b340e))) (q (ReplayFast.packedGroup 6 0x66ae61c8a971ec26424b688b5727e25cccb3c890d205e33cc8b68c8b1a4e341465996172b4a2a14ab592c129623cfc6168c412e5644a49d195c52a4a347c9fa942519ee41646498c7f18ea1dd4cd5965aa68763d446695992f361804486832b120a23f405086d1028a1d0485788ff08324d0c48281411e36077cc7a840f083206cc46695990c02243419588fd01421b440a28741115a42bc47f82411c9e54a4cb38e870cca199c73994491066655c6fb837d1f22450c8a096012ac24dbcc998ee70d4a3f64cd28dd720fd3a1e3009599115a54a448281411e3609040ef840f03660cac0a288fd01423a1ca24963932ae37dca7a837d1f22450cab74e8791fa42bc47f99670c020cacacc88ad120a02844228e8710e653d48fc837f06fa3e448a196010ca2192c7d09616a687241c42b884510ce4d8433286671ce54d8647f890710ae4d849a187d9269d39ce3ec8145121a23f40509477108a21cc8a495b92f923f9435299a5215237c4739907eb1eb242c54b88fd215e2c247b098dd17366424b688905014208545ab93f12e6657dcc7a939d212630e4bd3973b2b3245b464592b3028640540d9890d07ca3ebc682902f2d86241ccdb916125524e8c67992bd258233cc486902f22da322c481917116da34145ab88fd28d22a5c5cd8a851ee659fc8628c8119265ea4a928d1f2d06408ca0e912b284a33dc6599058a217241447e82150142050c80a89031f824e849ce81b3225a0cf41f28faf2b3242bc47f96c3120e1b0442b93432216392c916917b0c9e03bc7d192612b4e15947c687610ec644e2c7ac90d12160cac47e8905014263d4acc916d19162434485902f19e6349c6828a9711fa42bc5848f6131ba2e6cc8496d1120a028410a8b5727e25cccafb8b611872415480a979f2f4e5cec9598f6132125b445ab93f12e6630e45b0979f2f4e45b464594691966569496098191ee250749478d1f2a4a57149d195a3150a669ac7ac9032d4206a483b8fa729b2381c0be8fceab474aa4ad19942a0ab56648b68c8b152e23f48578b091ec263745cd99092da22d5c9f897332bee2d8461c9055295a5e7cbd3973b256656645cd8a9711fa42bc5848f6116ae349c82a8b61295a5e7c5b6890b16123d84c8496d116ae4fc4b998c392f4e45c48b68c8b121a40bc6798d0528d22a147b9967f185e63d4ca193a3257a4b04c0c8f71283a4a3c68f952519665712b9dd5073296568e8b095a2a0ab24140a0813f22e256648b68c8b121a242c8178cf31a4e341454b88fd215e2c247b098dd17366424b688b5727e25cccafb946903be41547c08cb318ea417495995a5258260647b8941d251e347ca9295c5274666bcb348a85296141568b68c8b121a40bc1958d0516123d84c8496d127e25ccc5b08c392f2a3e9c21c979f18ea4174cd792b327464af496098191ee250749478d1f2a4a5ea46498c7f150a669aaccc8fd215e23fc4828215014256647d7846d273a06cc82a973b25324beab9dc9052b3211b447e80a120aa0854b9d8143202a240ca37890aae77566482a973b1fde24140a188fd042a02842369015120642bc47f998f304656cab9dc90d121640bc6798d0518ee23f4acc8905014208547d7846d273a06cc97d8a97215e2c247b0909302860f94b618c23185a5cec63f8b9b202a240c8b88b5728d22db47e08a851ee659fc86292e732125b44c638ecf335e5ab464592e52f4a549468f98dd2bb2417495b92bd258255ac6598c7717362c247b9967f218a4b9c679890b274224149c08b091ee659fc8628c7719164b94486902f1a0a64b467b9425225641f48118f4d25d250d48cb5055ab32241447e80a1042a3ebc236939d0366050c7e092fb270241544829599028623f410a80a108da405448189091f5e3f049ce81b32a5e235c8c9804f0af644b483a875705924fa405b959b2a5a3f9434c915aa0eb2414a97959711fa42bc47f90552b32050c10a80a108da4054481939d03663ebc8c989091f82242ca3192fb10ae0ccc99f98710872235c027857b225a07f49d0933b20ea56a491c83331206235c482846d0d4a1a6434f930b26de5fac9298edf2fc948e691c92351e5e44bc48488fd01423c3c25393e92ab6090ca30952ca25f44bc9b796891db948d641f883b2469565e47e80a1063a03b4acb552f920a566447e80a108da4e740d982151f5e4bec82a952f12154bee4858333121210e448392fb06263e64be18f811c39395eae2905933ad54be3519599120a23f40508909042a11b49ce87d90286405448188d7331e1b4421c8fc1215e23fca31886f10ae54bcc4787570ea2556c89b8edf1cae609c78d9391048613ec721921aa0ab5664486833d07ca341463b8a9711fa42bc5848f6132125b44482814308da631c050939d1d9e637484995d920ba085480a890322e224247d781b316da3f045ab94691736242c679902f2d86322c65989071846494461692b72b4a4b0482a9193233a4cfcd0393a32b8a549468f968320465074895942519ee41646498c7f1c6659fc5428f72a0ab241c486902f1a0a31dc584973b18fe324cb5695c52a4a347cb419023283a44aca128cf72ad664b2b61d2fb2d855666acc890ab34b05dc0bd9256ab33566447e90af11fe5fc4cd24f01849210e484d83091dce3c02a97c8d723d21a8c43784c52a5d669647e90af11fe) (q (ReplayFast.packedGroup 6 0x33cc7df4fe7920605040a2846d1a4e257c10a890d2d423c9ca6b94d9260e01fc70b94772892242cced90c904821024cab5863a6763f049d08b572f36240c5b799691ee65cec61698632566568c9d195c51e0a242c6798fe710de5fc435191c32c0646247df4fe792061f6439e916d191630e44868d051e4e1134195902f2a4a3f9403f92c11a3e40e4a65928f2a8e41f4b3f9023209a509467b9059192631fcca88fe718e940e63ca9038af372c245ab94b1187264247b096d12506458cb9996790fb21cf48b68c8b0da2349c47f9171273659a4b9d8c2d2566310467995a52f361804ced95c5274666bcad190a1334e18cc31a968caf373414486890b205e4b046798b57296245c4b348e4f32123d84b68928322c65ccc3ec916d191630e4a7d979b335e568c63a993f2e561dd47269176af374e8cae299db2a4a5e6c68f928b251e5cac83e9023209a509467b9059192631fcca88c75214259fc3ba95b91ee63aecb004fbf9cea444c7df8d030f324284ab34e17921a047422691571c2e5b129a1c8fd215e23fcacc98f5120a11b436887d91e6a4e6c050873d0f7607840a0813f306e3094c858b9b152e64245848f612da251a4542928322c65cccafb8cb31a4e257c8b88c3932122c247b096d1150a4a0c8b197332cf245b46458b57296259a4b9d8c2d256631048b88b09150a2d5ca58966932123d84b68928322c65ccc8b68c8b26861804cde5343a2e22c245428b57296259a4c848f612da24a0c8b1973322da322c36888ff29f6242c679939d2b4a5f229cdc6a32736470acdeccf32b4a242ccde99b2af931074cdecf8133b631d4ae299af27454e76486902f065634148b88a85296259a43e387d90e7a45b46458c3919e6569496099b32f3623349a7928b2e56568c9d195c52a4a347c947907d20464134a128cf720b2324c63f995118ea59fcbfb8f7329962db2cd9c90d32123d84b68928322c65ccc61c99db2b8a4e8ccd795a318ea57accd3584f8d461f64c2758f5b1ea241447e80a1042a566485788ff3366050c9ce8fc1202a44b49d0890329f6235c351873d10de1b44c9959b3b1ea1a8cacc88fd215e2414050821511fe21bccd998f5337a23f485797f111fd66f648588fd215e23fc48280a1042a5664c7a886f028266f409f86d123d21314bad97c931aa33cc6598c8b22da2a5c5848f6131ba2e6cc8496d116ae4fc4b9995f71f0231d482e92b32b4a1a8c3ec988f0e9a349ca3493430fb21a8c8b68c8b152e3d84c8496d116ae4fc4b998c3911fa51a446b8e4f297a4e54a95936f1ef615a49308a852ad618cca5899a71e7e31fccd78e56a6872dbc9a18b091ec22d845bb99092da24fc4b998c392c6e59a4cd793a32b8a675c82c8c9318fe5624b3f8a851ee54d0e47e8905042a63d443786d12b321a8c3ec988f32663ef4aea8179223566ce7e090152a9a4e84481912d11ae518ccd9934329f71934a7d4e5799264ac472b57c98d461f64c47874d11fa02840d48f1b083e102c4818e071c066144be493952a5a1e6c7758f91220248041be8e82b37b24140a298f510de23f485788ff337a63d447e90af120a050478d89050352240c77288ff331e1f64b1695b2b37b66f448288fd014208548d681f731ea616cb4090af11fe6354368814510de1a8cacc95ab08663a6448288fd014208548d681f731ea616c85788ff31aa1b4443786a32b324bf421991e92eb6393ccc7873d32661314732936f2a56434477585692a5a43b47f28f9101da02dc05c876b274e091488095191c6a56cca218e5b20e6480a74cc90323d25d6c39e87d9089a462422584c5278a64cca9692c71dd615a474c80ed016e02e47c896272886442aad5d85b0da221bc35197952b5648ec9a159bd9fd6241a885c24524054d0e39e9932b1eb2434c7a9343120a23f4050939d0846442c4855343ab3263d4456890511fa028410a90af11fe4d0c7e09015280e4e8448193d122f666f44858c8b2b3245b454b88fd215e2c247b098dd17366424b688905014208545ab93f12e6657dc61c8b6126864054bcf97a72e764acc7e093a1120663d4456940722f64f4494588ff28d2393c76e9635335623f4857859711fd66aec50885728923094cd55343ab3245b464598f50e8222b44868a9711fa42bc5848f6131ba2e6cc8496d1120a028410a8b5727e25cccafb88ff28d2051409f814126861084707841708463e04a6c91ad31aa585c63a8ee12d42393c36887d90f8a1f0c82e95c90c025e6ccb39587120e309495993d1121639649458edd2c6a66acb088e730bf2472a9a1c90b120a23f405086d1028a5664c7a8741121a085485788ff2686240c0d498d51e4e535c7f2980926c2226443b8840a6c34d8448288fd042a24349a18903089a06a408e93b92b3263d43a090af11fe0284c6a94d71e4e3f94c0496672a2e322c8b68a9716123d84c6e8b9b32125b445ab93f12e6657dc86d8c7520ba4acc0a294692dc2215ca248c2533555b86368887710894d86483936110ae224ca39580986561e6427686612d1a6024b705343b1ea241447e80a10da20514acc916d19161d044568a97215e2c247b098dd17366424b68821516ae4fc4b9995f7187223fca3486012f3623349a191ad31aa4f449b0928b1d0e215ca248c252cf2541c9598e4f1dba58d4cd54e87920a051436888771089) (ReplayFast.packedGroup 6 0x3094c858b9b152e2c247b099093406387cb9995d731ea240cc7195990e7a257c8b69469278967769d199dca2273e049359040a78b2a5c5848f613212387cb998b6f120632cc6938c8b11fe23f43ec86a310de5fc486887bb2cb24f14b0190a1185a444c82e990d1a064accad29566b40723f485788ff318a61c4482846d028a3fa40a0813f31ea5664a3188d73406638c718944912163f2436e8dbb1dc24d6c280993d2a6e1ebc12095ed2c093f2647e90af11fe38c442898f5120a680cc629599009e0854050952cabdb45549cc8f7f080e37daa96c8d70e7a23f43ec86a321a254ac3dd952d340a1e5c31480ef2bda3e847e492469c632414c3898c511fa42bc47f846d1c613fa642b86c71fd1680ec6288d711fa42bc47f9463120a61c40f08141027e119423498f52b3208540509a0310ae512448598670dba36ec770935b0a0264f4a9b87af048258148aa9399056a101ccab8df72f0a3dfc9b59728b0cf23f485788ff3406215c6128b9b152e642447e90af16123d84a6896d1320e5cccaeb8cf312162db44829871318a56648d988d722e21cf4659846d1a4e45b464598f5009e085405094691c9e1f6435190d10f762a148c0952d21424a0c073905d2f3e579c9598c2d24a25694b97986716ae3dcad01c8fd215e2414c3898c511fe11b47185871ab3261c4c1b8906b0e35664c7a890511fa028410a98c5215e23fcc388a9711fa42bc5848f6131ba2e6cc8496d1120a2d5c9f8973311fe680c42b8c252bae33cc485885110aa512470b890303522dbcc7a8cb30286349c0a291732b321cf464598c528d21f64cd486d110de5fc4b1e8a852cb21eecb01966b11a23dcc616942b101e2024b8f967f321a652cca28d031a2e449c85b5871a02a240c46b890b30e260dcb1e96111c63663c4379848a1bf23f4a349658b40724140a18145318a1b4479157df915a1fdcb1098a49c2f63d447e90af2b32631447f88d71c2e215ca24963d1215385ec628905028605143688f22ac7b24146d0873d11fa013c10a80a10fb21b44351952b0f7654b47f287c72c7a0a8414a91cf22aa02dc1208f1b24c56316acc98c5306e241ac62c90531ea368448683f12b2e23f40278215014263144af846908ca385c4858905318a11b4693846508d25664c7a88fd17362a5c8578b091ec22d5c5b0890d07e2565c10a80a128d20cacbef98c516ae2e6c54b88fd215e2c247b099092da24fc4b9998c916c263d44828da1027e680cbcf95d916da0784679890d065645c4659846d1a4e119423495990e7a45b46458215014251a43688e4f0fb260dc3dd8c25150a1f1c6168f732fa26434ca598672566568cad293a32b8a676c209998321be524cacd57dfa6764dd48ab8b6d2f3e5f7c8ce4e1792065a84a6b811d31c6584c22693071c2e536486f93ff056e00dc8f38fc11c62509a8cecf6132125b449f89733319257646799171196645b46458e4f306e30945428c2d1ee66434ca598672566568cd0057df91fa013c20990df21521a94bef5a03921a0cac1f898b92bde680ac62c90b11fa241405098f5318a24348ce959917362a5c8578b091ec22d5c5b083f12b2e0854a34832b1bb663648d698d51a4e07f40fb937522ae2db4bcf8b091ec26424b688b5727e25cccc6495d919662434817832b22e21cf48b68c8b1a0a1b4472787d9306e1eec6128a85185a33cc7b9990d3296619c95995a32b4a4e8c96095c533b654943008d1f27ea509467b9059282a324ca8f8c7f29ea31d421c91f8a80b5714a5193a2b18b243448289032d4206a4b0998c49bb7243419588fd233a24146d083f12b2e013c10a80a11e36376c129926901d20adc01b841523ce42a492b819106f605b49e08fc09bb7243419588fd233a24146d083f12b2e08540508f1b04a649a420a840b330642a492b80e706f60de4acd93c11bb63f040b691d726ea510ca024f3588723e04bca58f5ab3263d4c1b8906a82b1d9c3ba9414b1eb2414c7a846d0da232cc693846508d2257c61c9599152e642447e90af16123d84b6888ff042a0284a348b9b191645b439e87d9306e3cd43dd8c25150a55acc85928322c65cccafb967930c630e4acc890531ea60dc6128b9b152e642447e90af16123d84b689469150a4a0c8b197332cf2642cafb916d191623fc7f388fd215e23fcacc98f5120a11b436887d91e6a4e6c8b88141027e30e4c1b8c2517362a5cc848b091ec25b44a348a852506458cb999679321657dc8b68c8b1966349c4af8b57296259a4b9d92b32f921804cde57c99872566448298f508da60dc612917117362a5c47e9469215e2c245428b57296259a48b68c8b321664247b096d12506458cb9995f72cf25cec95988ff0da21f6479a939b028204fc6598d2719e65694be4959922da322c48298f508da60dc612990b17362a5cc8488fd215e2c247b096d128d21cf4542928322c65cccafb8c392cf245c45ab94b12cd25cec9598cb311fe1b443ec87bb028a3cd49cd93430cca30b46208cf32b4a2434485832b01421f1c0f097d132ce1f14693895f33664e74456841308123bacab08e7322865124a6f4fe792062dbcb2c973b185a4acc7f393a32b462d5cabf4fe7920623f4050846d0da21cf43ec87bb0f8e0784be881451e6a45b46458cb31a4e257c10a95c51e0a3f9cc12886f0d46470cb0191891216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x676cbcf94049e030c047804e818eaa3a0288fc90521b6078423284691216241409f890902823e040a28313318a140c368890d042a0284cbd9219087265fca6c95ad223e110c70a4fa78656242a86dc90d215e23fc4828215014263143f390db1f4e436c8b690af16123db448280a1042a2d5c95f983330e234144868c39191663145cd924326763f0480a954d274207f4c83912d03665ccc95295f7121633cc195902f2c8e349c9a095d5208e42ac7d88da500625a3c84997a72e764acc6da8c750626092416e82d12b7e4cbc07380d301da43247ec93ad23f2510ca7a99591c71411ec6290af120a028410a90db24863f049d0954d225a4d0446695d5121a61c40d9890b0656591c693902f19e62c247b68b57257e4054c83983317365ccc95295f722da341461c8c8b208e3d427d3c9032d4206a483b94ad2672047422694d931aa3c9ca6b81fd27723b941a08fe5019e036406d9147275a40e47d38e0f1c0e49748548fcf1c5e37ec1ef817127820c3c7108edb006e63727d3c6d1228e3e9c79b96172c36598429e853b0f8a58842b293e321fa670ac6ec2c123cd3ec68b68c8b1f023d4663a905d256636d29a0d3410a0623fcc4f91371ea1490ec62850321b645b48578b091eda2414050821516ae4afcc388d05121a322c5cd8143028a0504693873d121633cc195902f248663547d885fd0c023cd463a8cb32d1e63749f88b612e6657dc82e92b32b4a4b04c0c8f71283a4a3c68f95252b8a4e8ccd7979f0c6a627cb304fb19c9e45b45848f6d16ae4afc47f8c3919162e6ca7d8f512baa2334c178f8f18ea506c659928b1dba12e4b4798dd27e24ab4b99905d2566569496098191ee250749478d1f2a4a57149d197452cf23ec46124f5191fe53ec8ac86d10e7a140cc4f97b71ea21e5c3c98e791c8215949ab941924c221549c58ea50cee5c2a73cd4651cf1490e8b68f6d16ae4afcc198c3919162e6c48281a9320e5ccc95295f7248631d482e92b31b6b45648b68c8b19665694960968f2126528c9d195c52a4a347c947907d1ee25074734d61b2b91490e368873d1f0210e4a2e97b70ed2499286dd0db1215492e90d924b2485436e482821521b65534c6280a112123f0480a8903121a0cac857987117362c247b68b57257e641cb998c7730664a94afb905d0366591c69390cb062639a46d98db52a7d39a6482821521b65534c6290af121a028448486d11f824e8480a8903225a61c45cd8b091eda2d5c95f99072e6631dcc1992a52bee41740d9832b2c8e349c8658edf0062496420a8423196633cc8178d051872322cb47909329464adcad292c130323dc4a0e928f1a3e5494ae293a3193e0b3c0188da5062624343f3932f219242a43529444a4b3242412484390656140c18988ff32fe4864cf7945d24b23f6cc4f90811db21594734885728924aec90190f926f1432e6798909049210e4486902f0656140c482912d27420c4c63b8b0911fe30e46458f811e3665fc90c99ef28ba49647ed90cb22de3b9cb47919721264acca518c8b2136465cbdb8753292d432e7ec90cb2c2253d4b26564787ca3e64b235259921210e428199ef28ba3f6cc4f9081226d436e484890d120a028486d92591215436e86d890aac9b242411f964d24365174925cfdb1cd1525e68293a3257a4b04c0c8f71283a4a3c68f95251966571292cd8c50a0624140a1821530e224240a08f81028a0c4c368890d215e23fc3f3997b065610e490c99ef29b25174a1c8fdb24b2525c3a986012f6e1e7cb0d8f37307e3c7c29e88552c063a9492552598656242421c945d06264864cbf850301425e54823925903be1124a0f911f849210e419583132fa23f6486583c9223e483c13f930b24521a9476d96971dd637d46f9830123ae3c02734c8ff1cd249348b7909b26de1a54b4b5871920a04fc0d8954cb18b631448288fd215e23fcc38846d2b32241c2cb8fe8ab331b4448288fd215e23fcacc98f5318a61c42369a03042a0284ca1890331c633cc659916d19162e6c54b8b091ec26424b688b5727e25cccc64946916de1cf4b2c95d9267611a42329597121643fc8d98c25185a6434ca592b32b4a3684693895f0fb21a8c43797f1278a1eecb0195d5101e340c9609819204650749478d1f2a4a57149d1994518ea428488998c32a4d46ce2cb8fe8b2871b444829871318a23f4857846d11fe650c47e90af11fe5664c628905042a0284c7a804f22e646cc428952cb287165c79151b38da22e6c54b88fd215e2c247b099092da224140509a0316ae4fc4b9998c916c25e7caec8b6d30e26314acc91b322e24cec39e8cb308da349c232846922da322cc7a959711fe51a45428f732cfe30bcc86994b2566650c2cb8fe8b2873094893972b32864e8cae28f05121633cc87f87d90d465cbc3dd5a03920a61c423698c511fa42bc47f81451fd2241c3689a02ab9b1f1433395ccb40723f485788ff318a61c4482846d028a3fa4612990b17362a5c5848f613212680c70f97332bae240cc7a8141027e5664659846508d245b4645959728d23c8c4858cf32ace5754464911318ea417495995a51182232446888ff19e6242c54b8b091ec2642470f973316de240c39e8cb31a4e45b464599a910de4e2cb2c96031dde494440790ff33b9559e47e90af11fe2414c38846d028a6314679890b1fd2) (ReplayFast.packedGroup 6 0x140c36887e71c82149425f94a71eae3984bcb909b26de19b42b48ec121d945beada8ed922de1594780972324955ff686d97fd29e64d32bfed7fd11fe00ec48281f9026224344848313241a01d448591871e1a5032bfec90d2ffa242c1958909049210e4bac89052c8200ec18990db27a653cc9a653d3920a07e49e982172ada482abfec90d12160cacc6285031212436c3f397fd305e627c86592632c8a5e842ce91210b363fccada955b28ca5572b22d8c50a062424486890b06565ff4c17989f0626436c3f3890524c64e840fb97a12c8a55347f982172f7656d49f291a90eae587caae8e631cce448ca3251a99212242c195982f08725e54cbf92190ea63c04bdb549da93a4e3a865d8c50a060cacc17989f0fce2414a7980a721963b8cc3891352f7646a4ada955b2c3d432e3688f371e695e8648281f703fa24341958cb3121263145cd8143027e05047c092ff089260cabfed0db0b2e5ff4a79934caffb3414486890b205e33cc6598c8b1736436c54a990916123d8448281a929a25b44c5b8ecf2bee30e484997a72e7631dca5192b72b4a4b045ab81b303620cac484843906266314bfe96471a4e5e8421198191ee250749478d1f2a4a57149d192a1193e328464982cf0f463c5c63f9387150a669abd0d7fd2f4224344858905036206cc19596471a4e2e6c86d8a9532122c247b081a929a25b44c5b8ecf2bee30e484997a72e76631476f97bb21963f02bd0c90d121624140d881b30656591c693933b1a0a40bc6798cb319162e6c86d8a9532122c247b081a929a25b44c5b8ecf2bee30e484997a72e7631dca5192b72b4a4b0489689090872631428183130fce56b4cbf92192f42242ccf7912d121a1b449d080bb24b15e867e08e9f042e4f94780878b0ea65e82bfecd05121a242c8178cf31966322c5cd90db152a64245848f61120a06a4a6896d1316e3b3cafb8c3921265e9cb9d8c7729464adcad292c1036606c4896832b1212092421c98c50a061b4418987e7028605040ef94d91a4e3e0477297fd1fb63a04b6586d112120c4c3f38c8b0a4a12fcb0d94a71eae468c78794972a2e482ab65ced92f421064c1f8da328925b2cb6b8e00af432424189890b24322d5c584890d205e33cc6828c771872322cc0c8f71283a4a3c68f95252b8a4e8c9508ca119261e8c1828c7f270e2a14cd3551781f63f5ab0fd61f2bc5389e4398e26ab272a145b68c392b12669cb3f959324b6545c9c697a11dd662bcbce57bb8fce149425f8e10a1b7631486d96e7215e23fc482911f120606a4b1f86d110de5b9cbdd853b2c06647c84a511fb08e518caad50dba15e23fc4828215014263143f3890d21b611b44af86d1223e240c79394d71fca01fcce196190e7a14ec81c87bb0f8e603c481890d12be3c9c03f844d023a5a8410a81e129b23e9cbe8890b22a24324b05580f9f824e84485832b299621dca679603200659842b2980eb387447c481890d120a436c4af8f2700fe63147f2844d042a535c368924308da42bc47f80a10fce242418999c312120c4c486844d0da202840a2813f028207847c08e151215670e7e093a112160caca658439049221dcb018da32bd661f43ab82c90a76670c801947f226e5984a6799e91dc63a542b2803731124cba6d1d61b1e3d447ec6290db120a1b449218cb308da349c232846912be24348578b091eda23fc10a80a10fce30e46458b9b0a06447c8b698372c321cf461285250a661eecc8595c9245a5a3cb688da3121642bc86d890508da1b44c629243223e586429287e70e7a1eec0f08141027e2c247b6968f2da214cc91695c90a7a60dc6128e4f22da32cc693895f19164e7c2088f8118ea2d5c679990b121a24140508c3917364fc45b097332bee59e482e92b32b4a676cae293a3335e5d14bcf966700fe039cbdc97c0a73f33cc8578b091eda5a3cb6887c7321645b4c628503121a241405087e71872322c5cd99812e6657dcb3c901518ea417495995a533b657149d199af2e8a3934b33936f01ce4e7ca49914129b22d5c6f08ee516c256d4bcf8f932f81368e99d8fc127422d5c9f88b6119e65cccafb9679336210446d1873d0a061f9c3b987690eea55bc3c685652aa1368e63a905d25665694ced95c5274666bcba2979f2cce567c03f81d52f81554634d9464b3632434485832b19e645b4645901518ea417495995a533b657149d199af2e8a5e7cac790fb336140563b484392b5a1e2a88fc90b215e241410a80a1223e3f049d0933b12120c4cc6290db0da232cc236846508d2257c48687e717360cac21c9833202a1d5c20882c92b0e00c429e853b2aa23f6c6d1869b2ec9368e36887e70f763b7c921890d11fe44dcb3095b532ce1594c8b8da311862354ab7924d1da2192c9d28ec91de25daa6d1cda30492140c48687e73102457c35290a924ae0dfc1be887f28ee54fc384944931d155460188da312120924189890d2b7e487499780e701da55447ec90a928861a941849086a02b2414050911f2676242486d86d119661194234895f08da42bcc6287e7173660cc7c095871dc6519434d9764a487148cc8f5833921210e4486832b16123db45ab92bf062631dc2818d270fce30e490c95ad2d1e4fc45b098c92e6657dc82e940506020c249ba94432d6550166798c77121224346458ca10f164acc3a995a52bd6)) (q (ReplayFast.packedGroup 6 0x63143f389051dfe496c33890dab3e35a0ccf850db90ee4dc4c5957fdb18a1f9c48297fd21b61a8c9e58903041a06a4b1f86d10e7a5bf4b0c9243215a470c47f50dbaffa45b486d8a95321263143f38c3919162e6c482890d1f62240c5b7820d035258fc08e844d2c56349c9dc8fe50da21cf481c96fd196660dc9218a85215a309447f8b0916ae642c7b092bf27e22d844858cf32e662ddc19594cb2bee59e443b95472c0659a46d1973b185a4acc62095a533b657149d195a32e563954c104fb198725ff44828fb111fe04c439e96fd1b6a44ccc1b8c25173642b410690db152a64245858f612da2641cb99967929a257dcc6281f900761b443f387bb0f8e377c659846d1a4e4564bdd95c9042e4cec281890d16ae2d8448599b123c60cac20399349f6336d4c6297fd0e7a2414b7e91590da224348b690db152a64243f38c3919162e6c7d8907703f200ec8569133041a085cbdd846d2b92349c65998370f76242c6799977184a1f1c7868c753216377cb3692ad20ba4accad299db2b8a4e8cba296792e66641c5ab92bea0ef5ff4c6291592c321494ae49837184a642c36887e70e7a1eec65990db152a64245848f612da23ec46da89052dfa2e6c5ab93f116c25cccafb890b19e641dc23699a92b6a1a6ca2259a996ae60dc61286d10fce1cf43dd961919662c245428e4f17362414cd4820d1fc24e84bcd94fb2f3966a66938f6116c24564b0c85252b921b445b6979f33524674cb38867155a44dc2979002b3533d845b091592c321494ae486d10fce1cf43dd87c53352389c727850316da5e7c8ce8aad296e5e74298891b11864f9283bc90d065640bc61c9679267634148b68c8b318a2e6c482926320ee5534c9d987d03fa5e7c10b934118ea5cec616986d29464acc620843327465694acf95c525825caca92959398fe679668f8c932d0641647b88cf733c93ec6c6297fd0e7a2a1471386d121b62a543f38b9b120a050c0a2813132ce32ccc1b961933521eec61287c53216373c33294b72f3764245848f612da22d5c9f897332bee5e6a6e7c73d123645246e74db5920a5ff439e96fd318a4564727916d21b62a544af8db5120a257cbfe873d2dfa63148ac8e4f22da436c54a8fb12b2642b4bdd95c919665012ac9cfb1120a06a486d8a9532122d5c95f990722e22db47b78b9b2e664a94afb81b30362257c89697fd0e7a5bf4c62890d22da30e46458b091ec2424cbd3973b2b264accad193a3121633cc1959647257a349cb779159119a5724292955caddf5bbcced4db591fe04c485697bb2b9232cca024fb1920a06a486d8a9532122d5c95f990722e22db47b78b9b2e664a94afb81b112be6314bfe873d0da2140c682890d22da1f9c61c8c8b028604c40a08d2716123d8484997a72e764acc4858cf3205e3ec43dd8db5202a31d26e7c8c32f6d4d06281989f2b6a4d02a02ca85120a07e4486890b036606c419596471a4e06a4c848b57257e641c8b88b6d1ede2e6cb9992a52bee40bc6798d05191663148568e9f042e65dc63a905d2566569496098191ee250749478d1f2a4a57149d199af21263bfc9b8979cb2ef242c1e9803b03f20cacb20920f2ada5acaaaec73d0a061f9c9a0955d27423a7ac3ec73d305e1da4bdb5593a2e219c4ac957fdb18a1f9c482890906261b44bfe8903041a06a4c3e88ff026207e401d9641215a5534a7984692b0e65dc485587d920a5ff448181a92c7e1b44c62987d2dce21bc9219404b0fb2414bfe8903035208343688909318a1f9c486811d089a61f409881f9215a373ca7980a72b0e3cdc820890ab0fb5ff4481890d089a047448281a92c7e349c1068b6f0da231dc48490db152a642464598c517362c247b08fe31c3e5cccafb905d121633cc19593531966490cc3e98c512122414bfe8903121a242c36881a9248632cc124843918ee2e6c86d8a9532122c247b08fe31c3e5cccafb905d041a113408e93b92c7e349c61c8c8b028a04fc0a099e91f0236bc6d8921b2bd64ebc6d19913150a3d8c95c587daa9a21dc23484652c06368cc3e94f3150a3f04d038b5725662d84ad28b7733b657149d199af2cd2459cb9c5405a12a580abfec6d1318a53143688909062663143f38905121a5ff42348465280a23fc09881f90076242c21c8249065665dcbac95872ada5282cbbc8ff32ee47aaa02d0db280a53cc9a65405921a242c1958909049210e448297fd08ca11a4189940503f200ecbac956d24155016486890b120a5ff4659846d318a1b44921846508d2257c48487e7280a4cec7a3933b196663143f38b9b120a1494ac398329e8f3d1c8b78597120a5ff436898c50fce1d5c3dd841d121a490c2328469322e1a6ca225917a742242c195890904920c4cada8ed91dc615947c0991700624d5c25792d525a64b443e893111da2423c76a9576a6af4d5ca2496b3240655b49ba82c12dba48428b7d16f0d3651128b7c90b06560c4c89b8ed91dc63e04018920b2ada5accb0898a09e8f4cec48598c5173660cc4825357a6ae3d1c8e35405a1b62a54c848b091ec25b44486890b065624241248439120a5ff4659846d1a4e6314368924308d2257c7138503062631dc3f38c391736051409f814132ce3e04ad6997f243267bc5ab989f1fb663249f88b612e6657dc82e94050f4e1e7c7db916f1c4e1e7c3d38fb70f46) (q (ReplayFast.packedGroup 6 0x40bc6828cf3120645c45b6929d18464a9cc8492bf320e5cccaeb905d24a24adcad292c130323dc4a0e928f1a3e5494ae293a31f521934abe5939a3c606a4481890d2ffa64f448386c7318a1f741f8945d25e21eeacc6d89b0aea556a849ceff212544ee8c9913aa2bf44b44868419231e495ca798e9f22bd4c1e486890b0656242448281a9120664f40d897fd0366241c36398c50a061f741f888ff10ae4c1c8c9998d0eae10541648f8127c2431cc9c95c12eba3c3c7748eb327ed6636482993d120e24244858439318a06a448195ad33193ace759947f28f63adc7569236a60f31dc48281a9120645c45ab8b6d253a2e6cc9e8c23254e2c247b692bf320e5cccaeb905d121a242c1958cf3121206c4bfe93bd1916349c9838423082a0b247c090c726f65a3c849537b99664f84486902f07e234144829251256e569496098191ee250749478d1f2a4a57149d18c9f19424dec16682cf06020c24a3e9097053a0a848f993ad33c24832983c9050352240cc9e8909121610e448398c52b5a6632cf0c3792781663647f88570352240c281912d291219c499b989b26a215d4cc696c0b3c751948c7545d92122434195843928ba6204bdb86a533c64324cf0593d920a06c448697fd036663143ee83f11b4264f47ee9997260e094c484873d121649a41208415081647cc1bc837b254a00ec1e990bf307e4db485694f32d0a467c3db52a5920a06a45ab81b1121a5ff40d993bd332e2424c62993d121649a45429297257e641c481917116da4a745cd9733254a0fc46d0930704a610546f891f306fa4ebc92b8f071966108cc3c8d27205e33cc39e916d18ea140c3ee8d0519162c24b4790932bb2417495995a52c664b04c0c8f71283a4a3c68f95252b8a4e8c9289971184a30bcb42967f1ee62a549f6853d0a6640fc9c09798b07f0acc187828ca77b63146828905028a04c40a18cf3121a242c81797fd0352240c9de8907028206cc983983f0e7a242421c875728ba24140d489030d8e23fc7ad955b0a0619c4c4e583f8fba241c36388ff10ae60fc48281a916ae2c247b692bf320e240c8b88b6d253a2e6cb9992a51846575c6598d27036244b46458feb22da1f0cb479093185a6434ca592b32b4a4b04c0c8f71283a4a3c68f95252b8a4e8c9288c751f024fea7f5c905036224247c08439120a06a4481945d310223fc3808feaa7f710e4a2e97b727f61dbc3b687712ac2488ac1fd61b307d4ef64868905036653641298141260e0fc4934841502f2495a9fac90322da322c94793f533e2509430088cd115a4ef467b8e7d251659dabfed8c50fce2414bfe89070d8260c4b73937d223e23fcc23820d035242b4a799243201e4254374963f2c95611e4818503308e235c8839490a23f21bc36098c5120a215c88f8903035258fc9219848b06360c439e890d0eae1d4c482890b0656242421c925f089a240c71398c50a0657540fc81312f7660c43a9873d312e2422bddd0ad1d3e5eec92485752ab560c671390af152a2414098890d2ffa241c36098c50fce2e6cb7e90ad150a083448198312ffa241cc1b97fd120e241471396fd215a083448198c5150a42bc54a90db212630e4611917132125b44c5b8ecf2cf266dcad1916117362db47b792a7255a5cec0d8895f225a085c89a81f9121a1b043f3890918ee51c463f87bb121633cc19584392abe242ca0b89031dce374c6e0975f2ada4af4a2e555faabe59f4a288dd5302d557e6458cb31a0a243481789070d82490c2818d272abe23346d1989f2ae160c6899846d1a4e32ccc1b87bb121231dc3e487c1230e60c47f68906b0632c2cc1888cd0c02578ac18ccf3191630e4483916118462db4c84890322e23dbc95392ad20ba3d84b6898992e665e3c95b95a5121a242c8178d052abe676c63f95c5336e4e8cbcf8c9f194260c494155e3841a240c28186c10fce587caf18ea527a94af616b97589c4f5ff447f8e272ffa241cc1b97fd120e1b04a0492bc9c4f241c4828903035258fc7f652bd98ee242495e98c50a062c247b688ff121a5ff448386c122c2308c61c8c8b1736241471387550ea61d443ab9445226e5e542368d27271232ccb4796d125464a9c956905d1eb6556c749890b19e610e4cc095eb2b5a5ccc929978f0c9a4adc8cb9a00af2b4af448697950872242a713c90911fe5ff448389051c4e11b47f64f5b8a4a3d6a713c9052dfa4af4c628e270a065ff448388ff10ae243436087e724c6242c195982f313e6234a22936f2c3e5534c388143028a0504a3999671e6a3e044468ef725fe4ec47c954458bfe17f4ada931fa26e12fc98f52bdaffa241cc1b97fd120e1b04a048c8b2ffa241c8b08c3918462e6c8b88b091eda24140d48b6d1ede4a9c9568b57257e641cb9996792a0e31dcbc792b7121a242c8178cf312be341436098c50fce4af43a98cb32b4a4b04b479093336e31fc64996ad2b8a549468f99f12256509467b905919421e04a2252bd99165ff448391611872308c5cd917116123db448281a916da3dbc95392ad16ae4afcc8397332cf2541c63b978f256e2434485902f19e6257c8968d050d8263143f3968f212666dc63f8c932d5a4af49608cb32b8a549468f9025119a67c4895942519ee4164650878328894096338975e9f27140caea8f932f6e62343369024aebf140cc46975ea1b7) (ReplayFast.packedGroup 6 0x241c39e99970ed23b8c6dd9264aff723fcc62993d120a60f48ac8e692ffa1f74c1a89071b42140c486832b08ca11a44af83f1027e07840f297fb1f9e455cce286a52ada58148a191410c5618d46e699bb1fbd5fee48298c52ffa2434c1e993d08da1f74c1a8907027e665c63a929716125a3cb6891591cd23094c85916d19162e6cc8397332bae417495999db2f3e2d5c5b059db984a45b46598d27191649449d195c51e0a676accbcda10e7a10e41898249332e3e0403995ad05f61e6cbdb583db18a140c486832b120a64f4236895f0fba5ff44848439307a5fec3aa87530ea21d5cad68fdf312e2424cc9890503f204c485798c51d3e4924ca792f10aea427aca7c90933261b1c21c890d0656653ca3299871d1e3a4cad0938930c25c12ca7c5cf23495fee48297fd121a60f4c9e890933261b1c0fc81310656119423498c50fba0fc48c7947129e642b474f820d2ff66204aea817f23e16206281988124921a94783994eb07b2424c1e92630ea6625a931d6fd120960f6c1e8909087224341958905327a1194234895f318a1f74bfe83f12676498caea95ad27c21d5ccbe890511fe64f42368fecb2fb241c189824932fa671c08c921f24ae47c49a9834d0d4a0decab6937522aa421c14d83012999498e48689052ffa498c77d8905327a11b47f688fe9df7241c77d997d1dc638fcaad597d9212555ccbe5263920a5ff4c9e983d26766314bdb98810d4a498c4838905327a11b47f688fea4c72424486832b08ca11a41f89557062665f408c9257329e10449ba8301243160f64868905327a11b447f97fd33f63fb4483593d921664f448297fd307a240cb09820d30e2431c931890d2c565534a6c8dd11fca535c226811d2ee663143ee83f106564544b408fcf1f1e3b9c35296051ffe22543ca8f9d299e4ec2c1ec90b307a5dcc39e993d318a1f7448697fd120a5c6c899926d29e6029486396850f6e241c3e3803b1fba0904980571b921a0cacbb998c5150a32cc482993d307a553410a8a95321208345b68207042e44d48b8873d22da5ff41f88c8b17362c247b096d129a2641cb99971b2baa63dcbec982f30da4f849d78c75086a10cc7a98b572506567c7b9979f2cfe5764617905d32e24acc9d195c51e0a4fd4c9d94f3218e5a141298e0b1c06241c85494ab069645529facc75196624349fa873d0fba5dea9fac907184a61e48938d272e564fd2b8dc905327a60f4aa69773318a140c3ee97fd2c0a5c6ca7987031c215c6e5cd8905327a60f4aa6820d042a2a54c848b091ec25b44c83973329a25dccc628a85121a140cb8d8f072ffa0fc43ee96050d4a653c1bf837d275e4a0cbcf95d90656495c221873d2f6e32cc5b68207042e44d48b8916d1916498cc9d8b5703fa3dccacf967f185e6434a8392b325521cf43ee977aa553241c6128da130f2449c693972b25524e8cae28f0527ea31d4c3e87710ede59c490f53f5921a40bc8b68d05191631fc64990592e923d7468f8cf327e93d4e4868119243e0d3c9ff583d9216241409888ff12a604fcbb998c522b21cf4c9e87dd2ffa24341f8832b307a584c2268fcf218e3e3c35298d53102421c315863524c23d4c2b287671b764992c1ed77322da322cc62890d327a241409f8141028661f463a8b9b02622c247b6983d119a2d5c95f99072e665a3ca688b612f3e576482e92b3196640bc6938d052e0e309492893a32b8a3c1496098191ee250749478d1f19e65492b83c7dd2e0d60f6c62890d327a5dcc482813f028261f463a902f1a0a60f4a7980a1269960f68b68c8b120a04c44a98143307a3094c858b9b16123db4b4796d1320e5cccaeb905d256632cc69398d516ae2d84bcf92512746571478292c119e654949a08d1f2c366762c1ec7dd2e0f1cf4bbd587d86564564c3e8f352b92149436d9706aee764f4c62890d2ffa2414bb98909327a63143ee890d120a140cc1e82cb05925364aa6820d270e44cca7894f306863844c1785cf2e354e1e9c3890aaee7240c106954d2ee6242a9c3cb09150a33ccc628909307a1d5cc9e890d065660bcc46890505960b24a6c954d041a140cb8d8f072ffa0fc4c4086a5329e0df49c3821706f2495c20b8b9b042a2a54c848f612da2641cb9994d116da45c46598c7719164a0cbcf95d920ba4bfc486902f1a0a2e6c4829a0716ae4acc7b995a52cfe4b0461799712a764e8c69395c530f2564a97fd897210560f6c1e890ab3e344accf8583d920a64f4c1e954d040e085c10698c50a0624243ee97fd121a0fc4195843925fe60bc8d784432e361d4c300942f1e0e587c3528ee7329e51741bc9474b07b6314c9e890d2ffa242cbb9c905026223fc0a1814112a604fc0a289090fba5dcc79a89072c361b1c42b983d322164f6c9e9307318a241c3ee9834ab275494bc39592a60f24140d8890d1212242c1958439260e07e492793bd05923e048639115005e085c907956d2eb20b4c16b9486a77b4c1c8578909121610e448298c50352240cad693bd1c7e66329ded3bd120a4c1c0fc890b3272242c48281a91206242421c95ad327a241cc62913b2912663289dd93d120e24140d8890d2ffa06cc9de885712160cac983913b1a4e42bc54a8909230e07e421c8c770d8e63140d489030a062d5c89687dd07e2322c5cd988d31024e1c3528cb322be2a14849890d1216)))) (q (q (ReplayFast.packedGroup 6 0x23fc5cd97f1121a40bc5ab8e4596123db4368890f150a5a3cb688cb311fe5fc46828c391916241cc878c251a4e4fc4b9995f720ba3914401880519e64f0c47e8a972ad651a4a5899a732f25a42cd3ca97184a5a3c7b696d127e25cccb3c99a732ca677a722c6d110ee2102b48cc2d335e310495b92c32b4a31fc960972b2592668472690231fae5a42ce7c90d339e600a9e1d4651ecd65be959996eb2e73f1c48757db920a23fc0a1905aafbb23fcbee97db32e617e49e14e5da526408aa40c90f225a4f6ca4091b4b27b2cbca76816f32b542b69ba82ab300549f6c2b927ca2630d1c1a49130b09f1cf4c275131a2622412b1fd4f31bbd44c686391309c9351947c55231886a48c2795c5231e55613e46b984e9f9f52c4b344f1baada483aa4fd49f2d1d5ff6693928eb18b631448297fd1e363f3c724820d0fba1cf4b1f88ff215a242c8cfc8ff120e5b248cf563f920a39240d4963f327a397436c87f910e2580a72ed8c51e361cf472e8e452cc13976c9e98c51c923c6c48281a92c7e1f7439e92f3212a44dc72e50afafa23b6ab4ac7652d29467e483803b233d39763688e5c9c933f3c4838f1b327a5ff4c6289051206140c46b8e49215e04c40fc803b0fba1cf47e1915925e6492476c90091dc63a7c485919f87a6467a724c9031e3664f4c6288ff28c61f7439e8fc322b24bcc76c4fcf9e3663143ee98349e373c6c4854f179a3e44aa78dc9051e3607e409890af318a5ff448487dd327a664c3638f170eae561ca7990ad226a08347e789031c92140c46b92489e2f3c5cbfe890512123c6ccc986c7087207e40988efd041a52d498490ad08d21194a7990c7310a090c978921b1bc66044b0391ea9dfb6314bb8993ca493240ca7994651d3e15e49244f17affa242478d9993318a1f74c9e8f171e365ff4484999310ae241436398c50fba64f44818efd28c63f0ca32987b12063f0ca3194652f2e44dac3dcf2308da5524c3d4f1790ae1b1c482820d035258fc8568f2329e6166c78b57978fba1d548c74f1b92125ff44828f1b041a06a4bcb890b087262644838da1062609248d3944933d667bc16482cb1f0253646d5953730e2045c20893b925763dfc90e97f3240567be484890b04920c4c21c997b32fe486ca9b92baa34f3c6c47f993d120a06a4b1f86d10b2e3c8acf5d9eb120d5fce05880bb1f8162664828f1b035258fc47f993d0d8e215c2cb8f22abe72dbc70f95f331315e5e4828f1b035258fc47f98c52ffa1f74c9e850311ae518c7e1946512165e5c9788f17120e3684bf98ee10eaa17fcbdb91a70f621b74cf74f17a31e3fa42ce955ab3df241c4848249298267babf9c909120e242c1248439062636ec89b95871e4665ec90c997f289254dc86a92bb12da5fcacf7c909062610e412499ef1e2e4874164830b1b563b6a7e1c7511f853c6ec9e977131893bf6484843910ae5ff448286c7327a240ca3188d7318a140c3ee912d1dfa3c6c76f8da12ab63f0ccaa988d2f6e5194ad98f8b2b0e63ec8d38edd0f9212a48bc4f1b836606c4484843910ae1b1ca3188d70a0654dc78d8f811dca090ca32921b206e44dc73c8f232136464c9cc9696a06f1f743aa918ea2f3241c28187dd22f240dc39a8e6f1cca3b143d3983d0a953f3e48185030fba3f0ca3290099206235c8049248b27b64f4485583d8cda19dc48d52f38a4a4bcac9ec905327a1194234895f318a1f74bfe890d07e20cacc1e8903041a047422698b91f9e455cb1591511fca011c98694d702625d1aa6bc8ff2ffa2414c1e8903041a64f44af890d07e20cac226811d22a2011cb158fe51f9e1a94a6b846d318a1f7448499c50f0a4ceccfd94f3314e1edc8c787b11b96370c9788fdea677242447f97fd120a60f4481820d327a257c48683f10656113408e9151008e58ac7f2846508d2455cab6837b1f9e1a949a994d708da63143ee87850f1a67ecc53933b1fc2165c2f48dcb1b864dd4a3a93a10602485c14d947d2632589c90494f500e6499a986c047121a55b435289030e7a60d43c689070f364c3401b91e7031e4dd4187921705364c627efc6dd263167163a987572bd5499e93399c4b3f7242421c832b028a04fc0a099fb1f02241c7ef885711266442c1ec905318a1f7448697fd307a1cf4c1a8907228249b401d83d3233e42b41068905327a63143ee983d306a5ff48a0890703f204c439e890d0656119423483f1215a4cec74f988100763cecc9b9374b1036204aea817f23e1467e48394f3014a431c3db8fdd0482467a8a0d8c5307a456448287dd2ffa4504b09962f29e6431cb8c8f02ac5f60f439e98c50fba243419597fd07e245047e786a5210e1e6c3c987950a06581431a88d511866814b178905327a119423491572ada0dec08e820d2ff623fcc1a890712be4cec7f0937529564e84187921729f60aa418e8edd03024dcc7338e630b2e12dc8c892250aa24e2a8a0c905327a11b4c6287dd307a2e6c8ac97fd2282575473487dd306a241c39e8503121a0cac1f8999722860464bc64e6998ea45b46459835184a642c94b8b092d1e5b44c8397332bae41749598e6916ae2d84bcf99daa2832414c9e846d318a1f74c1e98351736456439e890d2ffa5edc8a18c7522da322c612990b252e2c24b4796d1320e5cccaeb905d256639a45ab8b612f3e676a8a1c7dd306a) (q (ReplayFast.packedGroup 6 0x5fdac96d8c528f224348178d05121e1d4c6598c8b16123db447f8b9b120a30e4b7e96170fb21b4454292f10f625a3cb68992d16ae63249f897332bee602c5848f6d318a243c3a98a852d1e5b445cd89052dfa5fc4c96820d16ae63249f897332bee51e4486811d0fb21b443d8961725e230e48178d051966322c47f919b317e181c73a88fd2ad652c4cbc8cf32f4e47bc89b973b115a48bc8b694012232349c41b8839107e54cca9886a52312623c80b90c91f3a4ff4be8573ba26e309447f97f1325a466c8f78b9b161263144878753150a5a3c7b696d1120a5bf41068b5727e25ccc61c86d1317e52c4ab599792f4e6324afb973b19e623f43ec87b11cea51e4486811d2c2e4bc48178d051966242463b97db2d22349c1f28837107220fccfa958121923ba403a80e72312656cbfb92090d2a13149d08f0f27ae435c81e90f0b017241c611885722c25decb3c950718ee5d1495b950b1006201467994652b4a23f4ab594b1258265e4c0599b71a4e31fc41c883f19265ab4ae295251a3e4a5481192932256509467b9059193e32843d187a9281262cc9fb8fd727ba3c3cbe7513791fe5fc4c96919b23de63144878753120a5bf436898bf0c0e23f43ec87b11cea51e4486811d2c2e215c37586f3226e0f9441c958131b61c3c9c7837d06fe0e0426286a51f2241fcb0a93f70ba6171cc7994011d1a3a2c9f1923f248e3b0289bd05b11fd47bec62890f2c2e4bc43a9950b2df647ba8cdcb091eda63144878753150a5a3cb688b9b120a5bf4bf8992d041a2d5cc6493f12e6657dca3c890d0fb21b443d89617187240bc6828cb3191623fc8cd88031e3e368c67991371cb2396c47e8a972ad652c4a3499792f4e5cec97b8c25185a3914456922f22da2dbc88c92b31ee655fc69395a52b460f9441b883925824e8c74d95c50d4a1a54a9296153006347ca00837d06fe4a54896985720465fa4b3f9293298e6544b314e4597366314a3c890d325a241448787532dfa5fc41068b5711fe466c40191370fb21b443d88f1f1cb64bdc72c88052c2e4bc4817890918ee5f6c72299f507ca20dc41c99bf2d263a6c35286952c2a600c22990c92ada3ba497793a1304e4d2297bc90f0fb2585c43b98daa3376314a3c890d120a0834487961725e21d4cb7e96512baa2334a8591ef1f9a3f2c8cd92f7219a0f941da986b006e36fc98c51efb18a243c3a99651119a5754a3c890d023a241410689092fb647bc1f283c133ea54cca9898a930d643249ed912d3002381c98798eeb25b63144878903119a1f643a986d10f622e6c65989052dfa585c5b68b091eda2a14b4796d1320e5ccca6895f7245e31dc82e9651100a200ca3288fd28d22a5c941979f325a39d4a3c8d05121a40bc67999731fa6243c48188cd0fb21d4c7ea86012ff13f4e61296911a4e20dc8e4592da8f23414486902f121e23346798c8b245e31dccd792b72b4a4b0458487532ca2201440194652ad623f48b888ff1e3e44dc72c8e5b325a48bc63b890f0ea665cc4668cf30c02242498a965125e21f64a3c890d205e3414bed8fd3184a5a44693883733ee0f041be837f244253d48e393a12fee42bac96d9b718fe324cb5695c52a4a347c94a9023252644aca128cf716ae64b27e9c87731b53cae27f8f2aa2332dbc6128b5732d2446277cc8c51df15a4661c8c8b2d21651ec2b9946a5874fc4b998c77335e242461c8c8b256e4b0cad28c7f25825624964902325264a3c68f95252b8a4e8c93ecc9f1942565418287a329da49f2a58c8fd152e51a4a5851c992061404466860111fe165cabe86150c2647242e185c51fa55fe636097f91205433686688772c0547be36888772c0552063a996509ba33c1cb108fc4afb7092448557f192166314bf8922f22da243c3a08c8b2fb62c247e68dd12902200c6798cb312066314a3c890d07e262e48178d05121e241cc878c25120a050c693895317365bf48f79661150a31d447e8a972ad664f4b47946932da3ae4aeb925120ba65baa40d8c5245e240ca3c890d07e262e44828141121e22b43a09481023a3f344a998412df659449e4904327c2446c35282531fca53648b5906d0f763ffcb0d96949ba36314a3c890d205e3414bf8890f0e823f349178b6f120645b464597db120e643c61289050286349c58488ff173630e46e8880319e632ccb3088fd152e55ac54294691ec265b4b2c95f72cf25cec95995a525824b248119293251e347ca9295c531e24e8a6e8d8c51f9a24140a281432df6452abf8c90b318a51e4487875312125f6cbf88dd1100620148f798c5121e5f6c3a994792fe237444028803120e45cc63b8c25120a050c6938b091736449a8f7d8c528f2243408e83f13172241c124890f0ea60c4c4828953028a1b44b7e966131c647bc48683f1120e0f3ca6e83c90e02406c8c094c120c20a6c82151efb3d6669c76d90c9087e47bc800901b052647b2cd3d9eb1fb1449e48789030ea645c45b68cf3196651e4486902f1a0a322cc878f6d2cc22a1447e8a972d1e51a4b689283320e5e7cb998c2d24a2575cc86994b258631fcb9591272cfe2d5c7b94dd1921a0fc4483890904920c4c482814112a6631448796512baa2334821890304a604749ed94d927fe446cc3580731ba267ac1a598eea8f3243c3a987f728f15fc6bed98c5121e31dc48281450286) (ReplayFast.packedGroup 6 0x21fcb6b85cb27ad4b0ebc192c2abf72414bf881f90262472410698c5121e1b4479b90dd0ea65bf483d91bb121a0474484961725e264b46ec930f1fc2069c9ed931d04865d64a8591e32bf53dbe3a091b4a3934724c629478a3936314481922f239136de7889906a393242c8e497f112121b4448683f1318a243c4818601120a07e409888cd325a1d4c3ec931b10062014b7e93152cc223f410a804f2ce667f4bd58db72ffd47268e498c528f14726c628903245e242cbf88909239261cc8b08905026207e47b791e3121a40bc36898c5121e31dc5858f6d1a0a30e44818601281e2e6c466992d0ea61f64679931b1006201482196fd262a6554b6894d1320e4ab4b99905d1ce2308c659966111fa55ac85a904907865e7c69396909ce3631448786d112121d4c3ec99550c0264b4402880326362414bf881f900760f4c1248e709edf6314481922f121631dcbf88909239261cc8b08c39120645c45b698c5121e4a5c7b78b9b1b42308c95392ad20ba243481786d119663414300890503f2503c7f88f37119a4e24c96875325e253cc5429315263e23f454b94692ce63bfcb1890b52da20f0cc838d272d325ccc5ab97869b435fc448491c930e62434c628903120a07e401d83131b42433a98fc6d1317e4c7a6d0c6d1121e180479b88cd27121d4ca798ddf1b924c54c9a51c9b18a51e4c628903245e472498d98c5325a240a8e4c90b196631dc8e4890722c230e46118b9b120645c45b68da116163db47b792a7255a4174486902f292a0ed46938d05318a243cbf8940f325a1d4c8218cf3150a200c40296612da25a64c8390492e665e7cb48504396165a3a6d0d1c9120e52541da905aa393243448486dd318a243c4818601120a5fc40fc803b06260f4c12491c91006201473851c9b25a240a738cf37119a1d4c9e194f31bbe482c98a8e7111f9525636e98c5121e240cbf8949511fa62fc8e4528f921e3f2c3a4928ea63f200c402931f1e3d47264878da332594a4e456860111965082bf8d7f1318a51e2bf8c90b11fe2434bf8832926361b4443b9602a713243c98d88cd12165944194875b0eb24e22bf8d7f112155abe15b96aea52b4f04977542599ee347ca12929522564a4c811528f90062014b305787920645c45b68c2316c25e7c6169251256a4e34b3f978718fe4ac4ae28f0525824b248119293251e347c6799524b25b243c4669481a902243abf8d7f116123db447f98c5121e2e6c4828c8b0ea651e4486902f325a0fc48e4811d317236844838c2310ae1b1c8218803100a33cc9e18a852ad623f454b98e32d1e51a4c06928329da5b445ab916331925e0cb9995d9185a6434ca597dd26a6575422394a9121a23f47fc80a12b2e08341f899bf33f2370c0c890a4a953242445687c3295256c4a2793b72c4239649fb57dd91fe165c48386c7121e3bdc42b94791a0a32cc5848d27108a21a443a97dd2566569496092c920464a4c9478d1f2a4a57149d199453336438c63b50439b42241c36388ff10ae4724c629479121a64b41f8890f0ea65fc4b2895d5118a22f482186a50b2e6454a8696250ba217247e8935327864994a7e87c10dde3edc86b5353921a04749ff837b2af64d4c1f898b9120a083447e98e32b2e0284c06804f1f223fe4b988f292782370c944920a9b436314a3c890d23920474482820d325a0fc448787532fe2368440188053282406c69398d9107a0f042358467278623f4c7180a1301a67e46d780371f664a24861501b9b426314487901b21be3cac6d150dfb18a406c9178b6f28f224344878753239264b48b69941184a33cc8b9990f120a40bc6828cb319165fc45848f6d17362a5c7b08e1f2e66575c86f8c2d321a652c95995a525824b248119293251e347ca9295c527465d1463a97db334d406eca098c5121e36844028803325a51e48e487532fe2241448497db2cc2669e189890d023a08341f888fd31c6565c050980d334e0f3c1e4901b1f66063ca60829b339d669e48683f1334e67ac21f998308a667e2ca0d8c5121e36844028803325a51e448683f123920474482820d0ea65fc436393c311fa0284c06994131b209bc1e0846b08ce67e46d78037031e1f64bbd99c8b2833fb447f50e3a45e64645b790e332813686c9689051b4263144879479121a472408e820d07e21d4cbf888ff2ca2575446690432af64ffc12993db2a9a4ee48ea911b30d63dfc7f28037008e165c0c08dfd322600dc13783c108d6119c3ec930d3391644ec89980b06265f6cc5e9318b0172424b7d8fcd229562f6c5e9202a3936314a3c890f0ea632cc6458b9b12062334cb99651100620148e4980b184a63144878903245e2424bed992d22e61d4c4669651100a200c300931518ee65cca3c890d16122e6c482966111fa565ccf08d27224d472648386c7150a4f0c47e8a9728d22d5c682890d205e243c4818cf3245e31dc5848f6d2d1e5b44c83973316da45c47b78c23254e4a0cbcf95d920ba494495b95a5258230b447f890710ae3dccb3f978718fe324cb5695c52a4a347c94a9023252644aca128cf720b2327c65087a30f5247249fb84a71e3d602ec62890f120648bc48497db0ea62334b2888051006180498a997328f22434c9689050d8e4f0c47e959733c2416c47f59e1920a02844848313318a243cc6c98d333ee11ac03a986f33c2))) (q (ReplayFast.packedGroup 6 0x4496a8e9124ab1330e4ac452c9a5924adc72e56d998ea242482c96d92f8b30e4be255318ac6477abfed41d256e5ff48178d0327f1515e88689891e61619672a8e5330c93b367669148af27167cbc98f58aa835714c0e952527f2346c96297fd2a814f36cc593cd2de1503eb9593cd2f0567cecc592852dd646dccf9518b98ee4a12aa0d04d2522408aae4ce3f2b9157c668d912aadd7322cb7559f3ab4a5714cf94e3ba36e38ea894d2c11c734e8cc0c8e3bab8a38ec81159f3aa4a54e48b192b733e538eea929125a56e5072a70d4e12eee30bc8924e3d9c7a38ec71c549fa52e527cca4592bb0866424c9556839a425a0abfecd212ff944ae690912aa2c7347cb41507d9a3e41f295bcd1f2ff94bb667b92ecb21b30bcc86504d9a4e4132c0ccd2730314b2669392c8a523349c9485507aa0e4adab75d6eb256d417682e92b6a5675bac95952b5add64ad2941d28322c541268249162ade35bc48945783ade23202b95d72b19014716c9a91c4a5c34b84b7c4eff9dfe5e0a74ece9d11fd67f66d699fca9935324af84fcf9f9e242a898c97d226140ae815890e9e6b3cd448751d3a3a65502875c46d21d557ceaf98902a9f753ec480585f9b5a617ac94d9292e1949ee93d88fd152e51a49415383834a4e0a77cc7eb1df1573642a95cca42736a49094eff9dfe462a75ad733319257da76bc90b25b60f4cafc8ed6a57f21d48de59f19216092421c83d32bf24b6c7c057899a0a33e46848d212f1267c2875c33d232942e65978b31217243aaa08cc39282142a67bf90ceac7758ecbbe580798725df4c0396f8a8235044b7c4e13a9aa61e27b7c90f115a18047b755f1abe248aa78ed8d726ee3b72786c90f119a1d4cb2856fb8e9e5bea77fceff329146561379194b3cb2434682902f2582549464599e4a51f5a8cb34532d920619ac99651c5921660a48649611238a5d62a47c3c30652523abf3d2fd2ffd47d629b90e8a84b5094486563b9caa394cb8054a5921e3c7cc9656d1a52e5a3cb68928322c65ccc9289745294a5f32c06d28316ed3f3e4868d05205e4b04a1257d5a0b25f54c0e5227921245249135169a2d259faa1fd43f121963feb3f91692ef9451e484832b089a451cc7f5783af0646348b48b0b1f9d4c16862981c9bb3240c27d864f2af93bd6b109420a44f5cb491356cfad9e389290ad2151de96076973981ca36f46dcb5656a7871e0e5448c55fdabfa240a73bc753119a5eda89ed13d1205474e48383c104de091415891d2b1230adcc484fe98b2e3fa2758ceb11cee5a9abd5c08104825352b8bc82522913a768188e9d12355a9e48686992d4e5c5a89ec6092279660e7ac95dab2472c74c9158918072433ac5cc5a3108155e672a9578a94b395472990f6ad2730e4b999679333e5d14b349637298d648e47f8b09231a648aac4d58918fd4cce9999692a37721dc2cb98d69b9321e42bd900ca84b242c679902f2849631616482cb29a9673667c99cca467327c650830106126302b7ccc392df24472b6dd6db11f95f1682c97c52b2a48cc9725949a52e6522b29c90f0ea6594a8dac90f0ea623348da4f6f921e23347b757f19bfe4b3a8e4c90b120a472410697f1026263144878dc9237622b4a5288033172638cb0d98e4b1734c6c3fb890d07e262e408e989133065eaca77804f0c0e368c47e54a5b18a243c8dd890523920834bf881f9026261047e594a521ba028478187dd11f96396c728da2a37737248e497f1318a243c482890933261b1c8dd98e31bb2200c40293c29bb337248e489052376638cbf8890933261b1c48291c9041a5fc40fc98c5121e51e43a9992d2902552448694712baa53cc08e8dd8a3773724bf8890933261b1c8e489050262631448791bb26361fdc4018805121a04741f898b927864c14c0688fca3773724bf8890933262414c62890f23760284a79954911f946ee6e497f1120a472410681f90262631448794a520f63f840d281a728f20834098890d023a0fc4c488753219246ecb1d91f5065a0944bf34dc9b18a51e46e498c5121e2414bf881f902621d24b7e94a5251e23f47e5931b115a24348e494ef023a585cc1b92f1120e5f4401d8f0d1bbe3b6c86482451e3a384cb5f4dc992122434368890523920834bf881f90262631448796170ea63cdc97896fd21ba372498d8803100a4f0c47e97f72ce64324854890d120a5fc40fc98c5121e1d4cb7e89092c2e4bc46e488030da220149e188fd2fee59cc864931b239204c41068fe1034e40bc95f92fd216a5d641e1905b1d694afe63b91c9120a5fc4098820d318a243c3a98b57150a4a5c95f8b9b11fa51a454b8eff31924fc4b9995f720ba2d840fc86d11e6e43746798d05121a32cca07940128ae54c45b78d272d324b0a854c90700763c341e98249240643bc8a98e13280242a26e4d8c5120a5fc40fc81312392083448786d11e6e43743a996fd20f6585c9788909121a0474c9691bb1bb23724c62890f2902231448297f103f204c48e4820d0da23cdc86e87532dfa41ec8dd890d023a2424b0b92f1325a37645b791bf11564c3c6798b57252e4afc63b902f1a0a30e46598b9b22c21f04afd802f2a162c2c8f191eb2d1e060cc648b6127e25ffc9568b772e660ca482e8d2726565c7cb3496913202308a6e4c90700763c341e98249335a5afc6e48edb2ba2) (q (ReplayFast.packedGroup 6 0x241c6598b1d12062db48b88f55254e4f4461c91612e824ab463b948b329237fc92097332cf233cccf994132cd22d5c9b2548b921e11b49e887d9120e1afc481890b121a0cacc4b8439281221dc679930b291644cc0fc93712cfa44b47fa93911dd24d44c0b91e132aa59cc99391a0a617243c236832b0872052c0a483a726163e0497a8e0924bd4f466118b9b2392240c8b88b6d1216241c65993d133a61f74c1a8c77329249f4b348b5726c949f65cd91c9163a240c8b88b6d1eaa4a9ca4f994924825cccaeb890d19e6322c8178d0524a24174ad292c13032408ca0e92b72a4a57149d191b71e723fb4585928d16ae49f2ce9d1c91736240c8b88b6d152e610cce9966916ae4d92ce9d1c9163a2a5cce98b0b2f22308c5cd890322e22db47aa92a73256610c92097332bae2434682890b205e322c9e88cf3120e32ccad68ea92e8231dc928905d2b4a4b04c0c9023283a4adca9295c527462d5c93e55ad9736472458e8a973256610c920973318465f84ce98b0b2f22240c8b88b6d1eaa4a9caeb890d121e3414485902f19164f4467995ad230e32cc71c99a11c9a394c7eb90f72566569496098192046507495b95252b8a4e8cc328b57271944f6ca48b1d29ca6032ce9c90727a23fb2ad6c9071fda23faa7fd7ed24154f46485890d121e625c236944732be33cca45cb9b120645c48e498971216243c5ab8b6d163a2c247b688ff231a62b49b2966918463d549538f11320e5cccaeb846d1916241c65988572332165c7a4919729161f74c1a8c7732464944bd9967f2746569479c95c533c9522e5cd91c9163a242c4878b571e22641cb998c23120645c45b68b091eda23fc8c698ad26ca59a4bf08f55254e575c2368c8b19662a5cbc8938d2cfe3aa4b7896eb27465694ae299e52f062a146d3595f88da523ccaf926e9e934f7484157418fb21afc3e195e58e7a1eeac7fcb1d24b663faa80d6212a015d46824928322124f3cba85925921e0cf4c925317920623f498b95e50fc617fcba0531790ee240c47e8671262e130c7238f4929156536787946aaf97324ca9290591f9d5226a4486c7317e5f2aa42ca9730862c74bd8980db01a5214a8a525b963a5e44b86925b32993d867b093cf2a2936de8e48b1d1b6d4d1e481934727a253fabd6c8fd0fc65eb2841cff521053cd64878f81120610e479a95ad33a53c4e48188fd1e2644f4a3258558bca615425a9724a6e307e409c926f1fea4dc2c4dc9030ade626c3388503266e60ba8e6c4a9239941a63e19068a063230c8184da791fa51a454b8b9b1b4d59eebb888fd1206235c2bd8dd909f644b4b3d92d9318a55326dbcb9b2e662d5c6db4f338ce23ccaa2bc59710e2515ac32d98b30ca5bc2bbac5a32ee95c9ebb888fd1206235c2bd84fb1bb24b64b9355dba2b2576c84a50298ade1784799909d226a40a2976ccf325da242a8ccd19911fd40d63359034a1074dc48414fb58d7e1f647da50e5a50a619479c543988723e04a1c51658d7e459433894890986439434d8e492c854c2e4878333029605241db8f81261660b2a1fd1c9121a5dc447e80a1120650fc790944b28053c86bb888fd1206193c27d8dd91e42606aa25d6c127ba3fd2a23c90f029605247c09447305940a68fd88fc9f6b3764481857b10f21a8c7da90292895623648186011bb223fc33885030fba57f4c46901f0c961944bda9433096e12a491285531e5a3a744cb917ea05340a4415932d20156656c218b1d11fe2c248c697912a2952be36e827504e65fbc9ed94aeafdf0284a7997ef11f93dae05094f31ed623f2b7ac7492de93d8654a8f61332a23f2acfc90b0492531cacf843d1bed5f9e37986e10f7542b6486831d21594dd69ba9802a36b46d4b3e97e6b2670dfc1c0937730714b8ea3292e2b0ff1f0c80c57bf84a65efa827c3330872413cc43875730fe64cace9d12d1bb1651e61c99792826651ab80d2ad2bae3954729970132d5484e16a82e924254bb6976968320465074ce9912ab28f56249428e551ca6651a8b3cc2522cd4d665b7890326b2601ca0754b9a74a19aca5c50fb96ae2dbc9b28c3912062404b9f941321f54a3eb99928ea1f74a14ac790fb1ca6428cabcd589250a55e4b3f56d998ea562464996d8a51f66bc9479692a40b37fc902549fa93e37fac95d92b1bfd65d6cba8f3eadd3663cb74598390e2660a8c5d3a3236e45b48c54f4fae5646dc6498f4ea5d7571497556d998ea5b62b4cd28527465a62975cf0525d55b7e485857b10e2235cb6f8e6d289557463ec962ca79b30e493c93ccb37366e4cc55691a23a5502b8fc439065659541b3925ea6574164a08d53933a25042b02c4fb2c0947ae83892b69cbb1b74c0f551dae8a541cad2928533e646dc649951d2b8a565472e530fa58257149875045a08a3ac476e5605ac0a1e1c3d49218a3c75694ae292c8abf754e4987d5252823606495b941d204558ee5b7998b2c764f328b3d80722ce5042c43c32b310d4b0e0aa815b21b938e6cc5950733e6569463b92c122da38e2b4cd5c519263c1472ed05925d74bac48556fbadf6243a79ccea91e714bae67997fca56b45b495a59d39a36674c97552c9aa4a54e49644fbd8fb2240c39e8eeb1f7a3e749398deeaf8b1c0c26096e89ca331d4ac48c9325425714bfe96d9adb23944be257fdb3a26754c0c97fd2045) (ReplayFast.packedGroup 6 0x575c48586c7236a23f405081f9121a638cbdf91c12ce643228dacc3922c21f64c3f967933fa31dc54296732e8a5ec48da8eff21f62dbca0991b732525bacae28f051a0a241ca048cf32e9a5494b3f93051f9d42b67fb8907215a522447f50ad97363bdc47e8b57121a42b410780a108da3ebc9c9814b2872242a856c90b215a243419491c9120e23fc42b919918462c745848f6d231a62b490292a71bfe2a5cbc890492e66575ccba97e111fa0284a348d05196648bc6798c7724a22a14bbb8ea91e725bac8db95a52b8a54947e7981d218a322c649905932663f5c8e082ab20c142b65b78cf3121a0ca4cdf8c2323922c745848f6d11fe4634c569205254e37fc54b979120925cccaeb99752fc223f405094691a0a3fdc4838cb330fe31dc54292512eee3aa479c96eb236e5694ae295251f9e6074862911d1ff2386c1f18ffb2e1e42b483050b581d2039cc144ef792163fdc4818601119a37644868753120e3bdc85a95490fba4bcca79852332be529285ac3c303f2240c7fb89070d8e1d4c4668601262a4c4c47e80a12ce642d49788ff09def240c95f89071fee23343a988ff1dee165cc468b9b23922c74ca48dff24825ccc611890322e223fc8c68b6d16122a1494695152cd25f847aa92a72bae33cc6828cb311fa2a5ca348e251d525bc4b7595a53322322c486890b205e34147fb890319e632cc8b88b9b239223fc8c689070ea61b1cca48b6d16122c743008a85251a5454b348c23152e23f4a348e251d5237fc92097332fc23d5495395d72de25bacad292c10142215c8cc97832d7a1f64c3f950b2316655463b888d2b8a3ce4a928a852392165c8c69171163a2d5c88e981d25ca4fe468d912b20fa408c7a692e9232e3f5c9ee8dc12ac15e0e486890b205e34147fb890319e632cc8b88b9b239223fc8c6890732922db45848b1d150a4a34a8a966918462a5c47e94691c4a3aa46ff92412e665f847aa92a72bae5bc4b7595a525824584c3f97111e9e31dcbc19525303a4fe468d912b20fa408c7a68b57250d66469178c771e7246dcae295251f9e60745ab911cb2bf11b4caf9371332137067ed8dc0a39b473447f4ff79fee4f444858b9b121e308c4838cb323922c74363950f11fe2c2c84c8cf31e4a23f454a87dd30865e44c1a8a8518ee4be45b78f612e7e463c68193552392241c48593d11fee543c43886c711fe42644878f2511fa308c5cd8b0b163a2a54bc898430fba2a1497c8b6f1ec25cfc75486a32d165d0c38995472cfe2d5c92d5355a6aa47245858b1d2f22610cc9597512e664944bf09205254e575c47f96eb33e6322c68a8d1710620e74c1c8f192d3167ce58e9791308664acba897332fc2481495395d733e6668c71d5133921e06a489994bb32a604dc8ee518f8fba23fc0fc86c7121e06a4ce295eb2706461ca3892f3231e0b2416590c71f02148caba802f212a4b34b5452f9920e243c48593d11fee543c47f86c721323c9447e8e3f25f21f7448781a9338a3f0ca1699e31022167c8c252f9abbe56d4b149107a20e5a2a792c87103f21b1c21c80a1041e49aca568fc11ed211a423285a332a6090cbac8f250212054c90792f91f21426648781a9087211b41998ebf2132633c47e94f30fba561aa87c6c7121e06a421c9369297e543c23690990ff21fec3ab82c90596678ca6a88fd041e55327fbd3d11206235c48789070d8e21c47fb93d12392241c3638c2317362c74481917116da3d549539771152e64acc2192412e66575c47e80a128d2235c2bd890f1216369c0fc945f26d233cc58592b323924f44bb888fd28d22a5c481917116da2e6c6118a85290a4cac5429469173659fc5ab970ca65759a475493d1239221c4483890f1216369ca2f8cf31966308c5cd8b1d120645c45b68f55254e5dc454b992b30864904b9995d7191623f405086c703f24cacb39890f0656235c2bd84392d765dd47919611216a0b9416a971ea65731dc928905d2b4a59cc81791610fb21a8c8c592852e8657146498fd726554ace68195df150a59ccbba94851e4659a442788532fc24acc6118ea92cfe2d5cb8652b399162a1465992b31a2a345c88795e7105a392c72693bb30be547433592f118ee3e94af24ff7aba25d6c3ec91071fee240ca87998f21293fde47f97271fee14042ff957c9fef1f64ae88ff710e21b1cba990950ea24b74c255727aee223f4050846d26e25c9c9bf4e3bafc22c7492899f32dd6395472995a521ee4b047ba981921ca38ea959ce391caa2c7471c8e4d1ca63f5c87b92b31eea5694c329128a8bf07e48e488712ee223f4050890311ae15ec21c846d32be517c8fd83c324de4dc4aef98cd226a44b40d9977504864eecc45972132ad369e48386c718462e6c8e48b1d120645c45b68f55254e4f44bb88a973256610c92097332bae23f40509469121e242c21c8cb311fe2c24cca918d26d252fc42b85972f2259a42368cf323325f845ab8c8b271a2a14b3f8da729c25bc4bc196eb236e324cad295c52faa6744cea92ed20e2458c811941d1e2e346c9fc8d0326163d248cb92e925ca5d0463b507188da59ec83853d1921e242c21c8907121a625c19593d103526714c9295eb312a476416482cb08ca1b1c3ec8fed32aa23fc0fc8f79005e521c90782d72ada5d62cf1c7dd33c54f46485890d205e47246828b9b1846))))) (q (q (q (ReplayFast.packedGroup 6 0x23f4261900d1e0e1f64ae890911c8e3b64a32991d2349400e8018e851d22519294fc139078e00ec0fc831308da028494f9905036206cc7cc917ca14f4c8c2ec85e30b5a16a4930864f0ca2429c99051618d8e4582b11c8ff0ad2588a8b0c90f08da3bdc8b088ff02725c9c875890d28be0d1c1a4913129e24b6c99a545f9dee5d048b0972711fe243c875890d04de2424b20813900760c4c236945f035246ac8299931219e242a99ad33511f9517ea2f890aae4f242c8b08ef711fe00ecba089090626243c236904f2d9221dc3ec9727121a625c937995f03663cd47cc9555219e1314c685161ae8224248b0890b324a543c486504fb24a243443c890f035211b41e083330492414caea86a3209d45864858ef722c209bcba08909121e0f0412494472d5e36e4486890308da0ccc77b83c10b2e21c442b857b121210e4b5988d728be59eca1f9721247936e6484890f0872092419983c10626052c0a48f8132fe4aec90c51619216458461c890322e22db44878ef72e8224248e4918d062631dc2368b9b19662c742cb91bb10ee36e45848f6d150a632ca4f928d24825344a8a9733255a59a4bd399af2dd240bc64591652a0e23f454b9469014238945ab92792b125be48c5981d25ca3d3c7828f5d24e23414ba4978925d2465c7eb93dd2fa15ba648688771206235c35195d12bbe5ba2938d463331e5d6cae8955b212a56cc37392709b73472443b85972e8224244878ef7120611b40fc8db902723bdc01d81f92392165c481846d262e47ec94f9325036206cc26284c11f324fa4772998f2b6536e6486989724de50f40d8916532be23f479a8db92aa948f642b9199121a15ec91e96c110164ddaa23c90f066611b4a23948cb3cf09bc19983c108da23fc09c99e707720904ba759e7a5b66332950cc7524a2504c63a890927464a84cf390baa05340a42d294fa9def241c77b97411211519ea338665244d4e1647f84a90bca4e148e64ef79dee3fdca3c4e53aeee4b84b888e532a8d3fde77b8ff70ea6241c7da96d50d8e4a643fb890b0b3e23fc87092cd1e4a23f4a1d92650dda4042966cfb5120e1b1c7fb8ef70fee4384429929911fe07e44858439259a4ca443896d511921d4c48197710af646f4b0e88fd11520284bba94b92ce6577ccfe98ed302d3ed67fb890708da3ed491789071fee3bdc94c88fea45f633c75f94f32a9223f27d2d4f5200d3ed67fb8ef71f6a241aa5cc9030c021f54a5c8fa49f6b240c300890b11921d4c94c87f72c3a4afc47f88ab28be3ed277bcb9b1fee1d4c4838ef70d8e48bc77b97d7120e3fdc3a986c7121a4424c0a954924ca148c6d190e10dd255c2917d22f2a921f7497992650a463c7c87086e92ae148be47e80a128d22a5c8e4890718463fdc682890d121640bcbeb922f03f22c743a986c7329248149538dff19e632cc54296732812472458e8a852f6223f4beb81f9014259cc54b9909120e308c7fb8d05121a242c817922f041e51a4363994931c6432470f88fd121624343a98601119a64b498a931b2ffe60a4abd83cb07a2114c22396f69c3f2dbc70f94852e665cfcc3f94691d523fb45858b5731fd61fec3f8c770f8622b4c8c95592f7a44b430390dd0b4604dc8c196cd263a01cc909916b1d1248347be82db02a647f28c1c1f9014259cc485890d2306242c48681f9014259cc86493831e3e39648e2843d087e0b6ca2c94372b9e03b407595751c0a60328c1d18331565b3abded673121624347e594ef26366324abd97ff07da0f74bde587fa4a25f8458e9949240a4a9caeb890d121640bc6798d051966478c7268fd72159502661c940922c261fc80c8fed255a5d3463b87c10f922c2c94197332f1e59e48f194132cd25f3489e8b2f16622dbc2f885ed0c024afc80e56cf90fe6322c06d175300548be58e8753329248149538dff19e632cc4818b6d248245c430088cd245e64b4b998dd918ee200c40295d728762a1447e8a972f6251a4c0696692fc24944b67916123c55b3e54286c7163a3aa43ec8fed33fa2c2cb6751e3add64a148f15571898621dcce59570b02b242c21c832b230e07e4363875311fa0284107926b1ed2090cbac837f11fa59ccc0a93ef219144264838ef70d8e3fdc3a989030c024afc884954924ca19c429187c10f9257f46d193a5109e4382884d1c91fee3bdc5428c2317362c74ca49205254e37fc92097332bae240c8b88b6d2fae341448688fd152e51a488494852cd25f84a348a85120e242c8178cf3184632cc58e987f1fda31dc58596d11c4a3aa479c96eb236e56945ab9690a21307e40509673121610e41959187165e44248778f91062e0c34907815702b2053c8fb93df1f815f5e4838fed11fd6326abd975ca15b24348178d0524a23a8cad292c92b8a322c9d151e3a36e478a77bcff70ea6241c77b90ad03f204e4c64954929e6633cbeb846b08ce242c363926528e26184b28c75324ca552429193791b465e4c3749056b0c31f243e0890d07c6130c1e183292a92148ca798753291221dc6d198612ca2575445e957b2eba4bbc6f28de701e603c4ab68e3d12324704b5b8ef305265e2c7dd902cb02b59ccc0a58c9a15a04e40fc8ef7121a2e6c7fb87531846241c65991c9163a23f454b94690142083c75f98433256633c7f08b5708d6119c89681a7034a4fc4c6493132e66) (ReplayFast.packedGroup 6 0x47248dd9755121a6494487846d272a4ddc1c096b2af8731dc928905d2f8563361e099c130e609ccc6657c3921e10e41e0890d19e65accbe195a5070264cc9bb93a3298e571494299e49e6b2e6cb34994926c94e5648784390fb21cf472793951dba3cd40d8986caeab242c77b916129f65d541378313121e11b41e082491b8a36e48b094fb2eaa243c93492609b7336e49f583b8aeab242cae8890f1dee0f04124998f212a5b7aa7dc90f08da3bdc484873d29f609bcbaa934f12155d5647f83c702720ee4baa919511fe04e477b81f92a4653d4875890d2bbe679c75f88fd1c7e456484a8ed91eb2477acf3c8ff21d62434bb888fd0142679c4855195920606a448588ff2d920904a78534f921e4d3c48181a916de47248c68ef729f624248b68c7522c23094c85846d173632cc58e8c8b232a47248c68b1d12123bdc487916129f64d3c48181a908da567499f8b09251a2dbcb478b57271a113492e84351f1e32cc645916d184a2e6c7b698cb1d7231d46ff92cf2a2a57d492893a32b8a642caeb8ea31e0a40bc438974b2cfe3ce464990591eba673435187d91dee0f0448495cd2392165c8c6826f0e7a30945cd8b1d28ae3bdc1e091c90b2e46341378909184a2e6c58e94690142083c7fc9339295645541208e13150a020488e8e29152e570c84e906709865a1c29f947f2865515e47e8a9528ae130cb438a8528620ae488e91552f3a3cf4a2d871f11822344b5559cda5ca4ba4ce692eca32b24346829195205e2c245ab8f6d251a3c449c698cb1d725454af995f52bae4944bd993a32b8a3c14960890f121a40bc682890922da31d4612974b2cfe3ce464990592e92458c7b8941d2be233cc9fc568f9a06243c8e48ef729f609bc4389161269e240c64583c132062424ae681a916de463439e916d18ea3094c85846d173632cc58e86a30da25a3c39e846d027249bcb078f6b052e3ee2b47cb09251a5a3c75c95151bfe4b3cafa95d724a25ecc9d195c516ae4e34ba58f052cfe3ce464990592e924b146798c8b121e4634612846d173632cc58e938d2cfe3ce4649905927f24bb4b4192e91ee24b94a0e95f11a2a345c1ce93af1cbe309454b8a8522394cfe1e08597035209bc39e846d007604e475f91ab267e583caa688fd07d244d43ee906728ae54f47ca91cf2bba0acc9579850ae971f6413783c13206242439e974b2d465ad4c2b915523a61e5479e92f124e63e3c8444e5f9a2a345c4178831105a397c2cb906709865a1c7d691052f15648e5ab99229e632dbc7984f7591fa2a5ca348f74a69f242c8e4928129f624248b0890f08da49a49379562a4c347242cb9281121e11b493052699dee09bc1e09903239246ec43b95cd257e165c940846d036649a43ec873d2392235cc27857b206a393c9a790d12e2e3c72934c90d07c661e470981e304a609049349155082a0adc14a8299324e37c476d94f71e0e19c4c4954fb921e11b48e487d929f623fc09c97ad29f63bdc47f83c7027207e4a91908b1616322c61c89090e7a45b463a9161184a642c487846d173632cc8e48b1d22e24a047279083319e49bca638b6d1b6e06c40d998b5251a2d5c956996328264a84abc97b32eaa57147828c9320b2242c47f824506a243dc6798d15271a6744a9c967f2d364bb2bd6c9030352633c75f954d29e623f489a97ad276a13fc3689452a9f7242c487846d29f6240c0d4890922c24df4486844d1f1e34148e48b6f231a322c61c916d18ea3094c858b9b19662c748178b571e225b6c89a954d02722c247b6928d2d1e57cccb4996b2e025454ca399af2f664ac464995c51e0a4164960974922c63dc4a0e95f119e64fe2b6dd1c9163a2d5c788890f12062dbc8c68c39121245b463a9161184a642c2368b9b19665b6c75f8b091eda4a34b4795f332d265acb809515328e66bcbd992b119265714782905925825d248b18f71283a57c467993f8adb721dc36885970fb223f4b6d84c33126400cb21537d90ee1b442cb890303521f64484846d1dee1a8c7a091e926fa3d14c4788fd098a44d47de80a129664e4ccad83a7076e439c485954f22aa5eac8354f3196ae4d927a2d1c91e8a240c0d487d912121cf43518f311f3a49cc3c690d11f1e42447f288c111a2083c6f78e29201a570c2ee84c50bce178c96f8fa11dda4f9c7d654fb92164724940890f08da53ec8e48e47205e24247668d05237621dc36895cd0b2e45c48c68c8b22da31d48b08c25121e11b45cd8ef719662c740d4999903623bdc0d98f99035244b41e08e4f26de472494087d90e7a11b40fc803b02724dc4a1e8ff532c64e5476e8f9d20a2429c71b95d511ae506c84384c50986243497e86a527d223f485f94e704824f641bd915cb3332db45ab8b0932463c447b6928d2d1e59fcc83997533323ad4cd796d92f664e8cae28f052e923d748b18f71283a57c467993f8a9f749bcab1d1bb10ee2424ae692bf0b2e393c3ec873d2ac644d4c6a94fb272a3b74aea862f1f1e45eaa7dc66b0b2e53ec797862d0c5e2144bd755639212393c3ec873d2ac64e5476e95d5118613b47c78f8728361efc31898689d9b21dc36895cd257e165c72787d90e7a235cc27857b26fa434478e90351d99391e48695df2ba2663cad952619c9e1cf446b984f10f24344a958fad31ae3e743168625226a15a4c6a9260a123)) (q (ReplayFast.packedGroup 6 0x1b443f198930a7a3c0aac1cb6f12062c7447f8b09332a5e44cbc566792124724b339583165e2cc49e793f30bda17c495f873d0fba3e74bdb908711863e8443b935f0d365de2ac1d58316163db45cd91c9163a62b494693c716ae65d29e3cb9b23922c74ac18b0b1eda62b49028dff22c2242494690492e66595cb3387dd22da33cc4858c751966576464597b32b4a4f1c4868d05205e4b04c0c9023283a4adca9295c527464944c1a8c24a78f1f7439e91590ce221c49e38fc320ce3d64cc18ed92bb654c4ae554ff8a061f74338976510ee4d7c26192810d365de4a3292f129fd599eac188ff1dee2c2c8b88b9b121e472458e8a9730865e44b33905d2cd2440c9e793f329a25d845b68b5726c953464848f9d0e7a243446b90d0a2072e6c5ab9974a0bb23f477b958311fe599c8b98c8b121245b48e48b1d152e64acc21946919e62c2c7b6917118ea45845cd890f19664174881976116da5344c8397332bb25eccad28a85255a59fc5ab8f72a20723f477b95832cce45cc645890922da472458e8a97308648145859791325651a46798c7522c22e6c65990492e66595caec97b32b4a4ab45428b572eed5d86597890b065623f405083d303f2083cc7197611f814ab6484916d19e6242c63a8cb3321a5d149d195c52ffa41649568c92a0bb3bdcb3391731916242439e916123922c7454b98432b06243446b905d279e4fcc3ec9102a0bb48145858a972f2264ac47e946917364124b9996572bb241745428b572eed4176681890d19e6242c63a8909321a5d14956905ca0d341a448452ad9e725d0461256679916242439e916d23922c7454b992b11fa0284a34958311fe3bdc4858cf3007607e45858c7522c22e6c6598c390da21f6472797410f762a1461292f12506642c90596672e6603bc9569679245a5eccba297092b4a5f347288b572eed560e8e49583121223f48ac95cd23413b1ec958b5727e14c3e6598ea325624c3ab7fc5972dfd468647e85030fba1cf471f92bf0ce2165c8dd887726be130c79996d323423e7476c869b33961e447639030ab07242439e91612392165cac19a052b2214cc8dd8e4f1e665e62d02c90d1a0a24248b68c7519162a14c27cb1d152e610c902992b121640bc679918d17365ec482497332cae44f45ab9974a27b32ccaec913cab07560c48491c90b2e1cf43ec86a3309e393cd028faca70b165c48488570f864e14a1a9146ab0733cc485890922da3bdcac19173239246348b88c7522c22e6c58e8b6d2d5a2c247b6928d31965344a8a8dff2cd263f4afa95d929ca2e6c8e496ad16123db4c6594d1163a37fc5b6918d22c22424946951531fa57d48b896692bb233cc485916d28d231d465997711fd22a5c6128a8524a238947518f392b4a4ac4ae297fd20b2322c64954e5921a341481794e52cfe4a5c5428f74a52f242c8178cf3121245b463a8cb30fba60d461292511d46569496098192046507495b95252b8a322c9d156adad5a2db48b891611736472458e92973292527ca6899072e664b148e496ad121245842cb88710af640d446b873d257e573436891bb31425f8ccb397570b6216cc40693a512365cb490a52c59a0a4b14b348b5726c94b16485902f19e624248b68c7519665764645913daf66569496098192046507495b95252b8a4e8c89e9250adff5bfcc5054e599666434ba28ea32b4a4b04c0c9023283a4adca9295c525623ce489ecfed18495ab65b68cf3121245b4a349161239246348b88c7517362c744868d032ee23fa4b568a97184a37fc542913d29ca642cc8396692bea57649288ea3258a59fc5ab970ca58b32ccad28c25121245b463a8f3925625714a9292c53032408c8dd984f23d65072b56c57b10e2165c8c68b1d308662b454b8f6d2bb6427458485b1109141766498c75121232cc82e96ad2b4a5714975952520b24b1464f8ca12b2a60643d691252045560e8b091c90b2e1b4443b958323922c748b08597329237fc43b91bb0da246344848b9b0fb21cf47f6996710821eec6128a8525c64bc4bd88a9720925cccad994631a0a528c5ab9974a947242c8178ef7321657dc6798a85121245b4a348c3918ea45845cd8cb323922c74a0994a31d46569496098192046507495b95252b8a4ac4ac492852cce2c245ab9776ab0723f4338935f2eca62bc3f184c31e66560c73f94651d56580ab33c0a103f200ec9058ddf01de48b4b3354638e7a1f64a3187f9101a203cb16984f1db24ddc28093a8ab671cf43ec92bf10ee57342cb890d2bbe15ec46b962d0d4656cc81a85011e114b8e43b935f22b25d9475592e2a61f56949875161921e4584199890aa2c34584487846d1dee53ecbaa88ff007604e4b2091ab1dee243c8b094fb2eaa23fc09c83c700765514189908b04de53aa845cef7121e4584a7d975511fe04e40fc908b078e00ecaa2929f11fa11b482791a1269a626ca5098af2c1946ae48181a9209e46ac829826f3262550abaad4fb1dee4584baa8903209e242c137890f08da06a4829844506260f0412499bf33825ac4b7291dd05660524c51954ca09f53ec77b890b0da2413abaacef729f65d544869925121609bc1e09446b24b242c8b08c2518724724487846d22e253ecbaa890d324a2db45ab8f3528263bdcc858b9b163a3c44c8397332bae32cc64597c329f63bdc1e091613382) (q (ReplayFast.packedGroup 6 0x6a401d964107a657e478d95bb121e3c6ca3588fd0fba21c448599930d8e10e412483d32bf200ec0fc831326d260d4c15902b22660294a7980a703ca3f74ac399572e7a6244b9a55bb921a625caf5832b2caa56ecaab82cb06f63f747b4983f314544ce48583d304923e147ee90cf05623dfcb5499531bed40ae81591329e37242c1e9890f2c8200ec0fc843904923c6c43b86d112160f4c01d81f9087209240d483131e825d6c47e80a1041e64147f099531e4a37dcb714f1b921a625c195965523b23c6a9b1c87726c626649ae57138fb25c4a990cef72cce0c4c487890b26424d7c47f96c903f200eca7f9557230e431c47f83d31eca04dcb5454ffa9fe243cb33890b26424d7c8b088ff33261b1c48695df2ee251ac71f95b5220e58a2c15c0753056378a815c0a5014e40aaa35c90b1e4a664a9afd1c922c253fc2cb867110ee4d7c26196d32862130c43b86d10a064afc2cb98a1248621542d7946b28da556cc4f99cb24ca230c7645321a39253fc3388ef72cce4584bb288770fc64d7c261932111fe07e401d850325021a6ca3297ed241d4c868e484c310ee4d7c3f186d12eca19c42cb93212da61a6ca328f8b1eae16bcc5054ffa9fe599c487890b08723bdc124831311fa028472388ff2d9207e401d83d3320a374c96d99f132f648647ee953731224aea6e9cef72cce0c4c47e80a11c8e23fc0fc803b320a242c1e9890f087209246e996df121d374e486832b216a374c7ec4e479c8e472477b91612cce53fc64588fd014231dc48786d1237652fcc278b9b23922c7454b9843240a4634c958ef7121e599ca7f88fd1c8e458436894bf16125e4482497332cae46ec3ec91731216322c050946918ee33cc8b883131966663cc26902f065664cc82f909509822a146e4991b05726254485832b0da2165c050843904920c4c2348fe93142607c6f695c7054e0a84bb69064b12b5f34c4a95d92e296256c4a8b6d231a2e6c6598e25321a667c9d195c528224164649928516ae5382c26d98f0d46235c2bd91bb0fb221dc36885972bbe6134be2991b221a176c75e8ffd28661d5cb02584f921a3414c998a85309d417e43b890b0492417aa5fc0a1121610e4124831303f200ec1e995f9332667c4c8294bf32f637dc7ee90a89c8f472477b91612cce242ca7f8c8b231a2c7454b9843240a64ac47e80a118ee33cc5cd890f1966391c8dd902f3032242c48791611dee599c723832b11fa028421c8249062607e401d964107a65d64c82965b1fb205547e093df05823fb4b5f581996125e4482497332cae57dcb6f8d0532665eccad292c13032408ca0e92b72a4a57149d199af16ae65d2c99c90b0656165cc9991971fae5acc01b80e92c22526479756df90ee1b4448582492ba2663c84a905fa0be5b7aa7fd1c929fe23fcad98671257e57342cb887709865b4cc6b8e4f1e6650c499194332f3215346e755b391fa51a454b8b9b239253fc58488ff22c23bdcb33890f2b6643448e4916129fe23fc95f95cd0b2e21c42bd88d7206a659a868c90d1e3b242c19585970872092418988772e826284727961133d65acc7ec83811dd23c72cb3c73d0da2659c8a490d0ab672c747b6918d315a48146ff928d20925cccb2b8597121e242c21c824919e632cc61c95f70da221dcba098a132ce635c8319603150a3094b0895b328c65f34bf094132d6637dc8178c8b1a0a0e0471c9377298d53fe39e8ef7007607e44859667239253fc4858ef703f2599c48780a1258e60dccc952c7862600ecc82890b0872092436888772e82483cb3996bf01de3d7c879922d2f324b1c775975b302e2432a7fc8fd0fba53fcc1a9992b2171b1c9b45667acce2dbc5cd91c9163a642c47f8b0b1eda4a34b7697fd2e7e2d5c9b257fda392243c8b089092cce642c47f97fd279e2a543688a850fba2e6c5858f6d163a4a34b768fe31bfe4b3cb9995d912163bdc01d81f90e7a45b46798c7525e65fbcc1a924324ca309497892511bbe482c98788770da23d0484a98b930b94c3e9878f3916ae496a9e7c8770da21f740fc873d120606a4050820f1f82168c979924310824f3c84a8f071d2624347cb96611dca55d2bfed1c911fa0284c8588ff03f2243cb338903041e3f042d181a9296611942349469152e2e6c5858f6d163a4584484928d2dda3f8c6ff92cf2e6657644858ef707a600ec39e916d19e62dbc63a8cb30da221dc3ec97412cd61eec5428c2525e249446ef920b1d4603b4ad28c8b27465714bfe905919263ce4bbe8b2f29da42e40a682451c59642e8e491611212642c5cd96671e06642c8e4918d2cce2e6c58e8a9730863ae454297b0a163242c19590b121663cf4860590b99162424b338c7522c23bdc8e485970e7a45b4679890b1736243c6598b1d0da221dc3ec97412fde6284ca490630f76210461296111bfe4b3c978990b2e66576492897b327465694ae297fd20b2324c79c95e725e6490c84a95faabcf2a1443b8597231a45b4679890b16de240c5cd890f163a23f454b9469041e5df458481f900765f447e08ddf24160554af3913d1a06341440991450d46574c7de8f90a0d3215c8cc9068a61f2434682902f261d3c0e8c68b1d0da21f8cca48f03150a3ae49468b092dfe14f42988a9533395fbe36897eeabf72434682902f2bf5496e5b7925b12062c748b494e2a79f) (ReplayFast.packedGroup 6 0x5d9cc678ef7239221dcaaa9479121a0ca41e0958511fa083ca6a93db29666354a268b6f0c025154b378fc4a89b4c843a996fd2ece633c8e488ff0b2e3bdc3ec907b076e3c3cac288fd041e21dcaaa93db31aa5c74a5994d528f224346458d05205e33cc6598a97150a463458e946917362c24be68c39293e65245ab93f12e665e9cbbb93cd1d6a49e4b7595a525820ca41e0944d26421d4cb7e9767319e472447f85971dee1f6483d83b71e1e561447e820f10ee55549ed98d52e3a52cca6a80811dc251e44868c8b1a0a40bc6798cb3152e2a148c68b1d28d22e6c58497cd1872527cca48b5727e25cccbd39777279a3ad493c96eb2b4a4b0419483c10c0a3b4ca7a8f4b20024b841bf94c72faa3d3cce8544db0723f12989c9030c024afca2a88cd2ca6376498992fd115651344858803100a20dc9b18249078252746fb957d0a023b6473d965d1cb21bac34a93f703f249d26fcc8ff0b2e0f0412487d90da221dc6fc9245200e3714b5885e5106e43cc76e98751dd2445a888c90d065221dc73d965d0dd61a94b58980306fe4442c1cd4f520020dfcc1c94c727465f54ae299d09f8b4724990958511fa02047708ef70fb21d4c78788ff041e51e448690071da620dc7e28f8929016746ce894249da73bdc3ec93210ea63c3c8e488ff0b2e0f0412495852dfa585c43b83131bf2491480396b120de178c41b8ed320f2520426288bd118a4cca83dd1c926421d4cb7e9767319e23fc6798cb32b0a2a5c542918d163a23f4a348b9b16125f3461c949f32922d5c9f897332f4e5ddc9e68eb524f25bacad285971dee21dcaaa9479121a0ca41e099bf0492585c3ec8d05280e41ecbfa93a103ee36a413996491e1e322c92a92332e3a563c9d195c52a4a3f3cbea905916de324ca2a993f25095d9e77b9321239221dcaaa9479121a0ca41e0958511fa1f643a986d10f625bf4189895507565d9c1d589551dee4c848e488772aaa51e448683290782561447e87d90ea61b443d896fd06265c0c0fc91c9264233cc6598ef7173666fc1e0887728f224341948c39163a2a14a4f99492b0a23f45ab93f12e665ec48c699752f4e11aca348a97161249fcb1b8eb52eee49e4b7595a50b2e1d4c64587d9076a3c3c68293a103ee5c74acf918b2b8a54947e797d516de1804a2a9653229a20dc7d2576791fe07e4b81c249041e2434be8970321ba5fdc7ec90c925fa600ca77d4ef049e5d9c8f857d599665f54942972b18ee5d048b357d599265f5482c98832df155561e0955533821314c6d5585ac2e1b4443b961b1df25d94bc984c3317e5614b28869b1e3e3b0c819962120ae46fc7698ecb229e55dca1892d6a5df01d4977920927425422b51d6a32d6a5484b87563798724f34b3f8b83170a58dc7fd86612b3e5e8ccdc58db8fb2636c80c4f0f9e1e5f9ca88525592164954cc298c0a93b52749b74ee39dc650e26fcd7e70de2401ab81d3db2e05433e4858249219e3dfc084816b032a37e4bc094aa9f333e147cc5303a606433c35f871b2b09489629892249f43192c3288fa09fdf412c7f798231db154d68649534b1bf637c14655ff814207e401d97d1276664d497e95fea4630c6c1e7846524615e4ebc986d124854c864879321120606a45b78ef72cce45845cd91c9163a242c67984392c8223fc584918d0b2e3db4c568fe31bfe4b3cb998f41121a3414c4b95eb205e0cacc4399c519164764bb695910fba2c745848f6d11fe4634c56859710ae5f9cbbd91992c4631dc94691972a2a65e489e5591984a575cac895ef00ea1194485832b1206113421c824903520c4cc50961123fe55b497795bf03ba3e0408d93b8abdf242c48789032bde2434195843904920c4cbe9961131415646486902f1a0a2c747b6918d315a165c4878cb318725d9436888772b2259e4352869b2c066574a32928d1d265454cbc909d28261784a638e38aedb243c99089031216599c7a0890d08720cac8ec8c8b205e4724c4b8d0517362c7477b91612c822c247b688ff231a62b46ff92cf2e663f8c2cb824919e62dbc1898cb311fa2a5ca3495832bb2642c61297e12eda45cc71c8ea9150a5df2bb6c90b1916243c195902f087233cc6598c393142504cb0895c71c7247fcbb6958f334243241bd9294afa767acbe9590b9fda23fa7a0cef71e82458499096671206590447f890b04920c4cc8595d0aa6f242c21c951b2aa654dac85d90b0b2e1b44b4592432fc6607c15c9095329a480aae8c90f2ba211942348ef722c2599c99089032c8223fc7a088fd31c6083c93580a10626242c12485973216397421c86d11bd6418cc0f8fc123fe37dca8d92bb03ee3b6ca1196a6aba33bdc8b0966712164c84481964111fe165c48781a92ba21f7448784390da2490cbf192ab212a1494ac355d1921e4c8448196671dee4584189964111fe3d0447e98e3014249ac6f593929cbb530472e99ea9bd7642c2cb890b08720924368984520c6607c6f58fdd2a353d065cd932123922c7477b91612cce240cb208b091eda23fc8c698ad1bfe4b3cb998fe3187257dc7a095d123d223f454b84c509760284107958332b65e9c64586a30fb21b442cb890f121610e41248cf31966642cbf19063303e309484a8df728261d54c8f8e752cda54acaa58e39101e340a903d207240638346fb90e6ac83243c48584390492)))) (q (q (ReplayFast.packedGroup 6 0x4a3cafb8ea325924bc448498372dfa1f6436883d3007607e4a578fb91c32532494d8f76a59333ccad292c92b8a322c9d14eb992163bdc990990f23922c745848f6d11fe4634c5696af12123dbcbf8928d16de5454afa8b9b1d725764ae685970ea63f348b688ad18ea51e4b7d8ef728f224347ba91732642643c8e48b1d16123db447f918d315a5abc4848f6f2fe24a345b795152bea2e6c75c95d90b2e240c8b688ad18ea34143a98cb331c2322cbd993c92d5e31d477b9321321e472458e8b091eda23fc8c698ad12123dbcbf8928d16de5454afa8b9b1d7257648b694791eea240c64597b331c2386c1e087531a0a32ccb7a96f3184a5a8c92893a32b8a49dc67995251f9e41646498f39324659fa9e4c8fd152e638ca3480a1041e33ccad292892792500441b912d150a5634bbe93a1321a3cbcba2906927463094ae28f392f955bee67996fb1006452c61286c720d260d43e1973710ae36f4a1a96230faa1f6c4349466a29732cc85656fbadf6452a944c90d06520f8cabd98c920c21fa4944977b23a53dd677b9321321e472458e8b091eda23fc8c698ad2d5e24247b797f1251a2dbca8a95f517363ae4aec890322da31d4a3c8d05196630e4ac299af306e23f454b8ea3150a33cc61294692b4a3dd4a0990e525625714a928fcf16ae41648b392e6ad5f242c77b831328f2243499087532d5e240c30094552ca64bf498d908111fa028493c81f900760f4c85a920aa4f3472499096af0ea6240c30094552ca6420447e9469152e3dbc63b8cf322e22db4a3c890d205e3bdc93c91731a0a2e6cc878b1d11fe2c248c68f6d315a37fcc839733332a4c8498d92fd1dee092418983c133ee634c41b94812d4a37dc1be88fd29ea3e4405092eeb32b6654b3495d91fb2416c6124fd999665f847ec8ea9150a3892840c9030c02368c33890810c2e57f2b57cef7049249e41899479121a4c84b5781f900764e0ccc983d32c7e66fcc3a932124f25abccc98ef728f22434cdf831303f200ecb1f83d32706092489686050c0e640447e80a1041e3f8485994d2b0eb523c47e80a121660f4ca3c890d27060924c3a8ea11efe0a347c28fdca91f1b1c3ee94db320142ce98d90b31f0a3dfc7ee828cb2031b1c3a992651b466402cdfd3211dee0c4c0fc803b332658fc1e99479121a09bccdf948f027211ac867563fb1c658fcaa456afa8f23bdc124927906264c8447f96af31f247249908ef7321e2e6c93c917328f25abcb58946911fe33cc58e8b091eda4634c5682490626180430286072fe25cccac18597317d560e54b98e32b06576458e8f6d231a62b4bf897331b762dbc2cb890d205e34143a98cb310ee1f64b0b8fed3142452cb358a85184a5844448977d2fc24faccf58ea9219258ecc0191e32142530abc8cf6d315a37fcbc890492e665e9c54297cc9fb35d148f158f98b2e24343a988770da23fb4c5098bf2cd65844c7193eb33d66324c7c8fd8ad6323fc2cb88fd317f21dc36898bf1b462102b57c8ff1dee092493c9479121a4c843a9826f07c60f0419496af2d623fe47e5820f121a3fe40508ef704de09241e096af065266fc1f191c90b2e0c4c9908753225a18043028607134e56346dd93a103ee4544c7198d33192432421e93c9200252ac41b94f531bd3f2e7e5948131c640ecc694fcb81423bdc137824907825abca3c890d06520c4c7e59875222e47fc03a986f06f2487417f93c12fed5ac693c8ef711fe0c4c99096b111f940ee81d98c8a2a3243419483e30b2e1d4c3ee94811ece4f0c9e485390a7614f4c6491511dd23c1c2ef94330d2251ecab254819006201441e93c2ad63586ca3c890d065209bc3a988770da2130cc5f94891b465ac4a4082b905265754ce594831ba2598293cd479121a4c843a98ef723925bf4ac288fd24f2242c8e493212b0a23f4107931328d22c7454297b1152e527cca487d90ea61b443d896fd2c2e21dc61c8ef7062651e4682890d173632cc124902f30ca07e401d960930be59cc1e98f8316ae43249f88eb51dfe5cccbd399730da221dc2cb98a12cd640042d985b522a64b0c8dc5973961633cccb986d110ee181430390dd29a63c7cca98e7b216666b2cb9d9732636654c7868fcb2ec62dbc63b8e5531fd65ce6798c39163a527cca493f12e665e9c75a993522a642cc17699732cda31dc5b798fea4f3240c30094552ca64bf4485931b30ca5a7e0fc96732d3d63fecd798ff24f2478ac32d479121a40bc98991c92642561447e9469152e2c74542949f0ea6585c77b8d051736643c65988ff161246347f69283184a33ccb9995f716ae30e4be69413293e4a0cb99967924fe6194b7595a5259257148db90e526b264fc7e353138fb24c843a986d10f625bf4b0b91c910ee3bdc1899479121a4c4c4858b9b23922c749908a85293e6524ac288fd16ae4fc4b998eb5041e51a454b87532dfa585c3ec8c391dee0c4ca3c8d05121a32cc1e0902f06525d9cc6788ff161246342cb97cd2eee33ccbd393cd24f25bacad292c120f60edc1d78f0f19165554772971d075e243419483c104924e84c6a97d12fee44b47ec90c925fa53bcc2c571dae3a60e48888b6f2c425154b378df8b0732a1447f918d16125f3461c977724f233cc2cb9479121a0ca41e096170ea632ccb8e91112c4260e46fc5555a0f60edc99087532dfa) (q (ReplayFast.packedGroup 6 0x105c90e96c7268a377417f8e7723b6628c481592b9216472499091ff32561d2445696af121a0cacbc988fd01421b4443b8ef70fb2585c97893632642585c97891ff2d5e2434195979311fa028436888771dee165cb0198a1113244fc58481f90076377caff513fa642585c89f8c75325660dc6128c391736472458e8ef723fe2a14bc98a97308624348c68ec72e6659e4c8795f719e645b481788fd28d2341465997cd282666bc95a95a52582322cb6c536391fe07e401d97d11bbe4ecc90580ef326a1024207977f267a4d2c4818841226a18049b188cd245a43d484293a90a023c7ab6cca852f9a33cc9d195c52a4a4adc9489023209a346c9fc96d916ae5dda89fd32123fe165cc5096112d5e21dc368960311324bc4c9588ad121a0cacbc988fd01423bdc21c8775227e53d4c22951f27425fdac95cef712120924b57843918ee2434817832b23922c7499091ff2f262a5cc9588fd28d21b4443b8c391a0a2e6cc878cb3150a33ccb4f88ff161246342cb8dbd25065f34bc898a1184a5cccaec99af28265844b7596b31bee56941c08b572826463463b8b1d24fe5ddc87291b72a825c4472694c71ca64ddc5b758458492165cc2298a129ea58448dc8df72cea4e84be8569f81425a7abc9d793317d47fe48591ff121a5abc2368ef7264209bc7078e131dc261e40a490c71d4e4bcc45691c921d623fc2cb8ef91126226441c883d1e3e52049a38749121a1134c719288a68f240c9a398552e253be677c91ff121a5abc2368ef7264209bc7078e131dc261e40a490c71d4e4bcc45691c921d623fc2cb833d2b6e240c226926b1c3655ec10780811f2263547cb959b270a3c1cb0d8fd11e1636ec97891511b5a474a77cd1c91dee2434b5791ff21d623fc979932111fa520477c961b2b9a1d242cb88770da25d5c26190572862214480291491dea4232707ce0f04825102979cef7121a5abc8ff890b2fdf2424aab846d1c260b2ccbd51ff92164c848ff97ef0da22434b57833d08da3bdc1e092f303f200ec09c98cf24de06cc0d899632e9e5abc99097ef08da633c48181392ede22b48e48877205246eca0d8e4f1db95d3eba782452d524bc47f852f3a64247fc97988372d5e2264449890d1e2a23fcae697ef0da2472443b8f37329246ec95f949d2afa23fcb57833d08da47240d49562aafb3764abe85011e3e39ecb2e8e591d5e4fdaca4d1ff11fe4bcc682890d205e47249908cf319663c5463a9949231a2c746ff874910062014b308b092ad64124542927b2bea2a5c5cd88fd28d25f34cd78ef7321e57dc8b68ea32b4a4b04c1b8c2512062dbcbbe8b572b1266d495892e72b8a4164a9293f92be2346c83e90231e9a4ba464592e4a5e74bcca3488ff239221dc990950d184a1b44af0890d23fe3c5463a8cf3231a2c248178b1d329237fc61c8d0517363bdcc878cb3251a56dc8b68a852092240c5b78f312e024a3c5ab8ea3328e569495892c12b8a5494c0386d11e6e165c26198af0a7a169c7cd58af8da23cdcb0b88510b2e21dcc57976526f2130cb0d8ef90a7a1a6c76194312da6624cc1d9621229e16ac74b5807952e601c973905927f257c468d907d20463d349748c8b25c94bce47f91c90da24c84af0885123fe57342cb87492eae21dc47e97650fc6130c97994311deb22b4802869b1de93c5699088ff1dee0f04bf787492d5e0cf4189843904923c54b59958b06fa3b8c4018805113220dcb3088fd1f224bbc88b97d12a264e847ed951e9dc75abc77b9321067a10e418983c12fde21dc236950d33823b8ca8d88ad067a11b41db82732fea501cb278903305e5082a8dd51b00ea56bc8108e0f059656dca6a97f5120547fe486890b23fe04e477b83c7007607e44848313239221dcb57833d08da4c8421c824929f24c0c050977f23f6501cb328903226a4364c6688cd23764dc43ec98b0a1b30284484824906265b2486c8f991f3d4c0e43b88fd1dc609d49814f9f9f3e0a328ffcef712120c4cb57833d264223fcbed8f15121610e41e091ff1bee0df478988572a16522444b888d113223f4b7e8f9125de3b6cbe8951327425f1a789cef726425abc484890b0782670477180a1067a5f6c21c91ff06263c4c99089091dee5f6c48583c12d5e0cf421c8df723fe0df4ce08ee31f22028491883132742544401b80bb2192658490e8f8105fe4f7c7d7551181423bdc189932112165abc78a97db0da221dc236951123a248441db8f5f21e63f6c9c9940731d53c4ebe897f721913b8e368846d11fa5d94261869b27863b8c78956af92164c846798b9b2d5e24247b791c92b0a638477b8eb922da31d4bf8974118495fc658e8a9730865fc4b99990f2bae23f4a34947916de32cc54297b1290a5cfc8565585ad5e2424990961b2b0a200cc725585a6425abc75c81f91dee00ecc7089090fba586cac287531f9a6104b7995e92416377cb4e8597317d5a76a47985d0b4662fac70d5851d723bdc1e9803b03f24c84b5789091ede240c3a98fcd115a51e448698e12d3a2434194826f0ea6586c3ee94812dea5bccaf498ab2af63862b4ec8fd31c60284b4e9289225a5002ac2d479121a40bc77b8eb9007607e499096af12123dbc5b7890322da22b463a8d050ea62e6cc878cb323922c74ac296172dfa60dc47e994925e22a146129469041e5fc49d994852e66) (ReplayFast.packedGroup 5 0x412cb57960308da09bcbf788ad314a181ca5688c90ea6165c43887f70fba586c7b393c324ca62ec34f94290eca1e4427c91f4a95b23f405094ad2726608c47e820f01423b9480894d51e7a0204837959ab047608cbef57efad5e242c99090e10fee23fc8e488712c060ccc77b982504de23242cb987725322424bf783132fb65acccff8ded21a63ac477498e3057250cc87490451ece26249125825ad5e438447f85972642609436887531fde1f6479b8e75204d3afe2368ebf24de23f4a798f66a1c3438499092f12c2d438677b90e1007607e4b3a80a132562434b579321121648c419597d12416377c07580ed326a10242028433081e4d2c8ba82192eba4abca5596b8a1c3438447f8857184a3bdc990990f1736472458e8b091eda4634c568dff2d5e2434c9596752b8e4a3482497332bae242c8178cf32c2251a48b991ff1a0a32cc8b888ff2642165c8ff98bea2e32a5c8b8890d06561134abd98e31efe64bc8d899032a0545c64818b6d22e25454b348a852fc23894754998b256a5694960916d121640bc67991731966322c9d195c52a4a4adc9489023209a346c9fc905919264a1478e8c74aa07540c98c51b1b1c6083c486832b014246c414f80811f6654d47ee592fb1c62434226832b24620284c9798c920c20c7c18e829b2fa260148f955c792160cac91888572c22028448495c708720924b2a99eb1bee0df48648f9100ea48746ee82ff27be566a870c6d121c164be486844d065655ecc9798c8a1c33bdcb57932123fe438448592312aae2264402880326361d24b3a80a1325624349e1990b12064afcc5081f900760f4cbe88ddf2766482cc9a90c901d603b420484050866103c9ff9175267a46b4bae8f07108a44d485888691f424142c50d1ff11fe165cc50590ba64247fc870931b2cea0284c95890d2d5e3bdcc71990b03f25dfcbe89812b21764acc718ef723fe438498d96af121a1134485957b1efe48c4b3a80a111fe642c2cb884510fe632401b90612fa24c6418f831d053607dc9ba5813881264d2aabcef72d5e64ac48689092aae59d48ff98131dae23fc2cb98a09daf242448582491dae67c4cbd5675921623f4c9591ff26423bdcb3a948f22b25abc486832b089a64acabd967526423bdc8ff88fd291e1b44735515992064564ae44e6ba6421d2473587dd233e586c47f9993115a3bdc1e9803b03f25bcca6d8e192766482c6ef8da312da6174b5f85a31e7a0914420922b1db621fc7738dc71f3a47949d583512a09523e47f8909291e664ab3ad32123fe23f42cb98beab8f2424124843906260cac91896112b8e67acb598df72cea0deccbf80750846))) (q (ReplayFast.packedGroup 3 0x3afc792948f11f95dc6bb888fd3056028489954c58ea6242c124831307a600ec0fc94c52eb6585c3ec96fd11fa1baccfe8f85240e597a94cc8710fee4a64b01831326626332825c6d1264223fc77b90e10fee412c481929312125f6c189977111fa0284300952925fa23246ec9825121621c42cb987725325abc80996032b8e09bc19999f73382411486a98531f5e3e02825d0e1264223243a99825121621c477b87f711fe165cc3b904b25325abc8e486dd0db61b646dd97df2a023b8448492fd06265f6ca9b9553298236ccc71807532ae1f7427f98e6a3934c8477b98252392438447f9299121621c43fb859730ee) (q (ReplayFast.packedGroup 2 0x4e5c48181a9115a412c1e9803b03f221c43fb98a51d7e181c42095730b463b9434f94e929e2431c209841b1fc2083c47e8e6b2ec9580eb57932121c257e43a49397120606a482588710fee3afcb0155f99dee4c84b5790e11216412c48483d3049210e4afc9299062600ec0fc8871298a5dc448499930352) (ReplayFast.packedGroup 1 0x120223ec482932121c2242c8258ef70dba1b1c36d86d930e65f7c4844ef79dee242cb0196c92d5e4c8487095f90e92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008808000040080001000000000000000044000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008808000040080001000000000000000044000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008808000040080001000000000000000044000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 90, 156, 175, 186, 207, 215, 219, 228, 235, 250] 0x400081008808000040080001000000000000000044000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe61ac31823) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c678c7)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe65c5388)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcbd9031e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x13224444809) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf4de2258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12589a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11a804)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21d432855) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x107607262)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21a432849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc4581300)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d877) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61d439853) (leaf 0x146685508))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x111e1c436)) (leaf 0x1be3746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1a432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac738e3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21d439855) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe95cb252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b43582d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122814)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x15623c45883) (leaf 0x151872))) (.fork (.fork (leaf 0x108153) (leaf 0x103e003fe)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xd219c32829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3983b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x114a27)) (.fork (leaf 0x1021c43786d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10fe18268)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb7d68236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea1d432835) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf0dda256)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xe21bc2782f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10a60d418)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c841) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfedf63ea)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2ec568ab)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe619431823) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xca18c22825) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be36c678cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc8250)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7a0d40e815)) (.fork (leaf 0x1922a444809) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5)) (.fork (leaf 0x1021e434839) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12d8aa)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de1bc2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdc5b124a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x16e2644b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10e615266)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb5d64234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfa1d432835) (leaf 0x149862))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xeedd63aa)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xda1942682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd55a3246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x620bc1682b)) (.fork (leaf 0x11518f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d21a432829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc658523e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f879) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12f82e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61dc39853) (leaf 0x148689510))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f897)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x113e2043e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xd219422825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc32855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeb5cf252)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd1d9c244)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44888d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x105e04262)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21a433849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc2d7e23c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x6704e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfadee25c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145683504))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc32863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x2bb))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x110e1a432)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d639c718a3)) (.fork (leaf 0xee19c23827) (leaf 0x125643484))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb9d6c236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1dc39867) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12c828)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x142854))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd8daa248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x16626c49883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde1ac3182b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc9d8c240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15222414809)) (.fork (leaf 0x18622c41803) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x128820)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17e2ec5b8b3)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea19431845) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c668cb)) (leaf 0x340380600a113c27048020))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14685c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe75c7250)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ac3184b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x121892)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15226444809) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e43b859) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf5de4258)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10c159) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb4d62234)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xf21d42a835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee5d5254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd45a1246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xde19c17827)) (.fork (leaf 0x10d18f) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x108e0a264)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1d21e434865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11f80e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3b85f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x1448d8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12789e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11361f26a)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1a432845) (leaf 0x138840))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfa1d439855) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x140850))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1318b2)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5702e)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12e82c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021c436851) (leaf 0x144e82502))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd219c32863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110619430)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce19c31827) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb8d6a236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf1ddc256)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13625449883) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10ae0e41a)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d61b43582b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x12622c41803) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xff5f73ec)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x115623444)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da3ac728e3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x129822)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b435865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13623445883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21a433865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf7de825a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x10716f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134838)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb6d66234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0xea1942a835) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12b8a6)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde1ac1782b)) (.fork (leaf 0x16224447889) (leaf 0x154878))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61b435863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc758723e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x2022043c871) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfe5f525e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39863) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe35bf24e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c4f89b)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x116a2b)) (.fork (leaf 0x1ca1a432825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb2d5e2ba)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12a8a4)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd259d338)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x10e18d) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106605262)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc357f2fc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x73066)) (.fork (leaf 0x1021f43d86d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1d439853) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x13225c4a889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11161b434)) (leaf 0x10e1d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf3de0258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x10e1ed)) (.fork (leaf 0x1de1bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2644a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d61ec3786b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcad8e240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18624c41803) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe5dc4250)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3946a8c5)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xd219431825) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8c7)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe6dc6250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61ec35863) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121812)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15224444809) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf55e3258)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10210418821) (leaf 0xdb5af24a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1aa25449815) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ca19422825) (leaf 0x139842))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb4561234)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf21d432835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123896)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1328b4)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c63867)) (.fork (leaf 0xf21a432829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4d82302)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x610a212422843084)) (.fork (leaf 0x1021fc3d86f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x144858))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe0dba24c)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1358ba)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1d439865) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b435865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x122894)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10c153) (leaf 0x131832)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21a433865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x5602c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf95eb25a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1161ef)) (.fork (leaf 0x1021c436869) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619268)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb8569236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10ea1b)) (.fork (leaf 0xf21dc39867) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xf15db256)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x124898)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x720dc1a833)) (.fork (leaf 0x12e25449883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ae0e264)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc8589310)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x20220430841) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xff5f725e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61cc31853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac568ab)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ca19431825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678cb)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc838e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xce595242)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xba1540e815)) (.fork (leaf 0x11e23445883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1035ff260)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21a433865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x85)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf75e725a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10e615428)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb6565234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d42a835) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12b826)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x12223c46889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c638a7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043e879) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12f8ae)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c5b897)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11462126a)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ca1a432845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb255d2b8)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xea1cc32835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd1d9c336)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0d416825)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x105e04406)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21a433829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc357f23c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x6a054)) (.fork (leaf 0xf61cc3583b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef25c)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61dc3a873) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x110197) (leaf 0x2bd))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11161b268)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 27 6 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ce1dc33827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1dc39837) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12c8a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd95ab248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10c611266)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d61bc35863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xca58d240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19222424809)) (.fork (leaf 0x14624c41803) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1288a0)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x116e2626c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ca1d432863) (leaf 0x13783e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668cb)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe75c738c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcd593242)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x19226444809) (leaf 0x150870))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239471865)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c470881)) (.fork (leaf 0x1021e434859) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12d82a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb5563234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xee5d53a8)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1b43282d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xee19c1b827)) (.fork (leaf 0x11018f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1d21a432849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f88e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61d439853) (leaf 0x148689288))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3345688d)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x113e2026a)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb155b2b4)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeadce252)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd159b244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2b44688b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0x105603262)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d239c718c7)) (.fork (leaf 0xe21a433829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11e88c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5b036)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12e8ac)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021c436831) (leaf 0x145683286))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110e1a268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb956b236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023f47a8ed)) (.fork (leaf 0xf21dc33837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf25dd256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x1de1bc35867) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd85a9248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13625c49883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x133836)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf61bc35863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x120890)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x14622c41803) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xffdf825e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x14585a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe45c1380)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc5a8b3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13683c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b85f)) (.fork (leaf 0xda1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23dc798e7)) (.fork (leaf 0xf21d439865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1298a2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de3ac7186b)) (.fork (leaf 0xe21b43584d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcf597242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13623c45883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x103e00260)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da39462865)) (.fork (leaf 0xd219c32849) (leaf 0x13c848))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x87)) (.fork (leaf 0xfa1ec3986b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf85e925a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1101ef)) (.fork (leaf 0x108a0f) (leaf 0x143856))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1348b8)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d6394718a3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11b806)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ea1d432855) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf05d9256)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd65a5348)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1a224447889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xf61b43584b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc758730c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c861) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfedf625e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61dc39853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee39c5b8a7)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x114e2226a)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb355f2bc)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xea1cc2a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xecdd2254)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15a29416825)) (.fork (leaf 0x10f18d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x106e06262)) (leaf 0x1ea3746a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d21c434865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc3d802fe)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x79072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf025c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe05b924c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644b889) (leaf 0x63e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x111e1c268)) (leaf 0x1141d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(finish h)⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 7 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf45e1258)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x12581a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10ce12422)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba1340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e61cc29833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c678c7)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11762744c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eb64a883cd00ee033a7d5c951079a02140674fa987160e247814fa787b21fb27d2c36d06e63c1a7d1cf0d07460e7c0364fa19b9e377a7a9cf53185d3e7e7a98c2c9f3b3d4c6154f9b9ea630a27cccf53184d3d267a48b449f2f3d245a14f959e922d027c9cf49167d3e467a48b3c9e6f3cdc59b4f8f9e6e2cd27c6cf3716653e2e79b8b309f133cdc5974f299e522c627c3cf29162d3e167948b149f073ca45894f819e522c427bfcf3515753df679a8ab89ef73cd455b4f799e6a2ad27bbcf4115313cee79d8a889eeb3cec5434f3d9e7a29ea798cf3d14f13d165358f451e6229727b9cf4514b13dc64a7872e9edf252c38b4f6d92961c527b5c94f0bb13da64a785a29ecf253c2d04f659296166a7b1c94d011d3d863f58a090fd93d7e39488749ebb20243f44f5b8bde1b527acc951007a033a7abcf0d0b8216ea7aacc410e5a310a7a9cc231e2230927a8c1b912a93d3e46289551e9b01344ac4f4b80ee01b2796c84110863c12793c33d1c160d12794cb0d1e1e2c3a79bcb2b165a3cce4aa814b029a255c312895c9e5f2c6c4cf8b1c9e572d1c5a48f39830225527a4cb391e2e2cea79fc0df15c93d1e7a38af515ca3cfc7a38f431e6a2bd47a48aab15762b347a38af715aa2b7a79fcabf132e2b027a4cae51542263c5514f479e8e3d2479a8abd1e862abc79f8a9f1e762a3c79c8f2b1e5e3ccc79b8f291e4e37746ed8a1e9e4f3c9c5164f299e5228ea79bcf3714893cce7998a529e5f3cbc5314f2b9e5629ca79ccf3915013d2679a8f431e823cec79e8ad115a62afc5608abb15562ab45508a9b151229ec7a48f311e5a296c52e8a5714963aac5244f4994d603c45324f4795aa2b8a7a2cf45148e3c2c5244f459e5a292a79acab11e2a2aca7a1cf411e7e2a727a0cf411e863cd47988f2d14da29bc5338a5b14ba295c5258ea914913d0e79e8a7c9e833cec5454f3f9e7e3cf479c8a7e9e7f3cec5464f3d94ea3c4c53b4f3b95063c345424f399e563cd45384f2b9e5e3cac5304f2f9e663cbc5284f339e6e3ccc5214f379e6e3ce46ed8dd914393ce67938a2a9e6f3ca451c4f359e563cc452f4f2b9e5e3cac5274f2f9e663cbc5204f339e663cd46ec8dd714353cd67938a289e673ca451b4f319e563cb45264f2b9e5e3cac51f4f2f9e5e3cc46eb8dd514313cc67938a269e5f3ca451a4f2d9e5628f47968f2f1ba6374450a4f2f9e4e288a796cf2914613cae7958f2d1baa374c50b4f2d9e4e2892795ca331e5325345174f2792922882792c00913ca002a791c00913c6002a790c00913c2002a78fc00913be002a78ec00913a6002a78dc0091382002a78cc00512f6001a78bc00512f2001a78ac00512ee001a789c00512ea001a788c00112e6000a787c00112e2000a786c00112de000a785c00112da000a784c94f1296259a783c94d12922592782c94b129e258a781c949129a2582780c00b128e002277fc00b128a002277ec00b1286002277dc93f00153be649e800a9def24e40054ef5926e002a779c92f00153bc646c800a9ddf235c0054eed91aa002a775c82100153ba640f800a9dcf1cec0034ee58e72001a771c737000d3b8639a80069dbf1ccc0034edd8e0a000a76dc70300053b6638080029daf1bf40054ed58df6002a769c62f000d3b4631680069d9f18ac0034ecd8c52001a765c627000d3b262f180069d8f17840034ec58bbe001a761c5dd000d3b062dc80029d7f16dc0014ebd8b6a000a75dc5b300053ae62d880069d6f16bc0034eb58b5a001a759c5ab000d3ac62c980029d5f16440014ead8b1e000a755c58d00053aa62c580029d4f001c2c480049d4b001c2c380049d47001c2c280049d43001c2c180049d3f001c2c080049d3b000c2bf80009d37000c2be80009d33000c2bd80009d2f000c2bc80009d2b000c2bb80009d27000c2ba80009d2300242b9800a9d1f00242b8800a9d1b00242b7800a9d1700242b6800a9d1300242b5800a9d0f00242b4800a9d0b15940044e838ac60022740c561001139fe2ae80089cfb152c0044e7b8a92002273cc547001139de2a280089ceb135c0044e7389aa0022738c4d3001139be26880089cdb0f740044e6b87b60022734c3090009399e18380049ccb0c140024e6386060012730c3010009397e17f80049cbb0bf40024e5b85f6001272cc2f90009395e17b80049cab0b3c0004e53859a0002728c2cb0001393e16480009c9b0b1c0004e4b85860022724c2c10011391e15f80089c8b05840024e4382be0012720c15d000938fe0ad80049c7b05640024e3b82ae001271cc155000938de0a980049c6b05440024e33829e0012718c11d000138be08d80009c5b04640004e2b814a0012714c0a30009389e05080049c4b027c0024e23813a0012710c09b0009387e04c80049c3b025c0024e1b812a001270cc0930009385e03580009c2b01a40004e1380ce0002708c0630009383e03080049c1b017c0024e0b80ba0012704c05b0009381e02c80049c0b015c0024e0380aa0012700c053000937fe02880049bfb00a40004dfb804e00026fcc025000137de0028023000d37d60028021000d37ce002801f000d37c6002801d000d37be002801b000d37b60028019000d37ae0008017000537a600080150005379e00080130005379600080110005378e000800f00053786000800d0005) (ReplayFast.packedGroup 6 0x91a7fbc9570baa3fda89ec4bb02d6122a89dc6350c763c127a2c9330b393cfe15d89549e6b080c1008f029e8704d485c4f4187761f344ad4f4786ca25627bec63d0c7e3c127bfc3e9092a109a794c44112b93cde78585949e93255c31086b50d513cbe64a837b192d44de89b8f2f1e923cdc7c38b291e523dfc7be8f471e823d0c79a8b0915f22c2c55f8ad51e7e2afc57c8a910172254279fca99155a3cfc55f8af901b62a8279fcabb15522ae45678adf1e7e2bc27becf7d15922b5456e4f7f95aa3dfc56f8af31e8e2c2a797cf2b16a544de5b38b65226e2d547978b56a26f3e1c5928f8f1f2e3cf67958b509f0f3e1c79e8f3b15e644dc7bf8ae09e7b2c1c79d8aed15ca2c1457d899915f13cee89b8ad515b944e67bd8ac4a26f3dec7be8aca9ef73dec89b91391e763cf489a8f44a2733d5454b5137a2322a9a89aca6521b2299a899cc151e36305a898cc4f1e323142897cc5d0eb6317a896cd13101e3442895cd73095635d281cd0391b3e14746ce5039a072257a7bbcdbf1e463702894cdc71e4a37227bfcf7d159e3dfc88c8f4315553df67be91291eaa3dda894d11915513d56548895101062a4a893d127188631047aa82f512b9449e4ac8c410e56310a892c251044e01ec4a85123847e255a890cf050e961fa288fc3e11ff544764aa81cb00823f6288dc95f2056239288ccaa120122a8a88bc955037238d40de51159e123c54783511392be23ec33588eaa223227c5058898a21f355c22f8d58a21b22b444e510b9e664024351823ea2131eb44ad5107870e0e04783510592ae0504862510391ca257a880c24912ad43fe283895ea1fb25647d28f070086404a87dc95f123620d447250f9905a20bc78250f78c8e254a87ac04906bd437e126824f04a63c1c1be90df12d143ce0f181e51e0543be1a28f27085e109c73390eea1e323e441288eca1df38fc78350ed9cb23c1a875c48f093225a2874c7290f81439e01d8952a1cb3edc783803701b1438e2928253044d43860a3823ea1bf123c1bf8344a1bb079403650db8e9a1d4c78250d9809e255286bc44f08a23c1a86ac0b101663c0a869c40107fe3c0a868c491093625a2867c95906ca26141b44e7d9e3239f473d830aa19b256c3d589fd0f59432e4ae8e371c8a110a864cfa5067d431e3d3895a9dcf1f0477387b8a18b093c12350c384a23c1a860c081019d42fe6ab88831ab142f63eb87d91e1142ee7d2900ea17308944c48228a16f14bc1748851085142d6097901aa1671144097842ca1630ac4857c1671fbd42b622389a5088142ae07f8f091e323eda854c5f10fd1429e4ab84ff09de08fa852ccb90f2a32ea851c65b0cae25aa850c6590cbe25aa84fc95512b2413425d903d06be06e472c8e351e0d427648d891f12ba3fe44ab509b8e821faa81ccd9d1b3e40e447f895aa1331f543e88f08a12f1d0c4208898a12b17447965093934606fa848c839106e3c12847c36312b142365c18b98a1172f3412a8bcea113246c843c727210b1f044f487baa1071ebc4ad50818ba23f7283fc3e9202d41f63e089eb0f7d41ee3938f04a0f3148c114507788ca25a283ac955204226947ec507390ee280443c5071856203fa837c63320db184c304506b92ba246c7e78876a0d3361c78f8d88a0cf26dc13f5065855a03fa773cec51dcd408e1559022a0c71cf43f75061856a03fa82fc80d1fb941764c680f8a0b732dc66550599a3a3c7468f504b9b52412a82bc51b0a09415615880f8a0a7274428450518d5e255a827c3e90a0541364ac84bb06c540d681a8db2a09740d46d850499e4225aa823c917121e25aa822c281136a09f2821c9170de62502767c9530c8e3b3c32250418c72227a81bc91b206d40fe4ac84bb06c940f64aa84bb1fb140ee6ab84531ab140e66ce852f1b3d40de39487b8a06b36b47908daea0671a143418f04a0633f3c472502f92ae3fdc48f8ee10d563b2c784502d9d923c22815c6810cfe3c12814c639113d409e39e9014a04b20243df502383f209f2810c1c312a9407e396895ca00b40144ab501d922224644b5501b8856271c216501792be079c80b4ee79dce3c2280cc149096a071280bc51b0a11405640487f0a027256480789c906c540463a2889aa01f0d9c4ac500d8cfa257a805cf210a99402604685d712ad401e1588286a00b19f47fb50038a0a257a7b1c9570bae3d8a800c311061a3c0a7ffc9591e123f3438e877e9ffb02142e3895a9ff7109c2178e3f089e3c1a7fcc955029212d47a84fbf862a3efa770c7b91dc21ef27fbc957123e1a927facf0f0cea18443044ff3829210f27f8c95f0cea3fbe47e88e69fdb255c09e82489fd72544147807501a53fa632886571f813f9e14781ed05053f9678786110c6a18227f1c1e1050d3f8639387b89fbf0a1c4dd82809fbb1efc50187bc9fb7246c3dc4fd9837a25527ebc8f7117224ea7eac6e50dce25aa7e9c8fd12020e9a7e8c95101020a3c0694fcf907a20fc7824fcd8f0e1e147844fcb92b21d5446287789f93246c4af4fc58f7e1ef45018fc512ba0f8c2864fc79006202c4b54fc58a7e24b44ab4fc18f8e3f027e1c7fb0fea25aa7e0c7cb1e113efe1898f029f7b255c29e8fbb811608fa7dcc5c51f56256a7dbc103020a3c1a7dac9bd0d293ece4ab8249134e09127d8c08b123e255a7d7c77d12b1)) (q (ReplayFast.packedGroup 6 0x3e827c2cdb51f413e3e6db8dba9f2f36d46dd528fa51e2de279ed28f16ed44de947913716f53e4e7c98b5ea51f4a3c79e8f971f1e3e147c38b26a51f3e4c5b1528d9f262d827d0cdb91f4140d66d59034a073366c81c528b9b3240e28c4cd9723114a266ca9188a0d335c483452879ade41a289acd6d226944b66b591349ee735a47b94f319a1e3cc27bacd0d1ee941666859059225a345a82cd0591a454a166689283997a4a06656927f993245be6419127a25e31b27c1cc3f1f053e2e61e8f8a9f1b30ec7c65131986e3e52897cf99225e44c461a9127188944c68988c52a25f44bc6304f53980a3d4a7cfcc031f3d3e766008f9ca2672ff47cd4f99a4fa3e648998bfb22de302a899d133183149f65f2927b97a249e65dd9277974a49d65cb927397023e065b68f899e562d627c8caff22313cae8958f2b1f223e2458f8afd1f013cae7958b4aa2572b9c7bbcac315ad3de652b8f78a25329547bc4fa19f4244a47bb8dc4a25344a46e64fa19f4244ac7bb8dc2a25744a46e55069a0d236148958d7aa0d341a46c75135a26a360c8958d78a26b41a46c64f739ee636048958d769ee741a46c54f319e6244b468d4f31a0b2349a7bacf75225a34627bad0591a493d567aa912d1a293d5682c8d209f073e0c7aa912718993d568988c5a9f0744bc6344f8b9f163e0c8938c4a9f0744c462c4f8ba25e319a7c6cf8d1f16449c6244f8ba262315a7c6d12f18c93e567ca8f8d224e311a7c6d13118a93e568978c629ea73d4c7ca916f18253e568998c209f3f3e7c7ca916f18213e568998c1e9f3b3e747ca916f181d3e568998c1c9f373e6c7ca916f18193e568998c1a9f273e4c7ca8f8516463e327c9cf2b169d446688c8f931f163e0c59051199e562d327bccf7922323d547ba8f311ee644d2938c03d12a149be6838d0524de34141e78d06a4df1ff44ad526d87b220644ac50ed9e220d1479390ed05a142ae2ea90090b9a42aa935c51b0a6223a2934c53d0a7e43a44ae52679e1e05ec0a1811ea4cb0a340998228a4c73c443a587250e0d498678685c30b75497e786807500d9455e47d890111fa455c217525d9e1e0f9c094811ea4b73c34054808b00d9453647d914ca1c3247c4ab891b124243844ae506d9e1e41b286ecf0d21b942d622890b4a1e343c44af50c592ae04f486252599e220b6c1f282d0a4af3c3c0bc8145023d3c967928940a4ab246c4ae891f12423fcc4ab50439e4a410a929c8a7117e2272928c30f062e3d744ac524f9e7e1bda7f1c28f1fc549362f8866f1ead492e7068e0301fd49263f589ed0fe1491e13f89ab050549164a9819b13360672921c95f0a1626ec282505da0ba03f2920cf15014d48fe284895ea47b14044af523b8a16257a91cc43d12b948de3568956a46b1aa44ab52338d56255a918c6a712ad48be78d86fea45b19344a9522b874e256a914cf110e0d489e43d895ca44b21dc4ae52239e4224c2910c87512b9487e3bc8958a43b3c8c2af521b81a6254290ccf150bc9485e3d6895aa42b1ea44ad4f6ba0123daa909cf1105a148463c08958a41f1dfc4ac520d8ef62562905cf0f023d48261d2895aa40f0ea44ad52058756256a901c3af12b53c7678e83dea4030eb44ad51ff9e2e18c28fecf0d00d947ee0668950a3f3035c4a851f7819e25428fac0d112a147ce06a8950a3e33c2c01551ef837e25528f6cf19061547ae21f895ca3d3111c4ae51e7888a25728f2c44312b9478e78b81629e3f3c7c26c51e1837625528efc1a112a547760cd8952a3b73c4c03251d9832e254a8ebc19d12a547560cf8952a3a73c3c30451d18486255a8e7c24512ad47361208956a3973c6c16251c9848e255a8e3c36112b147163248952a387190c4a951c18c96254a8dfc64512a546f6791893aa3770da44ac51b986be25628dbc8eb12bd46d67928940a36723944af51b191da257a8d7c8e912bd46b6473895ea357140c4af51a99e1a16ea89ccf250acd3cee22a845912d13e167c28f3b16062bec57c810b12a13cee79d895115aa2b6489c8abf015e2b028d3c1e1055a0a228d2cce3213233928d1c19912a5468618c831b1e05467e4af891d0cfa440a8cec2f305e23f6c4ae519b8cba3f028ccc7291fb5465e4aa817b02863d428cac1d30375464e3f48a050fd946461f68f02a31f3c942ac8566a03338447029018a31b383c783518b913e281c44b5135a26a29a281cd0391b45462681c8da09e773cec5774f559eaa2a5288cd1191549461e45f889ea1bf09441278f0705c2437c1a2518592b20bd426190cea307089c4d0822aa30335f44638d7ea2fb04c48be517f86523e941928131084a45f67228228a2f732541ba8c96a2f32f3435d8bcea2ef338c3e68ce4a2eb2f3435e8bcea2e70cf472f833ea2e33c64783516f98123cfc603516d97b62f745e68bcf178226fc5dc516b992a1e2464b51698d4a255a8b3c95f111e239a8b2c951019e264406651638ffa1fe4187833ca2c312f44ac88cb096e25728afc149088945761a2897f0681456e7178e2d1ea1456617283a6a2af0b944ad515592ae091c89184451c3a435a8a9c8ad222145460e08954a29f23dc479896aa29b23f4480895b05ca109a8a5cfc30fd94526172852d084d451e3e487c512d54516170844f0855450e4a880d712fe034a8a0c2e50a32109a89fc957049a) (q (ReplayFast.packedGroup 6 0x486aa0ac4b30915504e2599238a82300fc01691f0a81f131425a889aa81b05fc0c08898a8174b84924536b815a4daaa04c91d106a23baa03c4c5096a2282a02cafb02162be275ecebd1d563c12a01c0b50fd550062f485ed1e094ffe78290910c463f929acd35912ad4ff602493fa9dbf20ac4774ee39dc63b7c3e053fb805e47c29fcc95f123e46ba9fbc4b509154eb645593aca7eb22548d953f38e5221f29f8c17f056241129f7c4a90956254c89d889aa7db25540258955098605240be8f50a7d70bc490953e99cd24f9e1e08f06a7cb1aec8e553e386ee3c1a9f0c08b25993b162468968a7070aac9c14f2592323c92772c7b91dca1f047628f08a7bf402489153dd923e4f6e2ea87b8a7b3357c6b0903b1a8a352a9ebc08127694f566a58d5aa7a72df40ee8b7ea7a32f3435f8bcea79f2dac94253cd894a4f2e293921c9f0f2b547c353c9807a47da9e3cc9f278b31cc64453c396fa19545bf4e07a436381c8fb53c196fa073c5bf5375a6ea2562794c95d1e5227248f353bf92a6185c32a91c0a77b1f2c2e587bca77734e46a553b98d823c229d6c8b309564eb44a953b797462eaa9dac13304454ece1588280a76344ec9ca53af979a1b045e750bd99c642f467253ad826610b2765d2331d9645a2792c8c91e494eae4598898a7531c2491453a7898a25529d2c1f503ee3c0a9d1c1e903d63c0a9d0c08924813ebe4ac920d13fe3eba9cfc04123c14e764ae8d4720764ad46a78d5f26dd4e6e48d854312b94db6226936ca7331f0476287b8a72f0a4c1458968a72b182c8e9538d8d664e329c9c5c11e093ff67fe91f6a723076c78f538f856203d29c6c6b912d54e2e66d8ceea71333bc67e538798620b9c619538585624e0e0bf827ca7030bcc9094ee592b21c743e08ee524214dfe9be8fc10f794df64f585cd26ad3ae68df8eb923814dee45388b112d54de689d8898a6ef34f46a78d5ea6eb1ca44629210a6e73d0478353719afa13146bf536fa57a44b481a92891f2e412c7c2536d889625a29b5c29121614da6391870b105a48a29b3c6b71e114d9635b9218a6b74d6c4ae536397562f029b0c65d23854d7e2e091a8a6bb3b142e6926912ad4d6e22584af23cd4d6635b85cd24654d5e7e08f090e3a1f029aac95f03da4d4e28f91aaa6a3125c89e534f8ba246a29a6c28b05463f7a9a5c28b05420a0a8b0d1610976487a9a4c49d00760cf29a3d1d11346473a9a2c8c923694d0e45288a0a633146498c534192a645cc97e91dca0e741cc4ae533f85560a2299ec6370c663c1299dc5971e6d4ce61f383e51e054cde422895f07fa20ec4ae5335828a482a999c33f138a0d0a998c95b0b822434996532f8c6641b2996c95b0e263f5a995c82710523c12994c70b24514c9e36d86390da94c9682889ef24654c564139314a64714bc28c91aea643382470691f2a63f21fc4408f08a63b139498c524592a6072c01c9244a12725548498fd8a637147c98cc52f23594c5e31c88ad11454c563869262a3230fac8c850c192a20a648605313854e0adc4b4531192b6147c03c922aa61f1b540fc86ef12ad4c360ff81fd1e054c2e4a8829900ea47da984c03325f14c1e16e9212a60b0b6c781812907e207f4981c14324154c061fd83f91e054bfe4a984a9026647668ec89a923454bf60e381cb1e0d4bee040922aa5f30b94254833ca5ef0fc497ac5190a194bce155829102ce0a22856d0ad12b9437603a90dca2a718e48a952f192be23e441591aca5df00c40c191f0a5db179c8d452eb8102256a974c83110663c12973c83125cb1c8c91452e38eb21fa2970c7fd079e256a96fc7fd0ff2254424e803b067d4b7665c8cc29faf256c3fc90c69e471ffc79186e71fad4b6e4a891f9131647d296cc07d24354b5e69b8d4ca5ab34dc6a44f559a5a34247aa52d399ce33e2968ccbf19b149d665f8cd2a4fb326c6574f9b98de3212898cc6f191544ce89991309f332f4c5f34f9597a62fb293dd2731779449e5d38bbca2df2e9c5e14f819f022e62795cf2b16e949fe5ad8b74a5033cac5b7528596b62dba941d283250a33a2941d12f25063352897d12f25023302897d12f24fe32c2897d12f22de3272897d12f224e321a897d12f24f63e547cc8c38a25f44bc638527ba4f63e6c93e8bfea4f749e493d8be8a4f349dc93c8bd4a4ef49cc93b8bbea4e749cc93a8ba8a4e73e049398b9a9f033e247c08b849f133cac7c48b709e973c346f38fa91e953cae7c88f2b16b94b3e6f18de11e160124800802aa59b3c34058807703ee01b288ac3870f161e341c09114a0df3c3c419868320dd4b2e40e85a8a593234438d52c7926a233a962c9350cc54b0e49a8606a58324d42ed52bf926a169a81cc9330fb93dde49988bca2570af40485119899e13327c3cf8715d244648958b009f233e1c7c88f7715d541a68349038a50f4a1c81c528ba0d24a2a95ed28725154aee6aa8d64a573354c6b252b79aaa358a95acd531ac54ace6998d42a56334cc6a052af9a023cc2956cce119e94aae66f8cf4a553338467952a799be33ca952ccb719994a8e6488ca6a543324c653529f992232a294ecc9319514a6e7c18c7a9ea72fcc7a9529997ea3d4a94bcbcb17bd4a565e48bdea5272f2c5f0529197422eca89bd13717213dee89b8b8e9f0f3e1c7bd8ac69f0f2b0c56d4fa19b6e) (ReplayFast.packedGroup 6 0x55be9e1945eaadb1d5c7be556ba17e352c69a8d38aad3013407b556792aa05fca9055658be617c484855638c7a20e444b4fcb92b21ca47e551df92a6477c4c091d4aac3042c4a8555f92ba11440a08f28aabb3c143ab87e8aab70ab407d4f5f918a3d7aaacc16f02e63c0aa33d46712a1555e9b68113022e435aaaace651e0d388e1118e230451554e67193e919c955464ab8bb722f2553e5e08bd69f23254456a8f90a6ef44b4a429376aa9b00d4aa5c1cb034555264048958aa8f3cb43ab9228a7433edc9d050c3849e430aaa2c951015a3f42aa1d2391cba479aaa0c28f12a154fe2e991a8a2eb2f345e791750d8625aaa9ec3892a770b6418693eaa0ef061c6f08315006241daa9cc03106793cee08381091e763edaa9bc5ef2a5d3b162498ec4aa6b031406391731f6d45b65ee916d176e2f02a99c285132609f2a98c1f903f646caa97c80d2325438e0f090e2aa5b246c878501fa4da464a83bcf0321aa47c29e8d3d1275e3c22887cd571ab2443c83b546d979a51b45e75121a2421fa2a48d491203d40b61a089c3067d3b2e7659233205a1eeaa5dcfcf29754bae4a887f925d554ae24a90c8a1bf125486f5529815202ac78154ed88a6119c4ae8f07110a53b2a93c3c912d154966778d5f19fa353c7ba9523a90a34f2a90c4bb1ea1547e36e88b52379426e84d87eb0e8e40caa8ec9c32409546e0a38f28aa33257425a9238aa2f257425a91e6aa2b17cc2f88f04aa27256c17195049faf0204a7e8fd6aa2303d44c880f6aa1f40243dc533582f64cd2a86d2e10ff24812a85c8090f71542633e9507923e23ba7aac74b1ea954164ad92031316481aa81c6ef22d14136026904caa034b843f5543da4da50f284fc955213e25644aa80450976423c708903ca9ff010c82e54fd81062542a7bc953093a53da86fd333006e437aa7dc67111fa23baa60d4c112a953e633e891d11dd53de01d91a2a1930c3c86454f585ce3dfaa79c123049e42e2a78c037286553be0958222a9db3c4c78454eb85ca43baa74c7272451539e47d88eea9cb3d7440491218ea24482a71c5f529725352a70c831265147464ab91c9131a4742a6fc95523de260c8a854dd824e536e14c8222a13f013484f54d9879a4d22a6bc12b084d4ca63a09328a9ab254401b83cd23e5534e1e694a4a9a31fa497187572065533e45988a2a99b1b8c8fd803712a143a640490e8a99700dc78354c9a5c21fe491554c78bea4c82a62c5f5297247e2a61c1072395530602094bf856a3d42a5ec8252977246c47754b9820a2542a5bc6db0dbe4772a5ac13b02e2482aa59c2d91e0552c607c8e1b01e952be63f8959193e32848b58c6b1f3552b62f4934ea957257c9cd91aea95324748d954a7a3ee38848fa4fd385ca3f4aa52c2e5092a0cf271ec2231c7a089aa51c2df06895286083810912d1527e091813b241552767348f06a937254c30d88ad237d52663a78f54a09f257c28c904ea29312548a45497889e0b8421254959c4e3884110549392a604cc0198173234540c64af891d2061524639582f512b13e46a028f90a91f0cec4e68342a91b147c9154f55902217bc3f452afa5c249b43f8539d9e2e3c227c9d37116d625544a98b5727823e4c5b98b86a30346049ce536fa3024dba943d181250d49be93792aea4e349c49378f549ee746047b95059a4de4162946d371251944ce9c391329f1b4e1c7c65279a6e23de493c8bec9f174e1c7c5529ba70e4a6a79ed3711e79522e9b88f929e573de49b88f2aa51f4dc4947512f9ef24e1c9b8912f19a549ee9b88f7924f549de9b88f7924ed4a067bc9371250152267bc937124f22f9a7c0d3711ef23e027c4d3711ef23e227c8d3711ef23e427c3d3711ef23e1a939d3711ef249cc5e152919ef64a4295ed181257941a68c09068a51746049455135a30244d2896d18122594ace93892b2a56349c49584f75a4de3dd2798d26f1a063cc2a43d2711a5d52169388d30a9072544082803523f152061568fe2a8ff11d4255889aa8fb17a43f4547b9e0e435c1718428a8f305e40be8f02a8ef3c1c86b82e1085151d64ae947382924722a38c185030e3c0aa37d08b17b551b636386c51e1151ae0248f02a8d3510478e8968a8cf47cc4be921aa8cb12d40a28f50a8c739847835461a3c226b481052ff92a600ec14c92fea8bf325488a8c96a8bb00c48fb545b80624ccaa2ccbcd04ce2f3aa2bc2f50f8151561b980370685514e4ad80810a5a4822a28c95f0cfa247c8d9544f923e51362e687baa8970a3c923544982fe0aac1425447855a02b414154459ef24dc45b58f80a88720ac8d8544186de0dc44b4543f90121fcaa1ec95904a2093c87e943b9f4a0bbc8dd54398102020c86354378e8e50d63fc87eaa86725448fa898923e550c603d8251045550be099942ea183254401d83cd21814f5e29693d6a85f00ec25481a2a85b0aac143542b92b245ec651542996fa4f0432c8952a84f45ec64f541da06a4a24825941ca84b146c0f690b8a84748c44fa9168a84322cc9bc5137897613243a2941b91562282a0fc08112a146168679185203d3dee9b88f7b283e2da4894941b226d507e79e9136a2534f045aa52719a524cdc6955371963604d458e5181a30225749b889549ef33de49389128a83b36f47d0541b9f264a3aa0cc5e90b9e46a2a0bce1b1c32)))) (q (q (ReplayFast.packedGroup 6 0x59e6b3c959f09ce0e244ad88f911ba23f478884f709fe237cb3984ef1c9e39447298e552cc217c4a8a967512a20a3c8be89552cfa59dc0268135084e388c25595ff2cbe59eab3ec9590e9e4054aff92e12bd21fe48775661acf213dc27f89512b3e512c4aa55e992a2040cac7567b9f4a3d1ab2dce192b2559d62178429026a59d2a93c3d32a4d59e6273838912b623f427f88df1ca2394cb2b89592cf2596c2e991a924c225443cf8fa72cf604c44a88959051e57a40268954abd3403c1b68fa51f6e5644af4567b851e088ab2dc38912b6595c4ac84e711f2237447e8f1109ee13fc46f967309de393c7288e531caa596caa092e112a20a3cb3d89592cee04d47a184270852388c72284ab2cbe5982b3dcf052cf604d4b3a90ef020602b4ac7565b8fd61fb43ac8f052cee04d421384ab2cbe596ab3dc4271efe12acb085679901a17543f687912b7d59deb2e91d2aceb12ac20884952cbe58448f48f052cd3188c8e955418e8a50d2b39d6732a8218e4b348952aa832544aa080ad248e2552b39d59f2ce217c44a8944b12a959c689d8f7d12a625541469246acdf17c47be566d8cd65022b2ad65512b959ae3c888eeacd319f47be85d302664984111829912a1599e3a79014accb17b4b0e5663817a02ec1a1566192aa3e940268f46acbf581c235889eacbb3ccc311895512ba130c91c565ba4da394472991b9009a2552b2cc9590fd249b48dc9607098612ec4ae8835112d595e3a78f5cacab130c7f956539d32567ca8a82ad1fcd59464aa82ab02fe3fe2b27c95f1056585ab26c6b92469592e5fc960317ed4a3e9478b6b16e553b66ab94ed1ab1581eb0393a712b223144ae564993660882a86c7f925c25434730922aac8f254c36d949aac8b125416d833cac875244178921e9fe7257429e8ff2a6a7257c7d49352a7fb05dc9fe564192a20f3401d9164a0ff41fc4af563f8bce17ac782563d839a07244b4563b9e0e430c03f96399c42560cac89240ac6f22844f98896ac6b380470691e0ac673cd497b920aac63336c6a78cef2baa548ab17cb5724fe254c5c38b8927822da4942562d9a8a21c46a35067a0ce0a02b15c925236958a63849228ac4f567c3f4533f83c24cfab12c28f21aa09fab11cf4f1ea158860408222ac3f3f0478487210f81587640687e8ac372f341318bceac331d5c3ac902aac2f23e495956159c7a3c1a9bcc8ad26f14a4e4819222a52f4a5c9498bcd179e2f145dc89bf176d584e97b8519248558463ac8898ac1f0a3cb06c1ed05114ace4af91ad13f646c2a16c17f28593e362f385eb1e5952160959256a87b2024a1e5155a2aa2572937d26f29093cc67989484a5633cc49584f9d9f3a3e3279ecf3d17154a3e9478b8ca90b52149594f83a90a34fa7c5cf8b270e3e0c63e560b9f1631e2b04cf8b18ed3dd667f8f74ac0f13244aa5605925a150c4ab5603853a2542987c6730c721b6c98753eb9bd24faaabace9b2ae958064af81ef29514fbe24a93eeab733a6cadc4f5f9ebe257297dc95b0a5a4beaa7ac70d29e952ae29e94aaa96b0484a5a5475923e255c48d939b28e9510ea21895ea85f0a64a1753fd81564ff2a32c17b28c94da63a19368abff125425484ab12a618e488852ed8cde170497652ef862a4bba8afc95d0a7a457a7a5cde11e95568674e95a0a7f7011c9fd553d87f254f29cec78b220e1e349ce54ed88d253b299ac3f726695186a308954abfb19a42de85c923513c9640a8f24a79b0f2c9e655fb92ba3964733843eabf319b4308863323a53db61738f6c9edf0b9c7b75429a8522dfa93fd28d24fd57de79f86ef1fbd57d64a881031fa14b6696c8950abe7022407d557f8e8a579cabf55f19e1e3c0aad2c6692b4957be1d08e292a89508ea118956abdb1d643ab8f04abd7246c8d855e981fa265407b5569856255a2af3c4a5094225a2af2c8fd235d578e48f91aeabc30fd41fb8f02abbf19c48d655dd816e47f2aedc95f0ab646aaaecd0d32425575e47c895eabab33f47ba55d38a8646c27f8c95f10863fc276dcf051db61f02ae8d337106a46aaae7c5d11fb9573602591f0ab97254401891f2ab93257c3ac8f2d23654fae98093eaab8f4bdc9c055c3ab86257a983d3071e05571641588f92361570e47e95c18cd64fe2adfc91f0f7956f630a91d2ab7720d44af55b99d2e1c9caba55b7921646f2ad3c9292b4e2572adacf2d2b5956ce214842f026a12ac8df55b183da56baad6c8fd2b5956be1478226ab5b19aca8355abab423c12ad4d1f3132647ea97bc3ef07e23c0a97ad2f525ee0fbc78155a7925a247c92183e312bd56962e0953eab47011c83855a19d323a5433393feab3f02bc4a8559d81f6260c07e559ba4de4ac2acccc6b18e54fee055816927f5565e85f895caaf755ec8bb895aab2b20343f6559381f6261407f55919c323874113558f92a201ec8a1558d9046231498b505999d6521ea438cfb20b14d1e6fa8ded12ae430c0449346ab172df48508b7eab132df40ef8b7eab0f013482a5585a68e255aac1ce251c56089a710ce211c4e089aac0c6ef0da955fe3ad874f068a51044ac519b96fa2dfc9e1919aaafb19ec33c8f04a74337d46f98ded21864e82abdcce307823392abcc74f10221fa2abbc90723794e2666d93891ee955d687c95738e1a48a2ab8cc95139e325a969d2d324e1) (q (ReplayFast.packedGroup 6 0x5d5e9cd853d236146065e6970b179d4a0e4948f5ea6e33c547844f798282478a9c3c893235948864ae92211e0949c63c58f08a5ab25746a28d4b25a94a26944904aac97143c2898968ae0b14c447c8426adbb32acb6e97052c9649c49c38f7926e24a0c67c5445ae0a5b74a225711ae2246029b7d71126dd49f6655927ca4f35b74b829278a54b32ac952505b9956416a795d6dd1e5544be65596dd2e0a592c897527badba5c1493d5277adba5c1493b5281adba4a02a44d6dd2e0a52227c0d6dd2e0a3e027c4d6dd1f113e1eb6e8f86a11b5c148465273ae0a5b749395291ae0a4a427bdd7051ef62e845da5035ae2240d2825d71120955d566558cb2aea75c145cf5751ae0a2e72ba7ccab19695d36298851b23595d2e7be88a2ae9304cc28d8430a44342443119220ae8f1ca4913523b92be48ec4dc91aaa6cf1ad49b357458266146c21357438272482aa0ed71125165072ba0d337106a4fdc4ae573fa1162edab9ecbd91746449ab9dc8ad0c722262b9cc8f90102256a9d3d3a7096a225ab9bd7052dba4a0484691291f015cd640396929f2b3e547ce572792a600ecb935733906a467ab98c683108646cab97c4ab11315cb686c8f50ae57272c19d57299e0e3e941698342ae4f254c09491a38952468ab92c12b2d455c8e455882b11315c86734971f9c8a3c1ab8ec6ef2e3719949934e019c02383483a57199c52383caaa571789520ceab8ac1332d455c4e63f957119015c46b88895d1b4a24ac6d357119b4a58146d3516d978e45b2b87cf332c0a21c4794504da09a256298cc51912be14c498c8a13235d5c3635d825912ad5c2e13382631e0d5c260b68954ae0f04a49815705972607bc5ca546f92ae2ee45e2946eae0710bc4d0842aae03430c8c156ff9c1a3c1ab5fcd5b19ae352c67596beadfb33bc9bb56fbaa46353ab7cc74b0ea23c12a9cc3cd2a715bde1e696eeadeb0b947bf56f39f3244caa95cf07006e54aab78c2e50a3210bab77c037068d5bb65e68257179d5bae5d1908b1756553ab74c95100fa0f34a3356e7855a05d414880ad0ab60a22a18c133053250c2b72d6dd15ca50147c456e3a4523c12b70c12b24cd5b7e86191009f233e44b6ecabf2b3e2b02b4dcbad17825a6ab6dc7f924915b66b048c8ca6ef57549bb56d78e861d2478256d58cda19bc78256d39f4a097ca2056d192b61fe484156cf82fe4cfab66c63d23a55b2e1709145134210bab64cf0705c63feab57c951020a5abab63cc95220e325ab62cf9d17ae2faab61cc95273a325ab60ce411e0d5afea438d38ad7b5004abc56b7ad6e46cab5dc951286647e49709438ad7304a42134e25a45638949014f9dac963e72899d64b22653e7eb258f9ea533592c94c4f53ac963d4ab5bc9f723615ad6970874f24915ace28885152c795ac62ad9448ad5f254401a92daad5b05242244fef9fde257ab55c04d271d5aa641795bcad4f04c4228842ca76f2f6c8b69179276d5a964179152ad4714b411156a1a5c21faa9c1c9290ba61ee2a24d44913264e0ab4fcb7d0cba2dfab4ecc950f1a325ab4dd08b17ad5a6628b921cad2f1fe439e87f09d871f2c76187bca5ab356c6ae90bf1a6a4b529f1d4012a5d53b66ab8d59110e53b2797cc95192e3cbc9f1569591f252f2916d22d13ce4702831c7f920c54d5e9de9356ad271b64370896aad23096c8e4568f9caa3d0ab46ce951d2617cca72568b9e323c22b44ce212b1d5a1e4ab82ad239e38dc89156859f82587c2e68fdca4c33dfc24a90239c7e10bab41c5cd12ad59e6a8a9192a74301ec9d05413a8262572b40c28d1c4540fe4ac8fa5207d59f68049234aa3325740a49518a0c720248314e5584a609344b44e4f89ce13fc27b838912b6393c7288e531caa3c44b3e89572d021d3c7ae90152b3e4b843fc89512cf25a0c4aa96532706491c811889b112e12ac41a882b24c20cf48778ff3018a02240db9060ad0713dc4ab874f1eba2544b3c90150ff24b84a8a89551086255c27784e709fe594c45184ab067a00ec4a99317268e43bab29d607118a3fcab3cd59f12aa59bc85dc181204559ee78b8fa4ad032544b40967b106a59f427784ff09ee393c7288e531e2242ec4aa8957056a2564b3c9653268e43147be8fa52ce24574255965ea1cf0224ac950bb92a25a04b3d88352cfa13bc27f84f71c9e3944729895512b2255c15a804d2cf24d1c86290bb1f4a3e9cb38915d207e4b84b0384ab068641048735679815a59e285dc957056a25640269347218a42eab40c9510e8a0e244ad87f90fe249b4a1a967b106a25647288e531e22255402691b92c0e12ecb1b895326d659feab19514acf759f47288e5512ae2564b2a8954a4c35994406884311c2238c79694010ba252b43f687930f7959963ac9664acb31d143fc9248ace7255c127814123a159c64ac91bb130a3d1ab3cc2ad1fcd59d633a86771e0959f6b3e967509ce13fc27b838912b63c44b3c96712b4a59cab3cc38912b659d4b3c891f09fe13bc2738e511caa59643ac961911de502479685d324c256944aa895112ba42b4147844f22fa3edc8a15659acea595c4ac8e511ca659644aa567792b2130c02691b8acfb02b44a85659809a5962b3ac4ff09ee567cb3a85f312a2512c4aa56759e22247cb3c84f709fe567c81588ef108654544a8944b12a959864a8828f2bd1) (ReplayFast.packedGroup 6 0x257448d97469f2f3e5c7c25871b0ca336ac37d5512f4161b64ff944cb0d717142e69218aeb720b4bad57f98522059cbfc58699f0e4a12c33cc8d30cb328cba95863999e49d2c30c08b23f93b9e4408ee6b00b6014661585f8a3e0204113585d905e19e4307861d2d99616ebe497552d3a3e6ca3696f2b0b333ac6a794871f055a5e4049696b0af50e411158558086476abeecba3175645bcbee585399ba33bac28cf0f2a2952265d192772de65cfca44584f83fe3ef29a2c927268961360449510a54b20342f787ec9f171f2c3df57c19caa0e0cbe056d3ada60974a2052e58c7a4b947be4fbd92ae0ad47de541d923e3b7a7d6d53d1f5a3c0a95dcf831a9e40ec6af92bb2839541eb0c9506ac6737ac6f39632ac531d04b1455479d2e3a6caa35781907219b4bc0548587ce07a4a4250779bca378c83b5299a5323e2a7a9cf531f154a6e94c929a9f1f3d4c94d5035a06a3e3a7cbd0351f2d5d3eba792a4b0975d3c6645753ae9e331a79ecf3d2ea54a3e94797529f3f2fc47cf575197125d42ad9d7fd2b65610ec21895eac27584c4af5849ac06034abc2c8c52f095cc6b98895eadcf07e4b73584790122564936804d211d55d674b9574a7d737949f5531da66e4c72b83c3f12e0d5e264149788aefb02acbbe565f8956597aa5ac3f729695196a328954b08b19e44148623265d3d9e86c8f669ee352447b85803b0065cf2b90ce2b2e415a6eb4d973cb087147c7d49242b08300d4899c105039601048ed4f999f3244cab7eccdb2df960fe23084631f6d60f672e8fb6a87f1fe4a1f5783a9425e0c4b454ff820a53fac1dc08b1e05540e3119502b07307ccc1bc075044560d603a925aaa07255c2ea9502b06733bc6678cdab0630bac909582f9f6e03e2941c95d0c464a0a9afc5d326bd5e7e043979ea2170ad4885582d82d205947815489a91244caadcd5b91ef95ecebd98d56b0571d3c44b582992ae079c10a91c8b04f199436a5825a24638748e4582397ae3e52c01d8032d355f06be090c2b043333c66b581fa0123f727ced0332d2954966679524a4f349e47ce581da9623e92c0dc80926e960664ac8fa51e0e0bac807581792aa4bfc4a85815901a5de2ae8c5191f5257429dac51b276948ee97b923aae8b4bdcba25813a11a45ba866c7fd079a4332bb3cea32ecd3e6693d908b1f3160463fc87450fe1603e40694010fd946268969188b01b01d497b51d78eae56e2bedd7db2f9947568ea897d23ad3e4e7c99750ac5f58bcba8575599425d52bedc8ab0c7a18fcb6b97dab017257c79695deae23548cb88504ba6da412ac04d33707c6577ab93c953052205bcb9358078be257b2c02cc732fc1600ebfa8bd6b0030f3465c504bac965ff28c4d0691ee640d48c48f8f20963e82bffcfa522b95ff6217899d08515fee3fa88050fe15fe61588288a75318f47be96d727515fde848918aafeb45e45dc57e9afd244cabf9c0392e2d5fc64ae887f0e3e489ab83c1652e0d5fbe15a80f4afdb00cc1a057eb9f06353a7b4d0d91ed15fa6bd78f98af13199cbc457e78856276421257e598d62564640917b2ee149c664a8c972d3a49c281cd0390e615f8eb558954a95f2d5c4a997bf92aa2dac9e097beaae35d54ab894aeafc33224be457dfaa2a5502beed73d21162f5abedd0f911415f663fc87450fd5468e4a9803b23455f5e08a9556afab12acb81513f92ae0a9c89f57d397de3e7aba4c3e321ae5d22be8cf7d21f2227abe7cb872ea15f3644d8a0d112d528e1b694a2ac2f257c4159616ad331544b4c57cb89525d22bdcc5c12f715f2664f9754af8f257c47e867723595f1603d8fa4af87540419e57c186fa3952bdfd28521195ef60f881f31e055eee15391caaf7319a4a0c5481815a5202bdbc36d23d95e3e39f978eaf6b26cc8e657b3af2235628ffc6211102186435a91feaa4b4ad466d9524af6342345d650c7909e213486357afa11a449ab99d73312bd5eb67b997aba312412a93ecf9b2d8649f2bd4cc7519115e9e64f97551985509ea139754a08f411c47751df92a60a340b391dea6df460478c93d0ae7b2eb4b9e5525aa4a4dbaa49c953051a524abced5231b265e72b9ecbb72aa22f04b9e57a599ae4162bd1c8f911dd5e865f58f9caf3f01c48fe579d9a9e357ca0ed12d28395e6e4af8835123a58648815057a66e20d482b541b9046506a9e3d3c72ea95e661a2898106855e5e28d813309524bdc2135795a66e208cbc9c4a92e895e4623384691e0d5e3e41188c528355e36a8a9656af17083c1098426af13188cade5787808e02ac9775785906a533e31c94ceaf070aa407c57818c1a187cb66570783fa5c1abbfd2bf0b3d59b647e966caefb00c4967577b90121d3c3f851a7815a0a3c8d354d78a36535abbcc7f90e8a1fcabbbc90b120a25aabbacf0525db17449765773906a246ca7d57719f3649f2bb7c70929d15db67569090aed71b9c8de57698cce19a478257679d3e3f042e5905eaecb25448ae91431cce3edaaefc95f11fa577abb1c74511455c365e6970d179d5d860448f06ac0307b40f0960112ad533e39f94cea6af205c9ab575f9f6640243dc544d8f965132baec91312d54f1e640895918d645ec9e35283a5062572972d0db0e1a20b4972575b8e1a4b9289ad1352839509e640895918ea3224a1351b5903646d2bacc70d25cd))) (q (ReplayFast.packedGroup 6 0x564a71cce39085238ec71981c4a047408c2134ec58262109c21484631d8965aecb58f02b2c7658c8264e399c8638e40e2596d9f9e59a273dc4111cf642e2cb5d7bd2a525e7acb4d3bf1fb1659e41f91d2b2cb423ccb1ce59237165861778448b2bf52443b991b8b1ef3cfcc7b57c582625f128f8c0ab23e165764a8994b2a21638609e98e0b04f1bbcc13595b8bde5c72cacc95f235a46c40f79474b2af3ec489159558ee21ee2ca9c2f124a9654682d92a6ad2b19f4b4a594f891e65361b8915cb293255c0f385353291652e93687e8b293094c8e758f386da0dccc795947af7a4d4aca2d5e312ae25744af951924aa5d5c8d7868525d1650e0b592fd038965069fe8f02b27f4f0cb4f8f08b27b1b6c30d91c0b27706948e556d38a6242e2c79d8f32da564e6a4890ceb26f1ba48a35197856a465ac9ac65929bd61de4139876b2670cdc19c9164a1471f24851544d92525132c98c79b0f7564be1778f06b25b52448f4592b8c4657e2c94d44121d60d12ba0c30f2e81649e4af86711fdd64964af867111fa4f42b1cd0c32c723c1aa2bc91b22055b860f196e0b23f4db48f25595923e427415a8956abc7257c33e95e2b247430c08b8e54aa2f25740a49516ae835d044a85921b16e3c0c0258ff8b1b3075478359199cc664627ddc2b51f755d06ba098d912be648448d95e505c20b6cc91933707da101420491b1220607bcc5a90b921860114aca97872a523edcc8f8f02b2476364c90974105b60b844af891b2bca648cb70945731b264842f7880d3239515e02682b52f0e54a4781808b20c204147db90c3316a3fb433e926ab23f022c8305595897607bc85c90c3008a62d41288fa531aa246c84287910bde5652c8ec95f29a243eac91c1ef21f5587e9e1969f2c3d646e022908eb24325741f0974132420ad402698d912be257425d991b0ce223f4aef95e529564954c60984d308e648c2f985f11e59648e9c387e8b23712ecba0991532425e1c15a804d31b2257c4ae814905b643ccb7095291e06022c8308fb7049e62d4a3a91010a6219f48d75921b1b217bc40687e932422714170895d07c263644af85ef101a1fb497087e932365d040a4992312ba0f840a4841b11f26474a8b81ef2955648ec91895d07c2052425d85310f225a9ca95807b04a2647cc6395172c0a515ac91d92312ba257c4499756b2476304794952b082a01ec128991eb243257c33888fd270d647e20c828f044164762108423316a42e4128952ab23712ec19398473021428e3e28fc10b32428ac8cce5723d557964af86712bc9645e0e88968aa5b54b44af59159cc6395cc635913918625aaae2d5c512bd643e4b48e55052a089ac84ce3f0441631e4ae814923c95d064a8974104f6631cc6c895724da257c48f867d236664244208843321d631ec6c895f12ae247c33e91af11f22714c86804d0a6246cc99b84bb106a2574b5382b1318d644687d895cb21f54543f45741b1b2257c4ab891f0cfa46cc4e2817f2e8164364af8957123e19f48d785ef101a1754adf879132121fcac85c0c71c7964264499450b20f049409b9632b20b40ec6ad590390225be43f459019e0e3e94022836ab1ff0ad47fc55a58be25692c7ed6f91eb963ee40685ef23254f564ae8d4720764f52c5bc183316d63e671c8e4329bd63de7998f50b1eb474c9978135085963ce13282611e0d63c63299146b1df52844b482a92b2563b64ab82b531a563ae0e98f1eb1d34f3cc73d1292f9d61361a4984d1f49639609f9516b1c704fcc70c1d528c1637e09f81c4a147428c87b5231a46248d44fc8956b1bb07cc92f58db8be617c499558d9b1622542b1cc07b2c71635e2e887b8ab1b1d3cac6587bb0f65be2c6ad4910e523d1ac69c9570a7a052489156ad8a7a5ab2a39c9570a7a51cac68ce571cbe433aaa7cbab2a9e5e82c67c49d22794f3e93f93cf2ea163367e794e8b05f445cc1758c7b18e60bac58c55b015a62c2c65c1312172391421658c9a9221ee2c63ce571cbe0daa873c10321cd6306c60895cb18b395c72f91c6b1873d0cb3458c1827e114479458b5849e62d29cac61f272962fe72b8e5f2ce162f64a895291e06497c7098e3d31773edc8a158b9900e452ac5bc17b1e0562d609890b8b1670a5411558b182fe0ac4b0758af83a2075c783574b8e7e22ac411974aa7a346bc50991acabe7040caf9569da95e5a6a94fcc7f12b24a8c94f8c95192e5a74646878b2c124f44c56cbd71f3d5fde7be97f6b1574cdc44b5859a25a330c6af8cd730b1540e4ab89292a05619eb049866aeff5dfc7b458a996d649eac53c6c324454c969928956b14b560c78358a3836203e2c50c95115aa5b92c4fcca32e9d626ea44927b313562768b58c6ab13745e4b7954f792a60a64a7b589980de450a85ece9f217961c6c388ceeafdb0c44bf658978a3607b48d558958baa1ef2bf0c959190245ecbf05625a74658927d0d3d11e26460281ad0351f41624e3a2889ab12304147fd588f8f7a27fc3dd588d8bde6052c45d0d922c1622679a97f8b10f4024a8857f59f2a5fd493c58859f3e4a627bacceb1ee95fe605697f8b107582c646588187923952c3fc1ff24b561f6191831d22c961ee78690d2a0a327ac828532ba6564ca478258798be617c4a8a932b30ef1c34a745875a0ba255ac39d59f2bd13e1630791d2ae8f) (q (ReplayFast.packedGroup 6 0x3c1c1708ffab3bf113cb6559dd806e476acedc951006e04148fa5803b0065f72cecd9892f416416404907ca5ab5eac96a92d7320a3dcace3d0091f6a1a5434b95849da33d047a18ed1338e5c2a81bc809206d63964ae8f0721ae6392a87d50f01fd675e6769486b3ab580ca0f8222b323664478359d3a1ae2572ce8c957056a51d2ce7c95105b20b7ca948f071f6e5352a73c67129cd6736b38908f0086012478382eb1e05672e15a90e6b3930b9493059c79e264262ce2c80d1fc1670e4a883cd00624592ce0c2dd084d66fe20c9390af83093c12897c106fe0e1478359bd9e0e3e941779670b37762fca828e651cb659c2cdcc2992c4166de4aa92fd1e0e04fca6f59b582920ad412559b3a1b2487a931c5f30be23f3c9318f04b36301f4a335941a3426502b5cc4972d7166be24b8ffab35b389487759ab91f652f28c4c95502d612ec84d5483ab3e254414c8e3d29063c1a96acd451a76352c96a8d6123116436c86895eb353255425d804d232d669eb0186db2c82254acd2c9592c0e3d3c8dc99a39396471a9e5c3d127956686808999f94222262ccec07f2b060ec2ccdd5ed249142be14890aeb3333c0c8009997a8f25732a8ec95b2a3a481ac74d28d12aa2dac5b998e8b32b2eaca378bc7276d664e4ac88090e9e1ca490f599183aa2552cc7c951272e4b6acc6c2e50761662e86b8f799e0e430c7bc59899f224a345b997cf175a49ccc019278b30f25548a8954325f966164568898b307257c28d83e323555fd680487bca72718549c9569dad3a3e7a93bd2772fe966067cf91a72e795fbe04597eea3ab47544a958a38366628acbfc07529b565f6572940525015bbe6f08fa900f247f2c4ac80d31294f4e5be8b7f12aa4f4cc6c5955a01217fc07a54a992be19f4a544f558cfa46cacbdc04d0562407c07c543592be246c8d9593183d6512a9e8c1ef289564760ee90f6a137072c0229092a33325643948817243d621e4ae933921594f2e25393caa0e7236c46e9072b28b435c9b680410552043c07c56d392be156c9aa5417851e0784a23551992a2020414c9640a0c73d843f893878e965452b9fcad512a22b94a029488a577351c95d895caaef1fecabb52799f224a345b997cf250a4234bee8ba324ee49e4b9f8f94aebf524491c5971861e65c2c13c5ef304d5d067338e5d238d643629e9002b2e365c4c869741266e577aba0d971321a6494cb8895f321a23f4338974109762574baf817f270e5d7c4ae9971321a12ec4a89063321a5d7cb8e895d32e26434af2960502fe12ec4ab82ab029254647fc82f1008a012c9d29154a0c70134158901f2bca5814c6080ad20c54e1e24a848b04f646bc13893872c0a1fac3f498c112a24b84936915d1f4a505cb0e96aaa0c72574a5880f9020a3edcc1dd0d72b2b0bbc8f4575f92a2567c4ae990d32e2257c25d975f12ae0524af2939b24aa6304aa182f12b2a65c44af990d1f1a577aacac04d1f6e418404598b72b295d7ecb8895f321a23f4af1590db2e25d0425d990d009a5d7c158983b266e0fac1f083ed13ae25744a8919f12ae257ca94906321ce246c8ae8fa5220646c4098824f03de5b4ac1dc951307665c44af990d2ebe0ac402697410976418c24a915d328a20241a798872331651625d9971321a0134baf82b1307665148319741092a4574a969703213665c4baf983b24da647284dd1b9309a04f472191e0a0c7257c48d94370ff2407c831909b237254449e8945729224024c9891a8b0775d7cc1d874f1eb960ee4a8895d328a5b84c8682b1009a5d0425d983b2ebe1d14a1a583b892a5e1c8ae983b2ebe65c44af84bb24da652c1a4925532f560ee8dc951105e260eaca2d97112be255cca28835233d6516ca2849512ae65c44af990d2ebe0ac402697411eaa3d849708951068a0d3ca889009123e3d7440499549eab25444ae997112be255c33e990d2ebe0ac4ba095e3123e49ac47c91631eaa49b4cbd994ab28b5d7cbec4f55809a12ec0569962a2c704c42288428aebf6434cb8895f2e82567c2f885f312a25d7c99b83e113ae25748cf8957056a439ca2b891b03de40cc8d887270a6258a4c5a97feaebf25442f985f12b3e6434cb8895f2e821254baf82b521ce458c2f985f112be5a5c7aa89512b3e0ad4873804d092a12ec4ae99452e061144b7799630e8a4aba8b1d15d06e60db47d290c302625c14cac8fcf25d2458c4ae575fb2e2255c2f9895f0be23cb4a284f559f9e515c81987272c5165162f985f112be23e49749977328a40cca489628b2ef257c47c9976a2c7435cb8154cf9e5a533a8fcc07523f164362f79971101a64341f0991d12b964362f79971101a6474c86997131f65d044a885ef12be203424a915d2c3a12ec1a4925532f56436cb898fb2e8225442f7895f101a12548ae961d09762574c86834b24aa65eac86d8fb092a25448ae836d06e6643486185ef12be20343f691630062587425d82ab1eaa524417893dd21e651d4baf4f55a37249547aa968d0ee242148198791235d65ee4af94d11126440a708ce1123c150fe39e943ea017148c8055979b16a58e2c63c95d04a2430c86b82ef318d536e09994daaddf11447d296ef21ad65de97491aca8af257c7e79456b2c703e4cb18fb6b2eb04ac85c597382563c0acb8d8b112a165be22e8461294141367db8f07010e) (ReplayFast.packedGroup 6 0x3cb44af5a0fb41e567c0ba9a8b05625832d45da8b12ae257ca28884310825452d07c5f30be2156c4af9a8b12ae3cb4a28598b9e664142d45c1e13516257415586d12b3e05d44a8998b341e125c1f099150da26a2cd47827112a250c42f985f1351a257c7969926a86305d4a18591592b642d44a8895d096a64541e699b0b41f17cc2f89a8d0da265dcd07895ab51f567c9798950b317072c0208105006a40648ed543192ba0f8424b84b5286204ccaa6991525fa662ad46d59f0ab64bcc4a85a8bb516156cacf81750562583289ed1a1227948de4ab86232cd21a3491b5a8b8da217c44af85f31f9e50d2d44c1c7025e068a84dd7092c0e426ad43c2e3350b3d049045a83a42a53f48fb5a8192a20a3c90d5a7f92ba14f41f1955ea87750ec7835a7d89561254ccf574792ba2314ba35a7bb2e2633c4a954e5a8ea1ee28c5d18b1d2a3a4ca725a79906a4e1646288969d634644a7557b5af6a448ad36c1ef34d9462e8c587511e16567c2f98ead1d62599c9709384a2c3246caf589f7236569d6be4985b0f163252d38c28f27460a1a9c2c9510e52202441a88c53326225c4518783061e0dd424f833f22ba00dcd0882e505c20b6c4ad93a334ce255cb3696611e0e4e14d3884830a62632a9c2d38512a969ce1e68fd2a3172314404918b34e6255cb4689510ea21ca448d8e931d2a69d4a7287f11d5a3aac3c1921f0f0e1d8c8b0817f12a945864aa82b122c2013488b9a770f7202b48559a791fbe43ead3cd60305223b3ad3bc1ef051e69a2d3ac8091d624b8a8c5c83525c623148c55a7390122314d3989512d1a699ad39c83525c6462e758918ab4e3156caf55863a90e618c6765a6f9daa43dad36c4fd236569ae7b587b8b4d3567c3688286b4cf505c4d79480b0db17343e5891f30da56fa889c95f1056444abd1c91f2f455d6e3a6975aaf4720acbd15a6587c65ff2d31c7e90fe2567c97099b0affb3c1c86b97fcb4c33ccc0a49168b4bf254c99e91beac1b0a34b065a5d9e5a4eaad2dd97112a566be15a804d03894e6e29e939ab36325447db99b11e0d64566fa895d02926454aa1853d29564e6c29899aea6130c5498453d785324f5ad2cc953025e071c8ea5a5782d64fda8b1d6a7138a458ab02d605125625729d7d08b275e255a932c51b03da4992935c51b24d6257a81bd009206d3cf679e8b7d251e522c5ab8b5513622dfad2ac95102161812c83c95b0f9a0f0acc4c4ab11753d964a8803d1ec964a61879928a147428c4a959cdb39a2562c7ac63331e955ceab69572a7374e6c4af5277a4ee49e2c90d92112a961361a5984ca7633a649d859ed81ba67b27c0cf813311665e6f29996b2db3a54cb659d99f026762c66ce9b3199659e3419966b1ff63fc4aa509ba1362552b77c1f32ddd67a641399e8b34b2314cd259d58db6675273dc40d1cf5653e187994ea32f465c4aa58e1b1c225526f1cde3320d633e18798ceac67378cb195a53ac0e132a91ed6071199414e4af905324796946476895eb0ff0e2cc3f5a038eb6680a92cc30d24b14f2e14f93caa0a3255c8289236b2ab3cfccaa56e187da5b82cafd26d32bd60d60f29834a7fb0c6c9fe5373a6e6338aaf5d5eb12bd693e6f88ded27a569366fb8df327a555ceab98f7ca087204c4619042a68722fc9a150bb8c8242eab88cd352e21692e01e91f6ae972314ba55047a29e411ad24d1bb1c0a46e28ecd1d912a53c9e24a8f26afaf5f5c4ad5a4785ce50e27aacf5512bd4f6e49493dab48b3c5c8d25a43ac0e227a9cdd39b2956690650791b2ad83454470196c0a01f25648078987237568fe48d87c0b47b68f43ad98ceb47b1d3c4ac51359ab6364489a5a3b92ba47a44d391e4a677156c1f49350ac7f3df478296d72c7e4cead1cce550a4a3d0ad1bc65d21ed68d67158e1f23995ff617197fca6e73394abd9372b467256c17292fab463560c8725a2f80fa435cb8157d785b248aa88ec95505624472aabd5572fae044486b59ed820603ac07780ed01ca67b2d16c10325b14ec630e93b0b23b072cc8e5a2b893a40b2d14c2dd0851472e154810d239544fe4ab81e7227d689e0f38e55045167f6cfe895cb44b0db41a1833b0eb60c44255999f33fd688e7158e1f0495688646288232c6d687e01b833ab43b20d4cfc4e03a2a2380c7a85a1b8bde20443f45a19918a5594c15599fb33e226ad0bd8f7342b26a48f05a139e663d42d04da0912bd6846456803b12a5683eacf90c0b3472564261804d334659dad06c82b2e753d367ae8f4cadbf5b7c4ab5a0b92be6826af18a0f28a1681e47c91acabb35764781587f80ee61fad02c80912361ca49cc5a03a9221dc48dc5a01a0123eca92cc2f124b167fe4ae930133fb0bbcb2a59fb92ae4e343329324a75718e49d559f9918a1d3cb1b51b78a62147c8db59f792b249b48678987201d4c0e0f0817902564c0ac63c95d09864ce4c6359f58c72254acf9c0ff01f24024936891f0f715886147851f03da5882cf8cce519c61b9437399eab3df07b428f8e3cb3db445c7ec924b1e0d64e6c9c87bab3d71f3c3e9896aaa37257429e951aafe70dccbf959e98e1653a2a0cc681283156567db8f3b2b29659e3199966b17f2564c5f836d22b9679e4ac84b305e246e2b6ed12f25a65b74cf2d177197560ee4ae983b1e0d678e4ab90c31e0e42e471991d0b3c3))))) (q (q (q (ReplayFast.packedGroup 6 0xb6cbcb510d90464432d5edabd23896e361dc83b32c796e2e9478f91251948363af87672419622e4aa902131164542a2ec95101020f34147945cb7130c3c0bf9ae6b70f013481e5b8582d637dc6f98def096a66dadc1c91f205646cad2fc9531d2e3a4c45b859734bd6e064aa895712ba12d4da9556195f6558457c5b7f85ca12541f090231ff63e94b7b5b7d917e22944515b7b8d7e09544ab556792aa0134ab3518f855a12cc1eb8541231d6de6b0384b52f9961869d29860b6ef68547a85b75886a448adb9c3f336416dc6640895922f64a8adb7c2e11e0d6db6b0388c51e9e424c8dc8955211e396497e5aedacbe6bb2db5c3cd3615497e9d1925eb09301d4c245957ac0a247ccab5b699e063c3403a8f2d2e9a536adb3c167200d6d9641a9600b6c76654be94f7392aa059c7b95b61ac0a13ac8d950ffa1fe2774801552182d65482dafc95720a21bc4c9b5b5da71a6a0c9a25b5b902251f2b1dcded1bea58eadaccf7312a96d5e99b960509da6942daac7272dc56916d229372b6a725544ae915f1fe63974b6059ebb3d6338aa85c7292a156d4641294e6b69f2574177844f34754a869579466a623256c1c59310a53b4a74950971319196d3602684bb23716d2e7c89284b6930524d8651d5881e10648ea5b4792b601f41da83c7240152fe4aa8149297d3bce5b997ce9def3bdc7758ef312d56d161899212a31b2094a1a58c38a5a62d2d41c6f12719420e4ad90830ffa6a0a8fec07723f93fd67fa98c29cbf5c647db8e5f241169966fa8df71be21464d325173a3ea45cc8c65b43869e0cfada0c91b11dd402e15082af12d13a2e7458e5520156cfe0f0828f05056cf636687e8b67754547ae5b398e9e57b44ac8f0f2a7a3c0ad9bc8090e461ee2a0ac30f28296b168989ac4b66b2f145ed585ba1f26612d59c4c335655cae455972ab58b6b14c2d5b3392be07e4d905b31865a31aad97c6e90da94dc6b4f9370a8db1b3c342868328d96cb616c9348b6574b843f65af9ae766114af6541b8e8a506a814c8ad20515d8e4559762a90f1d6c18797cc9f2b3e54a155ad38dae6b4a912d22512b93dce09e81c735595eae0568950a55b0ecc16f9208ae576844255972aad83255c0a48e0328e6634c70e96c0a2c345844af542b9902582c646929d2856416cba98cdb255a566c95a8cef2baa548c6a78d5f225a41a47cb97ab1ee6356c6a58d39290e33acd7c8cd6b65312ac24e889eb64f25641789676b61b6c344aa4eb79d6e4842d92c5d5101a3b829edc80d27b54896310895d1102208c9125b2392aa01344aa8145361b130c7a8572bae566c32d90c95f0a7a414a8dbc2f12ce16b86788891b20663e74d70895b236e58ecd8fc2d530613e1630f8f84b63b073c32a8952ae5f4cdc236972eb63725647d284c3323650ead8ccfa505de3d1aab4d5911c4255a28efcdf71be6254c09692fd23bd6c5eb038e02b62b38247835b138a76131c89c5b11a2560e4ad87d2bf1ecd6afe1b69abeb61b12acd08833cb617256c040851f2fad3cbe4ac8c811e5e4a8ad84c95f0d0650d2d83c95f0d0a43ead82d0d92c0e3d42d81c8972c0e3d42d7ccc7335f16c0630d864eb5ff0b7cd125afd8e8a22acccf5afba4f6422c7ca57898c7a5e22af8c74f2bda6064af851b592461bcc46191b4a203488c3649100b427684cade5431a862257ab11d6072c456be6bf08cc29fdb093c7f659ebb3d63392d7bc36d06e658ead7ac4070816088aa36d0db34f160ae462982aa2e31d3cd3c51a392a604cc8d156edadda45c4a365af390121fa2d78c0ad12a16ac64599ab0a82b1254a0a5aef83ae25a2820d37b20816bb67a7908eb5d712ac24a889ea69f4d3c7965ae98a6214648d652f9879a00ec97c5ae7892a12ec2455ae592b614841de9208b5c745744a85ae19c9e46cad6fc4c312b96b767e79160b5b70b5cc1858f19fd263c2aa5c0392a956b664af88352bd56b5e9bd9186b5ab146ca775ad38dd63d6ad68c95702924552d67c7fd0679686e3a79a1aae870494ba158cf92aa633c31c89529e6f1d6479b52bb999e45dc66b8cef19d65754a438f3125753cee79d845708b65282d66c13522815c8e3a29722b59747840c48f50b5930ac40bf80ad358f0a4c1445ac5ae265f22d61d43512b93ac6a528495006201f47585ac1a5c24922d3ad7c934ea325ad5fc2df06856af64f891c2b57725540c1804731fd6ae68f3960523656adeacf87e8b56b37d46fb8959061e3e9417784b32ce16ace0a491eaa89365c4a24586ba6ce3f04c358f08a13f427c4ac576f906e5dbad58c74535515bfe72196feb55f17343e587c2b32f02cc0189996b55b25548a8898720416aae0f390b8b55318e4ccf59c58baa24a4ce25aa7a39a44ec7138759333d473641b87571141389e89d9091113d386e70d8e2723994dc69e1937127a56a96a7e91a8b547255426081492c69560633e9580b5432264a3e8f2cb53f3ce431c895505560a1a8c6d4a7231a4ccac1fd83f29414876149921cb53b43e498b5431905650c2b74c95102065ba2bf8c95d118a5fc2d4dd1a51e264dcab60d6c1027e3c1aa7bc95302d653dad4cc80930216a5e171844f2e056a56b02891f20a56a4e7e79434b5230204cf75a8da012508aa18c8fb23596a3e039808723f942d685a97fcb22b14c428c95e2ac1b2304464938cb517) (ReplayFast.packedGroup 6 0x1d6c0f693473196665c97b58cb906a1a0c477853109561d6c78798cb2ee645348ab895b08320f34a9c8fa93359632e41a868311de14c4255875b1e1e3a7474c8e95009a632c910875b332d48867818e4f05b660c492c915d2702484c7db9221069261d2c3bc2e52a714d1e74e8e951f3a22b44ad90c112a53d2e7a5895b0be64d1cc3b85ef32ce567c92d926d10122564ac28954a4b737a46f08f4b12b6246c78685f31f9e53ecbde807532ce496c2739bbd16aa254cc5a93471f2263a47688bb92dd613ec0458ba3197269cc3f887fb28563d2c4ad891b1e1a17cc9a387f121d26efc3c794bb0d06498aa15d42b12b217cc7e78683297623c49298954a857545439398cd0f1e68fac3bd8771f39561602697eea68f3e44946928f0bde2b54c748bb11e96256c48d8f0d0be63f3ca7d8ba3332a3dec94b99671da22ee4b758f9f253269ccacf87e70fca25545dc8de91bc2256c7868fcf2f7a01d492d84e709de13ec045940515ca32e4667934731da0ad4ac2912332920934799874f12b20134ac9942b289203d408487cb1d860f5c76d91090d065b3417381352bce109aa24cd4519ee3c347e794fb22ee1d3c8458de91bc25ef45d18f0d377a53b44a98b550e8a57b48379449288a31ac69a8d67224e3e52a15c7571f393b462f78de91bc23d2c4ad891b1e1a17cc7e794fb2f7a01d4cb3925b09ce022cd39959f0cfa6ef4c5a89531da21d6c3a7895912aa0ad4a24804d2b266ac407a95ed2ada04240838fb707ae188c7fa82e106da094ca154ed19e1a17cc7e78f4b12b653e448d8ed11e96256c48d8f0d0be63f3ca7d8f910bde50145728ad531d237a46f097bd00ea659c92d84e72d2a6ef45aa94452fba254cc5a94f911ea23c427d808b174632e4d398955289268749294ed192b22024ddf542babce457293bcea31d3e5a12929cf91251a4a3c2f7940515ca2b54c748bb1332a3dec94b8f9f253234d467b9177199e567c15a99cb2892564c6b393ab3552494ca5c8b6b18d612aca1499e12f6649dca15596792aa659c78685f31f9e3d2c4ad895729f214c448d94fb377a254c47a88f10cfa37a46f097bd00ea17bcacf8ed124da20244ac804d32e2494c374938f201256bc35e93249da3659c78685f31f9e3d2c4ad895729f214c448d94fb377a254c47a88f10cfa37a46f097bd00ea6efc4ac99712c6e230c45f9bbb0fe21ba43c89a3f2b5e21ac35e9050b77f43a43c887f0b2cf3d2c4ad891b1e1a17cc7e7895729f653e42989bbd12a63c34af6862332ce04d414798389e973d2cddf883500ee37846f38fa91e1a37a448d959f30fe17bc4ab8ed124da17cca7c851910125e7c768880912b2246cc3f89570cfa146441a94f90be617bc7a59bbf1e1a567ccd583e9246e5dcc28c80771bc2379c7d498cd05ce0f3491552379efa5454311996d246e1a34b3e579fb1ba5ef4bcf900912aa3f4c7be86390e4e63344a987bb05ce1e94a4183bb240d3f4e48d89570a3220d4a7c85f32b3e3f4c4ac804d0976255c33e88350c4665b48029235026a3d0c79f99b904c6658c07c895308e612147db984531e93f4ea8a98cd05ce1e941e6922a9da337846f38fa92b3e3b4480498dc9da361fc786891b1fc23df44ab867d1e9620d403b8de11bce3ea46f4951529f214647ee862332da1e7491a868d0fe24b84bde8ed12409475697087f0a46f255c33e88350c7a65b4ad09237026a254c79f84972b262554213842d020605ac17196ff23a93d2e41a80771bc2379c7d48f0d1236567c3f395ed2ada07b43418f4b30fe0f3428c88ef2012255c7e98fdd0c4665b43ce92351da25472ddfc8351bc2379c7d49a731bd2246cacf987f12ae19f4ddf9773368214c43ce98dd2f7a6ef48048fc512a61eec936963729226692ddfc0771bc2379c7d4851922b16ef66f48de12f7a65fad39c4e309ee69ccbb9895b00ee6b5ad39da73377a254ad6bc95b079a0b94915515992b60f348ac5169914e461addec4f72b3e637480480750ab618e441a84e309f23c3448d925b12ae19f4a7c9a3311e223d4dde92530fce57b4adf86230f8a45a43789ad7228d494e31c9253112e230cddd5bbd92ae1ba491986bd2b5d6eee7e18fc70fe169ce41a84e309ee13e448d997f0ce25dcc4ad807734e623bacfdc6e933f56ee6188900125ee535addbce4521714b5669a8d3927b244b483492d5206963d6c7a8e63084d6ed6cb8895aa45f1b949175bb387824822dd8cdf51bda0a3c861807b03c2460add7c0ad055a439a9aac95f1f524d52dd6c0ad29fd594eb298954a73f25540ee939eb703255415581f902fe6e02d0ac95509860524dc982b5009a68529cfc955056a4e7add5c03d007646fadb9db7312bd6ea64a895291f6e01f4ae55ba78baa20343dc5ba58b3243da9f8c0ad27e16cbe33286d7365d6e8ebad978c9d6f3adc90f5ba18b8a1adc3e59218b73f3ce47fc5571a7822552bf0d7e12ae25f22dcec0812d456e6e4af851b07c6079cc865065815a3edc8324f9b90824442baad7c92eaa5c4c7cd513987ae12fc89c59919fca3ccc30886db12aa0134bb999ab12b60f3497c82e5335a5154255965f238266eccc891e0b6d76dac4ad5b99ade64dbed27969f26dd68ce4ad83cd34656e5e2288fa4b72b0b6c2135b9392aa013426194beb72325741789654a8573514a155b8f9bd2)) (q (ReplayFast.packedGroup 6 0x3b8c2f885f31f9e0b9c1f4855b1e96567ca8a90331e1e52ec72f91a110a24cec9a8895312b618e4d739261026a184421480812b9a53243a287f0b5cf256478799d523424cec4a98639116647144ac8f0f2342156c25d83e92676254c31c88b326a2256c02682e7026a1844214842735ce39c42499a3f1fba5244c6a9009369a39b41eb98ef1cf639e427f9504ab9b256c04091a11c9e13fc7d498b721725a8ca0895cd2e42032ca29526192b23c3c8d0895509760134cb691d312ae3ccc15a99cb273e3d44c708f07316e393ccdd59d58eba1dac3f85ae792a61e64d7387f103da1d74cea90f6b5cf254c17392e10ed6507c87b51b983ce62d2da6db4d12b15ae6b5c9940b07b03f4c1e91b89eff49b49a383e91da625642ad8f4b1efe3c44d7389549eff4d1c1f48ed312b2156cc67830f0be217cc7e782e72b3e545481994bb1cbe21447bf9261026a65b44aa8957009a12ec15a9962b5cf0c3cc5b9ae69dc717c42f98fcf05ce4d1c1f48ed312b2156c7a5891b2b3e125418798cf22ba0dcc1b68ee324da6aaca5d8e5f20c621447bf9261026a3c1c7db95351e221c9c3dd900901fa01241a88f031c5e122aa9ad51532da54d2771cee31da625641739347061e12548ae837307d2156cc678f4b2b3e4b843f1833d00625764173934912a6125419e83e90f1e256ca0f85191d62214c93155d9b47e524439395151e1e5762771ced312b20b9c9a3830f092a45741b6837307d2156cc6785f30be23d2c771906320663b643f84ee392363b8c2f885f31f9e0b9c1f49a3f1fba1c9ca8a90332976397c4288f6f1efe498438c81351e0e4b04cb68f151ed554d64aa99cb12ad6aae0f786710cfa40cc4ab8f110a36430ccbc98b5355654d4095946b20b9418e24a8fcf05ce0fa4a5d8e5f0f2e21444ad83cd1d6157667818e4f2bb1498e4279baa9d63256c93096f11d624fa49044ed392363b4c40490e924c6418c97092fb2b3e4e1c48d90e91da6498c404906325c21e3c4ad8eeb1dc668142f8968d268e58543389b51297623cca6a83970fb61f7c96497851ed94bee3c782e725f553563c7895b0a320b9c1f49a8724120f04ce48f071f6e5352b0ac4ff09de246c8748ed324c62024831878f12b6146497082e70be25a347e7934707d2567c0409453350e0f04b0a8def0262678c85c94f91c8a42dab0acf071f6e5352a0fc95b0a32580c36d941f345a6a1c9158e0709fe58529c3c953268e3b4c1f487291e96246c2f885f3101243a4a8a938724c63f3c78882e7118a4c240f7867127ae146c09994f512b54c2672f94bb10a21e5cb5c895b1e0665041e6930924221d848134ed3a68e3d2c48d959f12aa1a0c74a8e99297643a44048f0f0e9e405497087911f7e1a0c74a8e99297620fc72f8f0f0e523b4c4628ee5009a4bbc4ad8e4f05ba507c91552efa5de3c0a9a8d35134b53b9675b8ee49da71a0c31e861f107e0fa42ad939523a6254c769849734ae41cac65db0b1e055376040851f29b94d1e4aa934712b2687497f54bd909a52f2a87c0f924da543a9a3d34725fe2552a6ec1f129b94d1e9a38639319620d4c039984a68f18e4c658835268e12acc038898a68f632c4aa85ef106a567c9a381ef0ce21a1433e89570a36672cc5a96d731963d2c7d295150e4e551c1739bb922b94d1e41a98cb0c724d1c72f88c52c0e632c4aa85ef1e96567cddd84fd07e24bdc80085f12bda5454d5887272a8e62fcc3b82e70062256c19e9773255e642cac35bbbb1963d2cddd90012a2a1c9caa382e729ad6eeec6585ef12aa2314b03804d2b3e17c42f995ed2a2a6ac4c668727317e0b9c8ae90231f4a3edcce58957056267cab6bd6d727553bd61f894d6a68f601c44b4e5f8a626d02c65c955009a20d47a5959f1d2a3a6478786830c7a632cb038e5f113212ac9a381ed1e1e3d2c800959f1e9617bc4aa8f0f1cbe20d431e889909565dcc3419b410a6223c477a98cb117e230c4629607009a246cddd9a5d24da4abc1eb87f130221e44d1f92ff335a21acc6a8ff531e60a3cb4c5a5d809a46e48478e59271e561c8048fb7316a04c44ab90b90c461ba435e86b0a68f256c28c9347335669747879000b4bb697478793fb338169764a99a5d22b261dc4c5807d25ee53aa9a3c95b1e1e146480088350c7a22642558f0f1d323a549a3895b010245644a993d727f63e7427e84ff260d670678192f7338259a609a966923a6255c79982b5359545664ad9a5d22b261dc7d44f9da7f63c0c72697449cbf397c4aa8f4b0eb6665c97b4e5f83da1d6c2f798cb118a22fcb03863d0d063c3c4aa88351e96246cacf87450fce23bc2988e5f106a1a0c31e8e9d1d323a547ce895b2182254c8369af9346621ac4ab84ef22161ee272fce5f2ee65c2c72799971e055c2ecd6868325fe4e5447788f50a623c3c3118ff52d0a3c4cccb8f0305b660c49c090c32e166d7cd1f4e5f906a1a0c4778531118a18f474e8e991d2a256c97c89531cbe57e49ff8f3310d6255c3dc99cb056a402485399909cbf256c97c895305ca0f34a2a8f0f346602042778fa928b6572c1b681031cbe678c0988623229a3fd2c85cfb70186642acd6c04d12ae672c15a98b51f4a6354ce6950f07ae0f5407281071f6e6524af398bea29b391421458cb8c7a3a7474c8e9512aa17bc41a8f4b1236567cbfb8897113e) (q (ReplayFast.packedGroup 6 0x4a3cc74973d2e6e674ab9ed33b12be25549e78ad51f224a3494798e929ce0ac4056816705226144635988503da0a242ad9ab1116618e43a2895d2756503c99b973712ba0ac40b3973d2cc214f40a49986a79f255456a8f91251a4a3c99d895f30a231ac5aa93cf29ce4a145729405015a5114ce998852e7a600cc58966112a618e44598ad51f222d549e79405288a2eb4d588745312625749d596070a7a052499b954327a62dac939569b8ede1db48df528595aa3e44946928f16aa4f3c5d894e712a6255499d895f30a231ac5b592852d36656c4a9569b92ae2ee4a3798852d364234a0280ad16fa5114c58966127a6469c13c95ad356263344ac51a7b16218e445991a7034a06a43a29ab11132257499b853d2a856336dc9895c9ea72b94a029272b3d31d04cf4573796d6255457294052e6d4cee99d8f5316d63cf499d98cd176e255ca5789552aa222547c98f910db663a490b93b715ca6214a02973d15aa5cda99dd4af2aa220d4421889310824cec4aa895d2a2a0ad40bf8f4d1ff14ceeaa88843295e224c420895502fe4ceca00961caaa35544cc0863912aa3ce47a982ab1fc602b44a84f5397c62dac79e8957176e63347a997d3276e3e44c74598196d63cf4cc08be32a6e6604a57895502fe4cecc288c6b05561d147f1959f2c3954de4ab8bb7319a3d4cbe993b71f2263a2cc0c95530a231ac7c898e933022daca9b8ae5280a2b54b9b59818ce261446359551116652bc5b58f3d12aa539cce99299310a5a6c5dc817f0e8a228c0569981316211c424185590aa6459c7f794a922ae256c4ae9557079a3f42aa8d2ff12a952be4aa92ff295e2dac79e8f9131d2539cc288c6b0db618e4aa894af30a231ac4598639212e1b6c3388b6b15aa2554a02973715ca5efc7c688430daa1804301969d2c7d5efe31c9ae0aaa3674c5d692991f3e5544b4d9803177245bcd70863915aa2dac4aa9337106a2574d78921715ca5014b3097bf12b2130cd0a9b4f16aa4f4c93952179f1a5602b4ec745215152be56a8f9131d22dac79e8bb117c6539c7a997d3051e5bb40f099d3295e2554c288c6b280a02b4b9b9a9f15ca6b8442188b3212e1d14a00961cae1b2dccb8697ce9f272dac79e8f931762539c5db96ed1f225a7494c533b97c62dac79e8ae526763e1c7a998e92fa62ec4a4096eca28b451497e56f5a52e5bd2a0bce3b1e3d6e2edc58be329ce2ec47a997d3282e5bb27bfd7d31ea55bd6db18f52b52f6a5c8725ae191661d1444c54c5a66e20ac8a2529b9f0e4a32ad6c74f15ca17bc40887e8b3a72ec4ce94ffd9ffa1a52ce9cbad22d95efe056828f17465efcce995ad1082210cbc659d3b466256c27b8e4f0716674abdfc0ad0c722e8c33286db051e5eface9d479267d5efeaf48ba32b8650c44ad83cd010214b417297bf33b63d6499b883533a656cabdfc91f236552f64ab8bb921166cd2c28d85129164a3ca5e985129164a3c7bd97bf17462ebc94b929b332a3e449e754bd92ae2ee4a5e908b25362f6c5e28bb11f224f3ab76c957176e45e4d9a570dae1a693cb4f96ec9f1f0bc47a357bfaf7e254c7c7940530a2522c947995b15ca3e1c9e794e717624a6c8b68bad15aa5112cb6c6651d3218cc308996caf7f6144a45928f1f224f3ca738bb1253645b4bdf8baca4c30b848ae4f8fb0a2522c9478be31f1e539c7c893ceb0a361444aa54bd9772255c7bd908b2529539e7bd8bb1252d474e2549a88a95320d4a5453b797622f149db5851b0a22d545ab93c11f224a349478f7b31d22ec494b929b332a51bc8b68ba3175a42345b5995b15aa65f2c28cf91251a4a3c7bd8be31f1e4a5cc748bb0a6a33edc06c533b815a63341568fe2b19b2edc4ab8f7b252a4a5c8bc8ba3175d6af6d5e89529dc737d46fb8df12c0a24a4c1d4f4b8e5268fa769c53b1ca957eeafd9919067540860b28143204149760a2925cae8f3e64bf257119a6a4aa4acd93892e21386e8049605311d6a8eaab895512ae0adc0a49aa31c36435a916d22d12a55bbe6f396eeb51f6a3c7835347a68e2542a74c74d29d15e4686b97912e8d588e7a7960712aa47844d49622b42f255479f8f33342d636ea8a872731b54d1e2f7934707d23b4c4ac855b1e96246cacf8ee3319a255402684bb26764d444a9895b0c7214642f885f31f9e614434191d329ce61148378613297a02044ab8f3324c247048e281e7056a580c01e98b51ea25314d7098b6a3a73d2c9a3855b1da625641f48ee32b3e63344aa935112b617c42f98fcf30a21a0c28c84bb2676254c31c804d1236474c7a593470ab63b4c4ac83e91dc663344aa935112b6146409a96f4a3a765b48e989571e660ad4ce591e11ea23dfcc5b8e4f270266eca878fb72dfe38ec2144ec39d86485a72fc5f12a2a57b4a744f7fa6a262dc16e895ab0a317cca8a9b550be257b2c66c5f30eb64684c6698509dc70b9c9a383e91da625647a5891b2b3e17c42f98fcf1dc63dfc72f8f110e4e1d047f094e12c5268fc804895b0a325ae4762895512b20fa4c5b82e712b6146425d81350852109cc7c84931ce225544ac84bb2b3e11cc4ac804d307a0f5cc1f90709d8b256c28c895912aa013417383e901023b144a982e7255e67543f8941f0ed218e48df4ec581fa54440848107020a040c15c8ec51e0e4754d434e5f9da625649a389551efe) (ReplayFast.packedGroup 6 0xac440586b9214240f298bd31712a61b6c33297ab12b2130ca0698ef05625cdccb48ff521566984378923ca14f254c30d86db34be22dc3a28639327a664485385f1264d3e56a8c895aaa4b364ca9256cd8be25c72d80c6db0c726c02b3cc8090c7a4da4b3c5109a66e20ac829543faa2a50fa76dd0d92c0e6ddad47d4af351d5126baa8cc2b19b2dccc664f5fa71a4142a30d0d91e665182757c82335fa3abc9944ecdb0fe6502a6acbb929aa255a913c95d0e5223149138ecd1ebd494e93f91292f616efe94d946f2eba4f045aa927f33a55fbeb8397ef1e0550aecb48f08b4e7257c33890faadd70aacbd582889da319c4cd5525baeba45e4c56575daf62674a77ccef92eb9659e5e09b509e2f3c5c0ea8660b0eb17349185711abca32ec82d8d912bca5c44910ccbb30c94536be4984aa0f7255c4948f49244a174c83d523b92be146491d5991915643e444c50a7b33e226c77d923ca7ff6304c1d570b8322062c83a5b9bb736498a885db5124fe2f02d2eda5d2349507647d941ca0db6554d0b5acba4da557291eceef24794c1e17285191c493e76762915992b60f3403b96d6b383620c96453fb8eb640040a19b02a5e75244979569998e65d4a7c6c8c51f193fd621b843b1ea16bbe6718ce5348a0efc1db9aeea9ab5ec4a6a59adaf62604ad2ec65333d5535e5d5908ca3873ad475991c2aea758bcba958778c2e48b2dddc8c1114e226addcc45d12d155860ee91dab4eb31ac5728b5512a65f24d3a8c95192e558493d83810f164dc2c33d17b30cd558e4629562b61f6c3c2cf520392b60b9428c9202ab7b20a4ade554790524cbab6bc95b05ca146491550738de21ba4bbb568783f25a1ad2dc089020603fa977d2f7085d53d697087f0a613688c9d050b792ae430ca3a569da1ae5a72a7cc9571772422cbf459e388ba5c0a7b6c51b32f14b268bd9864aa9f422caa754d597826d4684596c4ac2b14e42998968b5874cdc1f09ac2a70f5a9cb64548d810252327ddcfbb12ad69664a9849734b1664e4629992a5f718f444c546b8eb649b43f44f6b898625527b7c75b25c21faa76cc1cb008a476a931d6ed17466652758d7ab2b0d6bee6399afaa6533c143939328a69353f48a15ac78aa26b1ab48c9570a6a5a42aecd87f1e0554d601d83d3053e0362831c81727b94fde0bf93f6b5573c6c8a7513198ea44c2b90c047261939e64ae91eb13b6479273dc149028a255c7d49a0ab2133914c8458ef898652babb5c8b712121ffcbb5562b918658aa9d9c0ad276539b614389af0505663e4a894a1015a663a973c70b25cd5d864ab97612dbd685e9199a17246949164a9816b093a4912938d27122f62562a64d89f35ce5d3aae6d3712f5d5d4ec32975335cf5c4c64451d5a4c265e2704ce091bfe4782a0fd0c32dbe4024a7259d599721e8465d583d811601347db80a920c139c62f7961c9d8b665c78156b9af92608c9e2526186da4982a08c187282153861e494a69fc3156c1f4848aac7f1ff492451f992a20a3c8fc50dfa46663dc91857c1af82437ab4ec3e12e053e3686d96369f233e44ba88b6b369542ce85999e0b6ef6ddc4aa57bf85ce0cea8b3c6392a6d4856440931f1f82171490a5537a5fe2552cc0c5350a7651027fcc6392c8d4ede7d29217806e4ccad1bc599346d3e4ec0996c52f425546845973ca95f255402682b1222d6336be791291f0d56b69d29a9ea34f201c3fb87f2a4e75ebc8949126a50b40243dd5987ac0e12ec44f541387ea0bc4a094f8b8b963e2a90ac95b121a4852b9bc9550562559ac9ed93d12a54bce7e087baa8df3a2ca3750f592b2468487a8f02b667257c2ad9b32ae3b20243f4573d976e5eba83cc9691caa41e2ca1c4b53285600e17097b6b10b10b44e28428a93b5bc4811949cb3a7255c5dc908b211b2f04c565ab992ba05248af9ab89f0f3e1cba88b6b30d155c693f97b12ae22d52b7ad2912de93dfe8b78e8b252e5bb47bf54e7a2de3a2c94b946f1efd57c63ad95f0acd359a44aa5a139052684aacad59512b96b46d68895c9e574a6c7955753994a5d4ac25cca530955d3e652974ea53b328cc25560bac164a72b17d60b191d5826b04929cb5f758246474f9f97b23e7abd0cbd92f413cf679e8bae9ef73cf47bd528fa51e2eba745d28f176145be9478f7aa88b51148b75127a88a449a93fd44517593e467c8927ea51b3e449464f879f0e49fadbfc30f36fd3a1e7438e8ab6a76d4c4ab56c1ad8225527c0cf8135f550eea1d8958b7076e0c4af58619bc26182d6edadd12bd6a4ed49895eb50f6a1c4ad5939b11e64e2a74c83729d16e06dc08956aa4354844aa5b87b70e2552b1dcdf32c7546368c6895eb40f681c4af4fed9fda255ad16da2d12a1547e484951eb4d307bcd3459978622665a9d8ce9d276152a6a54895ea4bb059492e55a9ab522542b5bd6b712bd6e862e69ba0b70b6e144aa50ffa1fe257adc7cde5371d3e164148f84b1af2034c6b5a6da66e69b2bb7c7432edd378e0bc8de2a6bf19a49af58e9a012542a9e7cad51f224a349478955279e4f04c748b572c5e539c846985131f631aa846d8a1211a674c5d6988530062dac7a958e9b1d225549e781672676257cc288c6b0bde5cf40fc82ab2e3a22cc31c87452f564bcc2ad901133424eacb03933736a55cf6c74995b12ad63a656a8f91251a)))) (q (q (ReplayFast.packedGroup 6 0x3fe43a79b2d12526e14462848726ea68ac88a888127e56cb6bc389590e9e0f3401d816b0e5220244ab987f365a07f4a5a89570a7a052415a982531fe470c86c948f220e483a7fcced112be0fcc24e89591012695c7fc8fcaa5074c544ad952112a605ac4ac872910123b444af92832e5a24a4c3d922512b22024b7c85d30f71489691289532f0e00ec0b589590e520ad4c3f9b2d028607f4c458deb1d5e073c8ff8487347a4dd2912c8c5104611f4cc992252fe23adc86c90bb1e1161eea9092832f0e61ec4a95a3da22a68aab96d283262a256ca9089531da2257c4ab9787365a050cc3d8957056a254c0b5895908fa5cb4cc9587b92b21ca44048ed112be3fe4c3d88c5243d4a0e98a895b2a42254c4ac8ed112be3c3c4149787365a4a0c4ab531592b24c54bc6952112b2254c0b58809347a6964243874f26ea5decbc0911525bd68f64ac8ff9332561eec3d9a3caa4356344ac51c3896a0b6416f98b72d8159e6b7c987931f96e3674f9a44b4eb31fc6448ad512b25464d3a58cb92b60f347d498caa1370f9499c93a532ad3c963788f24b3f767ec4ab525d84024972846c957176e45e48464faf92b23ebc90794912ca54f2e03b80d8a66b124c29383d1243943de171996f085d650e0209942b1b31d3cdc48958a67b3c1499e8597323a636487b57bdaf7a4cd4781596795aa65f2939d40515ca65f493955cdab9a5bca929c8012b6d6cb6c3f83cd1f7e6cb478158e7a51a2dccc73928124a6659a757cf0321a60484933568ba7865a7cb455ae7a53a6b9cc25584186e6610289bc6391162667abbfc51b2efe6782d3dc4a92dd242d2884cb6b36953d9e63f895931064d0a76ccfa51db23c1a7cac74f2ff55946b778f02afc331d464497e0b38f146c8b1577f8a365a9a8e9c2910076474a754cc6b2ee16b4e3389ad29d4f3c34af65271979e6dec5e64ea19bee37d4b634e9f9d3e3a849384ea59d4a3a9c9385b0f9bda37bcb634e519ca249529a1d865313a5a627fccff93603257c3389430b1cf639c7c857f9a7865a2eb4593d2ad67693cd2259edb3da60bab1ec95b2c7a5acc97e807d077a4812a8fc7ff2a3d3acea9e8ec49ff307b47fc4eb582d25df2abbc6dd115255da9f9c62127e53fe67fc8eb51d665fe4d808952aff35fe44a84ff99ff224349a190d9361e5fe44a85b0f92a66c3c36d861b0c725634a4d895d1d525dfc2f7995b12ae14f4ce390f92ca2454ace3c6db0cde170492699c7264d56e6ab695b8b61f254c31c9b0f2c8d3fe67fc8eb31d6a6c044a9951912b56c064569b00b037606c4ac4ff9a6863fe47ca89530db6186c4a988ad2b1a18e48df9b0f9d526c3c7b252bf89526d0a7fcd51912b54be601d83cd05ca4be44e597169f2b3e547598ff92a32256a7cad3431f2a4afca8c895aa57f254c36d863929365dfe754977f1ec93e564ae895b2686254486c8f9512a61b6c31c949b1d523d942cf92bf1ece1d3c8844f9592b64be43ad8e70a213656c4ab853d22125944b9d4ff99ff2254a9a1d3431f2a69ec455895d10461d1497d98792fb14d0e7ca895d34f64d0cd588952a68769ec7ca895d35fa05b4a0d88c310461d149a188ab25f65e3c4ac913712b6254486c8eaf0cde17c4a8098fb0fd6464c3ff87f724da4f2c28c9a172136424c15a81c736265444804808923523c1ca7e98c5371a4822d0bc9571252174c9c69a16b4f769ecb4b9678b4f72564b3c83e934f559e6b3c89531f2a2574ac689592cf2470c4ad8f9512ba254486c83e933523b44a90818326a554864a9861b116e1b6ccd4987f234218e48df803d1da247c49a956799f2a2574b3c8951238625644ad952107fe1004766552192b23e544ae8ed12386256c4a890d920a614d429d98fb30fe0ad425d816b2126465ca9081c9227a08e486883d52a21470e8e184bb12b23e544ae967990462314b3c9762a387255c4ad8f9512ba4364768892923865fe44a851c392a61b6c45b861b2386697c827838b071262dc85d895d12ae6114c6d861b116e24a4332931f20f63c243878721265654fc75d90df0d1e208c42a50bb92ae19942e686b721bd41ee4ae8957308a199483d5437a942543aa03c9290ba6542a965d6d51efa3c141559a129f2b3e544ab92cb280e50dcb4b814921b2256426187f90e8a1facacf85f1056a664485d8f50a80f4b2c3a288ab1f2a255c29e90d912b64424b9d8899280e254c0b694bea5973e544a892cb12ae6dcc973895736e619c41f98957029214f486c99ab37223eec15a98b736914b9e4ac873d0ce20fcc25a8957029214f486c90151eba66ac9739b3b25c2545caa198ed23a20ad40448e451e0e650c4a9808120de531ca3052cba596256a7cacf952d2e6a549d48f94a86f3ab4a1b53a98e8a1fe4ad287eb30223ab4936999121f24ea4a4899a2b52b3e54965d69707e669ec4ac4f959f2a254c36d861b34be4b2c994895112b63e54d4a92caa6531cf431c96cd332164aec959328b52b0fccd4a84b50e7a254c30d86db34be22dc8e1866521b218e4b6697ab21f2503415899691ea2445c8558f33366e5aa478252cb9f2a254c30d86db34be22dc8e1866521b23d9c96588d3214e59444ad895107e66a544ac84c312a6186c36d9a5f116e1994a0e87450c72414cc9e93172ed61d14332882d105e43e4a8a85d302fe1fac8c990df0fee) (q (ReplayFast.packedGroup 6 0x52cc781972b28aa5ca444f813d2c45591ec7c994b0e9e1d5c3ac96d50eb6695cd8089532c8e1b6c30d88ad327a3ae47de895d104640a476a85ef0be21f9cc038f652d52167c435886725824e64d354ed5b1f26c04d2b994b0eb61d5c3ac874f12a622b4c9e8fbd12ba208c81488c322d21b6c30d8eb92daa591c36a8ed535fe55dc8a3924f0bfe417ad7fc953115a64f436d87570eb25b5436a8ed50eb61d3c4ac97ab2c8e00f4d808fbd12ba208c81488c3330e45a430d8eb912ae256c1e6987f35fe493c1e6803d0e9e256402687570eb25b547b2859f258a3c5c7db95a925b653f413794ad2595493e76a924f0df23d147b24fbd92b201344ab82b50292130cdc991e103aa256426189570a7a052415a81f902f205f47de98251e063e948db594bb296695c4ab98f9360214f40a497cd2c0e0ad49cf803b36ee6854b11804112b25b3489985f321f24444255977b25c257ecd2b8957056a6c0429e81492a4260ac7835133acae2562ca5c95d31f2208ccc289532f9a23144ac999f342212acb039a5712ae6c0415a8f4f1d6a588c7998143027a652c2f7959f21ce3e948998f07317e4004ce79b2d0cda56f2ca5c959056a68443f592e12e561fa4ca5880d2a226314044971aa96761fca595a2b92ae0aac13c9b52b057079cb39539f92ae0ad4d80853d02925f34b038953115a5cecc9e999f266e4e7c8af954303f24744c12971eb4af695cc159a2b305618f4d2b866535f255b4c0395a52a7e256ca7e9640b5f360ac31e863f35f25694dd18f7d2aea5244cd186d335956be6d2b951912b568ae4ae9a2b311354644ad564185225902c15d82b31125694d7c8665259e1d3caf689592d52013479982b136194b3e9678cb9280a62248bb9af915aa4a34d2b93c116d62dccbe78e8b31f21994a0e8d9322f2359c635985119ee6de47fe917b009a68545db96ed05625eacdbb8f332d526e8c64092a3199e416c9539285009a656cb9d882d2a2a652c79a528596ae6d2cbd8908d17825b64c328cdb250a17bcc3c8ae5257649ecc1193c6a50b01343f4994b101a3cd2c15c95d2f12695c332982b2bda601cad2953f0522256ca7e9640b0572574c7c999f11525f3446188bf10466614c15895912525e24d2b804d250a12ac01d83cd2dd25cac16f82d925fa0a448ee964100ee60b2942c95b365a1fa4ca59b2f05622034cd29511228e52449424f35b3460bbcc174ffdb1f25f34abb890d34ae00ec33289591012595cbfd975b2ef66adcb06978d25c2185414886cb1ff94b3ea8c9a56ae373edc76c5889b4ae54644ad56e9af565ba2d7cc16734af63e44a9995b0cca1b6c31c97ab0c3622b4dd59a57009a6be4c4498f912a6695c02686390cca0ac4d868f332d525c6c4a988ad0c7264f4d2b804d098662241588fd903ba6c8cd86861b0db66eacbd592cf36020f34a9e8f3531f2254c456863910121d3c88896cd21f217cc3f44f359e6a39ec7629a8f00ee47f41b682ef350203948e3571b92b65694af6971ab5f325744119789333e661cd7c875b300e5694a9f82b112b653f47d583cd357e6a0413799ecb11363e433289530db618e4bd5861b115a6eacc4488232f126be4ccf98072b4a54fc4ad826f1f556226d2b98f912a61b6c456861b0c726eac261895332b6013433286db0c725eac456861b1d7264f4a4d9b01056209bcc44895b121a5694900971b0eae1d64af697d11eca5aa4c2e859f1e663f0496192c723c2420c91e86590e223bf4d2a986aae37254c90095772b4a243402686db0c725eac456861b1d7264f444d973b1dde43e42f9971b365e1fa4ca586f1228e200c7e399a332aa4e3448a922311124bca900d6a537456226137817d02f23eb2d2bd8f912a618e4456895922225a94416978cb1f363e4d80552192ae68d49d058f98ab663e4a90895d2f0e0fcc24e9a5706266222ce7c03b12b60f34b748fa900ee66c4ce7833b1cca4802c7cd52112ba63e4ca3855b12ae254ccad97ab319e05141589566b19f0fccc678953115a65c44ad953d2f0e3c0c1589560b28f156c4ac817f31f2255c4a9861b0db654844ae84b50c7222b4c9e8eb9328e1d3cb6686650c722024b2b95771f2a5d6cbc685f32d526174d4e8f3311822324c9a896b122a4dfaca3c95b328e0f341c49b0ab28f54844ae98f912ae256cca389530c72379c1e697ab2c8e5e1cbde8081043a3d62ca3c95b0cca50741f99787328d55864a9997112b60f34026830f0c361b6cdd5993d357e638c8268fb706e65582941c7cd320963e6a90895d096a0fcc29e81492a86457c0bf98f903ce0ad44ae853d0292688c9d058f9a98263e478352bb92b632e466192baaa43548418784bb250605ac01d849d009a5b9c4ab9789304e580ca5b99a712b65694b3c95ed317e61e497e87e90fd6203497091651c320ac4cae5827aa424a0cb738957304e4d0401d830f079a52929a0da2b12b5609e768895f2a424a0cb7389572f12013424e816b061e12ecc1397ab26825e1c18794d905b262229a0c95b2b4a59e4af698bf30f2652c158982eb34f1b6cb0183cd334e01f49a05a2bab4a56e2c44c55b31116cb6c039878adcf4a0c76896e712bd4a0e94195209ff35a7c93d528392a665c44ad861b0db60c3c45686393756534a98acf0d1d895486768895f12b22024a90895300764c544ad92831046) (ReplayFast.packedGroup 6 0x68dc784591799c633949b983bf076e645a95bc72327b9578e34695e2b0ef4aac66b959b252a697695a95d5257a5bec81a8d5f34b93e5e95e8d5f1f2e69768969288a34b254c8d29a5d30ed5d465b997509f073e0c95b578f9f063542a91d523256d3b46a918d50b70b337467852ab99b64aaa94accdb19e145be8b79294a5234a4494a5297a2de4a5a7bdcf7b252d3a1e9489296a57b364495e52899b224a22c44cd9325794a2e6c9928ab3f7364c9444ee98fd23ba43f551a9a9fa46a2d2fc35534bd6ea66f29ba8b367439ccd94eff9dfe67eadaadb551e09485690a895aa127424cc444e899d123a1a8e9c16723a54c1e983895ab6270adcd89541d8cd65072b43d68712ad6b0e1f49ac2a91b52344ad5a37b46e254ac30c0b730c16b262a99ac8a82b0f84a0a53358aa64cd2a08c31b28215ed6bda8956a827504c4ae5445a4fe5112ccbcde1332d6706ce08f66a4ff3e4493f56d192be19c4b68891f23655b464ad82e512be19c4d7491b32da257fcb0290d7345e68d490458c9b192479ab68c95f0ce246b4aff9156b603588c4a959b3abe6696c93699b2aff32574af298092c0a4ffa885cae516aa3e1c56a910a9c4b256c1729ae92bfe38947fd54c19c120414a60826f25b53fe67c38ad524fe2f04c118ff92ff13b6601d8451089e555c76c525391661b6c929531392ba0524794844d09864d6c1b7837326266b42cc1c95d03da660a90fc1050082543abb6c959118a58dcbb6921eb4af01d487257cf826208b2b28c0e52ca14ffe4ae84c327fd42d619c9432b36f66dc0c790b49e573cacbe75595ab4a57b279dc95d1e76130caca813f1e51697e888834f095622ac19f4faf92b21cfc7e68faeb72325741fc9b90aff33e1c56a927f1782608c93d96612ff169768d2865134b9664ecc98958b1935814c649a3a9ebf255c3328f5ea6534ca4d2f9a57056a6c0499482b534be695c0b596d134be05ac99482b534ae6e14768895f30fe5e3c8c49b5927fa66a4dc391a13282434c7d49b1f1e0e3edc03e91fb33d21cf4b66974aa3f739343a287eb097605ac3fc92e123f6122c2aa854f368e58f2bc7db8534ae67a44ac873d2d9a5d2ab68c95b0ff25a5cc7d8959009a6d64cd487452da16c063a29b012f1e6854026895d28366bf4cf4962302da3df4b37814331f61fa4786926d2a2202248009b6caf1f1d1415a895910125a5cb66978f12b65f6c4ae987f2c0e0524dbb8edb008e4c047d799910c7a18fc9b459918e8a66442f98f370eca1fb2b68c4bb0fd61fc4acf926d2b0a4684cb14e4d8bde567c8735b4787aa6d1c7269b4ca3f706540c991fab70b697c0b5932934ae25740a49a15096a6e14a60895910121cf4d80853d07e6550cd315329a652697cd2b804d2da21d14a8f895d26625464d2f53318986256c998932d2e125f642f99990aa3f1d144ab86652a3e506cd7e99e92c0e22fc461966f1efa685c40187e8ada3697c99484bb02d60134d2b932d2a32697a996c7451156255c332951f12b64cc4486871330224cb4b6897d91006202c3d887b30f6a17ccaba90df21f23df49c9938d11463bb442a5a0d9f4a510403e9ae4a653695c4ac9a5f2d2e54644ad5a5f92a61b6c30d9a570c72526cd80874534be22dc9949a0d12a61b6c9949a570c36697cd5d99e92daa0ad431c97ab245a6e04cb8895b09766c04c3f804d33524684c709a1331f65454cb19192b41b6ac4c499991341a5cec9e4895d2c0e4cc499b853d03f268ac8295abb92a6695c36d861b34be4ca4dc0997112b66aecd805b81b6021d144ac96972b1a5b349b4895b12ba19b41f99b81283a6cca994c9530db6186cd2b863929361d14d2f951f12ae1994994804d279212ec9b088232f1267a4494992b36fa54542e9919302fe1b544019a8321bd4d86994895d0986254c4ab804d0db618e433297ab0c36695c9168745116e547c9b0932912ba130c4a98957009a1b6c31c86652f56695c45b861b1d7248b43a2951f1e7e1ba437898e331ee254c36d863912ae4ca40268f3f36022574a4d803d23e20fcccb8895b28ca1224332941d079a591ac7bd03d32d263dc32f90ab2c9a583a9b0c17f056252bc9b088030fee1fc29e4c6390cca5eac3a299910be254fca8094fd051e4f22b07c96b1f8e1fdc3f85963a4da2024cb1532992a61b6cbd59a570c366c04d2f8959265205fc2ad82b12c1d4da69b48f04b427013425d817f34256e8ece58f06b11347bc7ec8f331e7e508a9b0c95712a640f47a893610cbe195479990ab20a2508c493938cac9b255c48a964ca3e301340c1831b23e16aee4ae9abb31114d864a9859926c16226cd4987f3295591e0409165041a4d4ac7cccc331365f82c27c9570292613ad2bda5712ae63e431c863d0c7e254cb23988937466cb440685ef25da5572d96c2b5009a68544ae95b9365a19bc7ab90092a2251ac7b95889b1f218e4c448952ac8f63e431c89530c7a2564dd1951912b5652e4ae930137223c0ac7cd8f934ae255cca5874f12b2591cd0a895d104600ec15a87570eb25b543ad82912e3640844ad9775254a5aa49708f3322ca588c8149b29043e4762b8dda5732961d3cb23875b1ee5408601d9b01079a4084081807d2f5603627b9c95912ae00ec15a84a924c23dccdd7971aa04300ec1e69abf30fe68544ae88231d6a013415a92fd2042))) (q (ReplayFast.packedGroup 6 0x18e4d7088431166425ca8a8f5c9da33b449ec912d33f6434c81a548fa2523bca80cc0372032523ad11c95b00fa688c904542bb3f640d2c8bccc32f396bbed778f13322d5b2670f9208b68f22cc4ae86db21ae6d1cb6456e992be62c4b74579da556335cacd9b852f395b264ae84b527fe3c1cb6496051e3211d485d942aadaf256c1e696d6add3256c4af85190c725ba42f7880d36426ac41e682e524220e2c1c491f30fd225643ad87590eae665ca2a96d51f52687c78795ed0ba24f9c82f5211a652256cb749b2135620b941e6995b12ae18e44af86db2dae480c983915929fa4844af992f90956667c3ad87590eae0aacccb94552daa48eca5682792bda424478786111fca3b14dd591c11e665ca40ea9aaca7cf46a49049a8727cd6c86cad895712be17bc987895d07c66c84a4c8959098668aab74c63912b6257c28c96e9079a0b94a0d807d020648248f98e1f12b20134c8e541b92b65ba4d5883cd0c72257c994941b12ae61fcd19838923e62564883875b261a4bdca2d9a1f1f496476d789070a61b1d6cd5893290712255cc3f82e5079a18e428c86db29d612acd0f8fa50686516cdd58fa9261a04d40a194792415687e6f18ec4a20f013415a895b30fe6ac417283cd0c721464ccf84ab2a7257cca7591412412272c800833b028638bc05d80c1360603e4ab2946aabe70b941e685192be5484617283cd0a32256439488c50e9e202490898ab34fa408ca4e9107343d506e994895b2dd26ac417283cd0c72257c28c86db0cca5684d19838b071247cc4ac941b0956667c3ad9b9728aa53f4762920907e2378cc8e541b92b64ca41e685192a7253ac8a0812b200164767d28f07068639a401e95b2a3e71d3c4049a190fd157cea9c949d2e4300dc1b9833aaa730b941f892f7200254e2dcbd8072a7e57b2b74c63912b6257c28c895d34660e24b7481490a7a0ad4dcb96e9056a257c4ae853d0292256c1f186390db622cc3a2940f22be550c228972135e257cc95791f2ae435eac4ad86db12be5ba4b90895d07c618e43a288b3281e457c86b804108a214f40a495431f6e3fcc82e926d06921fc401b876f323a476ab90c95d07c618e43a288b3281e457c86b853d0292550c2288fb7056a256440483cd356e3824a195b97879a0b94dcb807d020602249049af101fe5c84d115b97a6525eac4ad82e5079a257c4ae853d07c66e5c2619a7f2caa60eca2a835329fd6e5e4ad82e5079a257c28c89590e9e3ebc082803728653ebe4ae83e321ae3fec8af84ab281d47ce03e8f151bda3edc15a99cb34b666c4af991f321b249b401e8ecf1f5d5ba6d1986391ace33dc4ad895f0a321b6cd7896e9009a6e5cb7486db12ae6bc44ad895f0c72146445987452756506c03e81032b0e4a8493692af0fd247cc01e91bf0c22545476e907d07820cd4904541b8e8a5ba4026895d09864ca4d789a3312be0f8c4ad851928360f441e392e107364abcbbd9587271e041c082900901c64ffc86b8ffb2c0a58542148e751ce6456c84990131bfa3ea2a0dc74511665ba436d9af112b6257c4ae83e30c721464a0d974ab72f4be41e682e516aa6284dcb807d0206544adcbd32912be25741f1895b07160f34172991f25f231ac28c9b97190232ec9e7917b2546416c572929b16aa3e1c74596ed2652256c172895f199e25741f1903b1a8e146469a93ff21ae3fec27485330a72621425084a5095604d4a508eb92382561cd2283d5254e579cacd81d92a4a2df4c3297b12b95544ea899208b23f01344ae84c306e600dca2a810523b60cec800958703ae12940a283d707aa0d4cc8f55cba11a5b62ba5c04d05ca5d2c1b98037020a476cac3991d24da572aba5c95d09864ca49ff8ffb2c0a0cb419098472e95572e3b787f0a83718e499486db35e2256c4af895d28365deab74c95735e2256c4af9a330a3225643a788090fd20f3417296e900fa040c90495cb07823ea4c828f0f35995ba6994895b05ca257c1e69af112ba0f8c28c96e909563fec01b810528655ba6b7493cf18d62b9494d940512b62b548ca8e8b2dda0f3463f93290db66bc46678d4712ba18e46b38cf719762daccbe9571211a6d64b6c905b34f600dc0829432b4f7257c1f1903b12b6146465d8d3534f6435cc4281351d726914953959b256a622481a99fb225a357cb7d95d5271661948b196c6b59b1c8ca8a56e992be256c4ac83cd2ef618e499486db35e225741f1941b00fa5ba408191f32d360ce4d66541b87c61464172876f2b66113c22890d71f6e00dca19563da0025152dcbdb9728aa04141aa9586b72f25741f193ff21ae3fec29985392b661284252803d2942561c1aa834f06856a364ab95a70d9a6a3483851959f0e44a47955783a7fe01344ae9587271e5e0cb8c80e305de10e48ca8f06aa27387c8385377a56a61949bb579da56a5754bce571992ba435c8e391e5027e3c1cb8c9512ae97013499487f12e961dbca4895b3372e3d1aba5d3290fe21ee43b790092b665d2c86b5b478b3256cad32c3e30a326994cdb574b820a010483858f1a1ae56ca7cbd2b91f2d428e4a990a30c2e63c491651fbabaa3514d8fd5232f394ddec44938b26ee40d2d2ed38b34b94dde9bb99faadfb5bf494450d3a0d2650695c952320763512dc3d059225a34e49ec53fd9a723b42daccc7f12b24a8cc4e9608a313) (q (ReplayFast.packedGroup 6 0x19c498c82e5079a2024d0e918b35861254d6e842f2046494479394eb00fa48249f48f4ab45f256c9ec82e5079a5ba4338895d35e20ac4d179ac302fe4cd4c8a9019329e256cb74867110125a3488f90a935d1447eb7493d912ba68bcb46880912b60b941e682b102fe645480c90a910122574c8a8149345e12d4bc39329092a5ba43389ac305626bc44ad82e5079a447c71296d1011213fc7d490e12b45653e4ac994f286d42a63a790a91e5964569949a2f092a5ba43389ac305626bc44ae895b05ca0f344ab9915085e408c2278fb72d922574b748671345e6b0c24a817f096a4d9ab64c95936fe564c03e96c8b45f0ac44ae96e90ce218e4d17814934464cdc1f191b32136665c0be804712b21d3c9d394beb44768bc1589af112ba256c9ec82e5079a5ba43389a2321ce455c4ae84c3369e37bcc8f5157a7fe435ca55915709421294a1b5a2392b62564d1185192981688e4ac96e90c7268bc994895b05ca0f34d1194c0a86f439c4ae84c3009a4ffc86b96050a6e1504a1b9a3aa9831d3c4ae9a2f029218e4158932935e2256c1e696e92d9a5a3479694c12da1688e3a7895d02920ac4d78895b03f214f4d1196cd2d1a3ebc79694c1a74e5302d17c63905624ca4d78895d12b64f6417296e90ce21b6c4ab891f322a57fcd1792f9009a130c85d8ae525364f644ad93292dd225744ab95ff345e4be45aa8f871d165bb433898a122f60134c8a891f1ace0ac4d78933b18d609bc13c8ee9279a32049518ccf1f363d5442088432a2a554c2558cf726b204148bd89570c72359c4ae82e50db6042c08190d7310a56cc09a803d1d726914b8896d9211a5ec4d2693c327a65a2c85582ef30060eec7dc9364aaa7333c572929b1d165bb48bd804d265225744ab95ff322a0ac4d7882e5085e408c225844f1f6e3ac4ac9926d07ae402467b8ee126e25ec484696d92e2255ecaa99aef1f4a677285dd0bb1c723f644ae82b112b654f4d918f9c9fb33d549fc8841108623dc4799515264e1bc47ec9969098601341589af10896113c2268fb7305e0f5c1ea939726b165a6c429157026a12accb491c11d7242848558f0910063b827ced99712b63ea47ce53599d6249b43f49349372d5cc64ad83cd245654ec03b94789f3705e4ccb895b2a7a3ea48ac9478abff4cdc1f19450b45f5ba431c89590e9e255c7749a2f095657fc7cd8843367568beb7489590e9e18e44ae9367274e21044219b3aa6cf4ca44ae895b05ca5ba44ab9915085e113c8118fb70e9e202448f9af1079a19c49b39a2f1ff648241e095a32e624d643e055a392b625747fd9a2f24120f0491595a3028a13bcbaf87c0a6cf255c1589af11e26010490f991d0e3a40249b390deab4710bc22790231f6e256cd178ffb241248ac70f95a31f513ba63a796e912b605f40bc9a33123e3ea47aa9465ad9a5a34796591fb07a647ab3bc4eb27fd4f66b74867112b64f64b3b94651dd263642ad90fab1b36bc415a9ac331b205fc25d94af009a12ec8cb90fb30fe4d1c8d099630fd13ba6b74895b265219c4a3293192cee01349ec84bb3586255ccb6817f35e20ac499a94af1dd2156c2ac9435107a545480f997b232660bccb1846f21ed3ba63389ac331b222cc79186710c7220d487d9b7d11464d1c4619b2f1dd2411a84fd1a1213d462680496aaa77f4efc8c45add8be26b72a32d67727b212ecb7486713586256c4ae9465056a0524bd5817f266a463ccd79a0f29fe075c925926d07aa40249b698c8b41f439cda7895d009a4ffc86b8f072c0a14dcd1d81d3286f5244a1b546592ba59dc02693d909765ba433886db12ae247c0bf9af1056242eca328103296241c4cbd926d20121b4cd0786cd34c240bc0e288b3346d51969ec96e912b64ca4b3b946527b24ca4b74895b1c0259daa32c957322a19c4d61863905626bc40bf8957123e257402684bb0ce21b6ca579465207a6d1c0ee924b223a504491690091f52578c86f4e0192ae64543389ac305626bc40bf895d009a12ecb9b94af1e666d1c7009a8d32f56d1e31c895d1e0e5ff41719b46acef5ba44ac97850db659dc15a895910121cf4d5b895b079a3c946f68df31bea3c5403e810334b666c4ad490d91e9a00f445986d3237e3b3c3088fcd36761c8c9074f25add225649ec873d10126adcb3b82b512b65b34b46895d096a0524a60895d096a19c4d6190d71e5a6ae2d6ed34735b94d663919b3aadff12548ab567792ae5ba4b3b8671123e46cc4ac873d2d1a5b347965677add2256481387f727b259dc9a3895d2dfe22cc25a85f10be6202439e8f2305621b4cd0786cd0ce2255c48f935912b21b6c79294cf11823d7c7999151360a68dc9df8ffeadff05fc9ec567792b21cf47ae53d9add26ac431c88b30e8a6bc44ae9ae1281e425c99b88432a2a0ac49ec81492cee0134873997b203e6e4cda791e12b0a5bfab3bc63911665ba4d708843212e54543a28f5d12b15bfea3c96ff05e268ea9ecc63911665ba4d708843212e54541589337356225743a2940f26521b6cd78895b12ae64549ec8959009a65ec80f8105020654449ff967712b2040c08293ff021201344ae895b34ca13c427785390a665c64bc182ef08720bc499e9ac6acef59dc02682ef08720bc4c1799b7267959deb3b97191c2e394c1c69b111ec54cf68f094791e1a4cf29ecd6e90e8a) (ReplayFast.packedGroup 6 0x1345728b551f0e50146b39177265234d43f681f9264e2b54c5087fd332e6efcb6c989f254e566c7da900932aa4184c7683d707aa04140838d452f664ad4c44903533f644b46af96fb2baa4e2cc328cb90a3261fc9c792f72bce4c3429a92429f6b38bc5dc86db0eb21d5cb6a97ab0e9e333c15a9ab12ee6359c9268fdd2bda1f2c3c88793214a1844a7698651f6a2dac84594731ff2397a9fdc8730f71397e6a29917a78e645a717c7590eae5694ad5523199ee60a4aca8ccf056a254cd419ab122f64f3c63596e92ee601345728b551f0e18e4a028d6722ee4ca469a9ab735521fa43f884ab15aa6284ab29a190ffa58dc64092a31d626efcb6c989f254e566c918900920c20414bd98e2f2aca21a4436886f0f8257e43c78e5e9c5f351495a9889206a67ec8968d5f2df657549c59865197261fca9c94eb2282400471793faa46355947ee878f1cbe57e4433886b0f713ac63f485f12b423ac29c7d53929d71464a755595b50660a402689532dd2255c33295a512525684bd59595226e6aa44538eb124da200c405938f271a402491892331dfe41cc7e391472446217c42c96369d631fa43f885f32aca5454daa87270f1e41f2d41d8292dd22574c0484c335065954d3f99fd029214f48af8f071f6e4d6c2268eb110121d3c1ad9ab729fd3ac6c26926d1d616a0ec14895d2dd24ca4c0497ab350649b4ac38105020e04249ff85330a72579cbbf5a83b0524ca44a986db12ba255cd41925322f632049e792a318d633dc66786392f565ba4ad28ae525362d547c38e8b2dda602481d8d47280a359c8bb8d352ca21d6caca87591e1e1844ada8ad524fe4234b6c989f254e566c95a9889206a67ec8968d5f2df657549c59865197214641e694eb09566eacccb828f1f59613615a804d3022613401b91db03ae624c1eb83d506a625a41e99332b12753fcd8d875b356d59468bd8c81279e4a8c6358cf7199e5ba44ab95a515ca4a6c7c38e8b2dda4ca44ae903b1a8e50146b391771a6a1fa43f88ad50be61ff493f95b5211a5b64c4f92a72b364ad4c44903533f644b46af96fb2baa4e2cc328cb9214a54f483e94913346665ca4296512a89494e4ab97ab12ba130cb749809009a60449369587271e0414085900901c64ffcdd0960512ae19944ae89530c721b6c459925331264efc40590a30f765244cd153bf9dc21ef49df90a323c23becd305a8392a660a44ae84c312ae199431c97ab2dd26024404874f37766a0c1eb83d5255e0d3c1ad83552d2e3e54bbd93330ff600dcdae93ff21ae14cc8f28f33027e4144daf8f071e7e386c9309593020e579ad41c6390e9e6eec40489570cca5eac4ae84c32dd260240269587271e041480493ff21ae58143dc87bd29221dd43e291e511363cccd3088b135066d7ac14c9530c7225643a7982934323d72c14cae525362d547c38e8b280a5ba44ac8ad524fe45b43a7880912a618e463f8d6722ee4ca469a895d1a8e40ecc049829197233dcb2b96971f2a5b34bbd85f318d61ff43fd93cf2f0a333cd698bb933a66d64b6c905b254e566c95a93d927165754b7d8d5f225a41a481a99fb2f5a42a49ea94fb274e2dac69c89191222457c82c958b08a2335c7c096c730095e164ac96e92d2e4f3c63596570be61d3cb668cf7305232e4994895d301240ec6a38ae525362d547c38e8b280a2b5493f916d18fe359c8bb8d3512ae4234ada9b592db2416c9ec92a92b364ad4c44903533f644b46af96fb2baa333c9c558e990ca63a4c765ad3add256d4b74932912ba60243a78809356e18e428d81f912ba14f491f827133b63ebc4e2977ea7b36194ce396c6b0535ba4994895d301225643a78809356e254c31c9bbb0db614641e696571f2a5dec3fd87a10f460b94c1488090cca6d7434a808122c604d4a71947ab053255c15a81490a7a3ebcc1499dab45f355c6ac8469370f4aacacd8cd7370a5754b7d92b92f3a62246ac9035110e67ecd4d9b86b4c737cc6fa9a62b1bf4bf4c6f8f06add34bfcb748671345e4f6499b9ac3286a68741f783f11f3a25629ecda2f27b217bcd69817f2f0a12ecb0e875b092a3f84d395785add268bc99489592f0a6b72d69d6e9345e246c9ec880d0bde19c44ad9a1d0c7220d487d91b512b26b4c8b488ef05ca665c8a796652c3a1fb43ad8eeb346a203478790812ab968d67d48f9d270268fad17d6e90ce2256c4ae9a2f346a4cdc1f183e5263a57fc8d989572c0a0ad40a493ed274a4ce489183cd05ca01dc70b922ab46b2574d1784c327b25ba42f7867112b6656cd78932712ae3cfc0a493ed346a14c42939323295649547949aa3079a0bc420b93a522aa495c7048e031e0609bc9e55a3592ba4f64cad895702925ba433885ef264e3cfcd789a2f098620344ad966531f658743f6875b25c20b94a2a9ab921ae01f49048e1f1c5638a4d1a8fb32c0a09aca989349269d6ae64ae8149101a6ae484a98c8b45f2564a4c93d9add219c44ad932927b20f341729a2f26326b744ac804d21ce6b0c187849524c201344ad82e5079a408ca758fb700fa5eaca8950e7a1ce5ba4d17996d0ce218e441a90fb281245a49a388f711e64c9cd9786f11f8e4b8caae87ed0ba63bdc7ee50e78c7220d487d9af112ae61fc15a90e7220e665c3ad92f728aa53ac986965f33763c1c09e91e11c76390c2145add92b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ac6398c7f2db23d9cd739a7519715ba6c1e994ab0534bfcc1496e932e225643a796cd2cae17ccc58980aa68b1bc49a25829a5fe5ba4c14880d0bde1fa43ab87592daa4bb4ab695ed22e6540c1559091236a602c95287fb0fea656c98793272bf245a4375914b228e3be4bbb8f3320be1f048048861220145ceb749829101a17bc3f4875b254a1ff4c4691732dd260a4d0d895912ba130cc0492ed101a17bc3f495ed1e1e1d64c05875b254a1ff4cad930f35e2255c155999734fe6e440a4853d2caa4c842f7930f32b60524d5b5321b1a63c0cd8d9ad11f4a384c1ac9635006e4c828b9c953095200ec14891d9025e6bc48b95321a642476ad5bc53d05566092c14d829356e6ebcd7896e9356e4f3cc14810312ae4bfc717958724da3ac29e7daf12dd260a4d5b93cf12ae570c4ae95a51d694e269c49b1e9d6b3ad499496e928ce130cc04804d02066474ac380871c3a38641eb83d5254254d43ad95ed1e1e3c0c17882db1e8e0dc482582970392472aa33c10335325dec3fe84a90076519c70c959d06aa6d0a9e7c957356e60a408196e912a66bc4ac3926d279e38bc75853cfb56e5ba44a9982902064ca44ab9af12b0e49b4c08917b279e31ac572929b16aa3e1c74596ed009a647466783d507ae386404390092b4a570c67b8df51be650146b391771a6a2574b28980912ae1994d7886390e9e6eec7ca977b22861fecdae9b3d05160a4c828923326da5c3ab28cc812ca24a8c3ac95ed2b6a3c3c56a927f211a5b64c4f92a72b366c7caea938b30ca32e41e69ba936716c7e69a895d1a8e40ecd8f5ab792b260a43a78809356e5982cc6c519331960a6b74982912be570cc9395e5324a3fc44208957266e58144ae814926b65c2cbfc98c109863ca40829255089a5e34c26926d37595c2eb749829324e257c4208ff12a2a595c4ac5829add24ca4c14970b30365fdc2549841273a1d6c93091d31e0d4e7699498292dd25c2c9ce981b2fee6104bd992f919723ad48bd803b09524f3c6358cf7199e0134b8382b522ee34d47958eb50076013440495632ef66adcbc687fd1e225fbc1aa92be9e573204951905b254e566c795926d2a22022c8008f031e22606416d813d2f86588cb3f4f2b95ca4a6c9e094052dd22b547958e8b19ee333cbb98d6722ee4ca469a8b6b342a65f46a297b1256a45b4c44903533f644b46af96fb2baa4e2cc3296d933a6496c7588b571ea55fde99496e930525c2c9ce981b009a0ad4bb7969730225f6493685f30be2567cab2966f2a2a53fcb6a97f70952581cb119669027a3c1cc6297412fcd606e4ac999310121d3c39488c52ac6606c75b943f2cae5decb66978d0be65db43fd91cd1ed23bc42d28f7733114e7656a8ae5253660a49e094051e563a2cb7696e92e164e740269b7d279e5efc640917b25464ca497c8cb920b66104bd98c6b19ee53a46a297731ace45dc69a8b6b32fa5ec484696d930ca4aa4acd92b5311240d4cfd912d1abe5becaea8ccf27156df64ab89292b4a19943a2976f30225f647be926d1006202cacf95652a2a667c44b9b7d0c4622bcb03938d20da3d7abdfd70b12ae5ba4404874f1d624bfa9cec95712525ba44ac88090e9e1ca4ab1981b355e50fc254803b273a5efaa74d6e912ae60a4994980929d212a4c20977ea9d35c2c49498292dd22564404874f0e52558cc0d9aaf287e12a401d939d2f7f5decbc687fd2f7e53a2a1fd76f287d5c2e97f93292e1660a4b74895d301261049ff90b309be136c26e9982a16712a48595643a15a581cb21570b92b22024b74874f356e4ca44ae980930520ac4254977b0ffa5c2c99484a9031a676cbbf570bae160104bbf570b89525c2c8a29074b0535ba4994895330520134d419ab12b2a0ad4918926d2a224024045924d226e1d6c3ac8e2f2bda07e48488f0f2bf25eacac39997375a3b14799810702124bdcaf882db049e474429d85352bce408cd7183712c9544dec14895335066ac48bd93cf2462202464092a32b2a0ad4026926d2a22022c67b8ccf18d65ba4bb98ae516aa3e1ca028d6722ee4ca469a9aa909562b54c509137377e5b64c4f92a72b364e3cc1495952462202402682b524da544404599a305de0bc4bd59055343e3eda9c7cd45271e567ca7f97b3256a622481a99fb225a357cb7d95d527166194c009538a71f33dc69a9177356245ec9e78c812546627c953959b355212acbb98d670fd61ff4a9c938b2baa5bec95c9889206a67ec8968d5f375a5ecaa9cd17b30ca32e4a9c938f228204ac8005137a01218e4ad0823b226e5594a8a9b031e2251e289bdaa9114e44dc4058803271a24a43328639264e6cbc8398fc7228e488c3dd885710ba58da918ccf73052565466782b512a66a0cd58917b279e31acb749773009a2b945aa8f87280a359c8bb93291a6a48c43ad874f19024a8cbd58e2f17723ed4ab2980715aa6284afc9bbf16d63cccb6c989f254e566cb16900920c25444082810702120f5cbd993fb0a7a5ed29fdcd45256a622481a99fb225a357cb7d95d52716619465c83cd30fe4e3cca495e6ac5b32046678c6b22ee3f743e5919b29da3e0463993c71912612c9c595d52a46622481a99fb225a357cb7d8d452c5a4fea7dad6e912a66a0c9188e2f0eb21d5cb6a97ab30526ac48bd93cf0e9e3204951875b19ee56546678c6b2ee6) (ReplayFast.packedGroup 6 0x31cc9e39ae7271657547688d3920b2335c6618cb9296661fc28c900125ee43bab3dd15d27023e94c54c4e1204549de8008ec525ee0b6cc0c915d2046143ca20522f9252202439490e92a161fc4a87980b0f921a64085962bac563f0c7f4922ea83b3af4c1492dd375e6514d3f92ed2cda24a49b589532b42156c0c099a118d661448bd817d02f233dc6b39177199e0134572929b16aa3e1c745940517c6667ca0e875b2bda3204786935f0ba64a8c7628ad50fce49fc93b8fdd0f72587c8b687c90f8a5f4cb6c989f254e62a4ccf875b1252208cc8999872d0a59ecc6a58a99a6a4bdc16d959b27023ea465c9865271657547688d3920b2335c66193c716d66762cd0c8b30e8a668296eda7f125260a49b589532b426514136817d02f215442ab8ebd25da0ac405692dd115a22cc25598a90eb657b4786935f0ba63b1497b87e705b61ee48ae938106e213849779023307e3e94b2d9764b15360a49b58b55280a2b945f198a930de2b5493f58a9b0524dac4a992dd115a34d4ca28cf725da45dc6678ebd22f62f8c572929b16aa3e1c7bf8e8b2dda5f4c4598c6b2c12060425598a930522f8c572929b26d62d547c38f7f1d165bb4be996091a6a6514d3f92ed2cda24a467b855b1ace45dc6678ebd009a0ac4056940510121ca446290e9355e1fc456a921f2a1e62ac852927f0206416cc3792a718e6566cb1793772efe3512c54cc812db2627c953959b176e69fcb36892922f205f40bc855b1ace02b4a028c73278e6b9c9c595d51da234e482c8cd71986331465c97e5079a3ea428c82e52de641341d887cd2bde5fd40859ba115aa5a2cc54504d879a01dc03e94eba0024bdca7552ddb0522f8c572929b26d62d547c38e8b2dda5f4c7bf994534fe4bb4b36892912a6568475e917b02fa05e40c08cf70ab6359c8bb8ccf280a667ca0e875b0e8a1d5c3ac95ed19026dc463597691e1a4d7c2e996d91d8a2b543f38f49313e49fcb428fdd0f724a9cc3787c90f8a31cc9e39ae72716575479899131a6a3b4497b82db25ba34e2c89c9530c36208c75c889f22d21b943739912b28b60a415880ad1fcd5076a0388c5354d4e2647e88352cea6d0296ed0592702335c7d492dcafeb0ac4ac3959324da5fd2b74d6e912a569fe75e917b25da60a4056895d22ee333c158828f1fbe05f40bc8fe70aa2155cc588d6719ee2b9494d936b16aa3e1c7458be307c669fc28d89572dda3dfcbe993891d7a60a415880ad12ba0a3c7ef817d02f269fc4ab851b07c64bb40c08fe70aa2155c0f698b109864c3c026936b283a4c9cca2904d0eb663acac997cf2006385c76282f1310e3d1c91c936d31e664ea9c4cd352712146c4ae83e322c615442ab828f261e02b4404874f0fe257a482687fd2b0e676c0838f3b260267829c4cc8136e26514936904d31d660443ad87592b265f3c63596d9313e4a9cacd93891e1a385cada9242a7133acc7628cb924b2619427b9388a6031284b0a57cf8a3605f40bc85510aae07b414784c3009a0ac4056960509d2543c92c949132d651e47a3807531e65f3c7d258eb92ba0f8c2a88557015a039479d84e924b26374a3c504d92ba0f8c14780ad255e676caf493ff09d24964a3c98dd01ca3faaca2c95d07c6130c987804d056202b4ac399a32962651408281071e760bc4177961528f241341b884a131d54c9e4a988ad0c3620243a787f12f9a6eec3fd88c90eea6414b74d1470dca3fa48e05a7f92ba0f8c2619b4f34fe5ba275ed829056202b475e8c7f25da60a49938959353231ac5f18ae525364dac5aa8f871d16501456a927f22da5f4cb6c985136b21d3c40487f10ffa45dc66789bb12a60ac4056826d260260a405692ed12b24c9c2ad874f10121fc43fe826d33b64dac4a9818137761fecbfd8f5d0aa2155c9c1895d29361b94af4868b209225643a79bbb0ff65f34cc288c912d6451c48a8847252541261f1851b21ae5dfcc4284ab0942087c44d914311924124a50530192ae2ee488594c918e64a9c644930127163d9cacc8cb9214a5f24d169269218a5b1a980c957015a25642ad874f10121fc43fe826d33b606047ae9177199e33dc6b389bb05625754798930122e22314d1087292eda58dccd98d352c194c064ab817d0302156c6b389bb05622574c2798ed28e651e498080892e3e503cdbc84ab363e435c16d84e325dd3af61478fdeac1b3afcc748fdd1a8a1f2c8529376ae3f25740a4853d22be550cb8f549bb0524dac4a992ed264e156c4ac874f10123d749c1895d015a1fc43fe826d33b606043fd97fb2bd23be4bad949b2c1a3aacbb4560d92a6186c48697cd330a5d6ca4d960d105e3af277cc3e30a36435cbbf9885095604d410f9bab23ed3af675e8694a707256439493832ed96abe3948809355d57e66a296faa64f60a405682b11fcd566694e959935cd5326c4f94c92b3345acacc530f815a0f540849586b2b757b49bc5503aada5eda8b9c1b5036e48e2b6ac2e50a3242641df8f132da955b61d983b912d146263e087bb24da4622d06c95b05ca0f34d0652ed92b660a415880ad34660e241c59479051e3f7ab6ad5e729396e1e0a4954327a55bc64ad9a2d12ba0f8c90199db21ae42b472d8f07027e479cb039b7928fe5bc2bced79d370e355a9bbd6c329da4dda768cd351da16976acd9a5cb0171a7c35087b8b4eb)) (q (ReplayFast.packedGroup 6 0x54f47ce5203b0523af4b8e98e9269a69fcc4a9ba72922256c4ae83e30aa2155c261953d079a3e740a292391cf213a49b683b7240563a64ae8f9b1d795c760f680ad3052512a8ccc44b272d48ee0fc82ab12b654cccd0817d1f52456491d4ebdb4fe3af44ac874f12b223148cc85fb2e393af6c1480ad34fe256440b8ebd0e9e63a44ab96f12cae17ec3f887fd2902255c4ae89bb31da022429e8149309e0ac4136947907c6676c8aa90d72c855bc6c74895730523af44ac948112b60f344ae853d0e9e02b40c0817902fa09b47d496f0b197599479658e9b0520ac405698e930524dac4a98ebd0ab625643a79a7f2dde632cb2b85ed0302616c05688170fe21ff413699db12ba0f8c2fb9ba12b6a17f4d4c8c6b19ee359cdcd84e109d257a477c977f22c61a2c25589c51e0e503c7d795430d0e662adcdcd3530524dac5aa948b1f223a2cc28917734fe17544ae80ad12b2205c63f8ccf17c66e6cbe99b592db24b7465c905b254e566cd8f95d527166194b3096c2b1d30a3c7ef52dd8f2a1464ad387bcb19760a415880ad31960a3c7ef56ef8bd25c72b6ac3b72da9632e4ad8ebd015a69fc0bc817d04da632c04096ef01ce450a75ed829056202b47f352edacca56d2cd0c179040254cad3fd829056202b4d3f828f1fbd651620f915cb4ff60a49b5895334fe65142ad8181334231ac0be817925da33dc8bb8ccf1d7a2b945aa8f8725360ac40568be322f6614496e8957177251bcbe9960931d21d3c3ab875919025b64c4f92a727124b54afc96051ace45dc6678953280a22b485f8823113e21a46a29277197261949c595d51e624ad4c44903533f644b46af97eb20b2335c661910b278d57e6afc95872b2649b480496871fb94b569769a7f328a60a4c7487570eb24e243a78ebd25ba4dac4a9855b030266840bc80ad25aa1d6c75e982912ae6ebc97699450aa2156cd3f804d26d6254c056861b115a208c44f9169330e230cadb96e923125fd4d0198d5020e0394cc052d5abf25a1cbfa55f9a5da45dc6678ebd22f631acc28982917c62b949b58b551f0e4a6ca3797d32c123204b6c989f254e33dc69a959b12ae6ebc5dc9405020a5ecc88595f8ad0f4bb48bb8ccf1d7a45ec635985130522f8c572936b16aa3e1c94d946f2fa6582464096d9313e4a9c67b8d352b36255cdd78bb934fe50143e594ed221657e669a8c6b19ee156c6b38c73278e6b9c9c595d51da2548c69c988920b240d466b99fb198644b465c8d5f30fe3accafc59819f4a6604b4355b78ff61b9cadb58e9b0524dac4a99a7f328a156c0c099a118d661445f18ae516aa3e1c94d92dd28de5f4cb048bb912ae3af48bd817d02f24bb467b8d670aa2155c8bb8ccf261e5014ccf88ad1a6a63a4b02891b24ee32e482d92a72b364b54489891b1246254c4568d3515ca2d547c3929b28de5f4c5dc895719ee359c8bb8ccf1f2a23149bd910b2c6e3c6cb4c8865221e47ea96acc812db261949c595d51da234e482c8cd71986442c9e358e9b0524dac4a999450ab60604d3f999f115a34d425599a118d661445f18ae516aa3e1c94d92dd28de5f4cb048ebd12ae6ebc0be817925da155c4dd9177261e0134056940531d24b548c497f52922041408397b320d249b4ac290011d8a4bdccaf82db303212c4b259022a0d334d4c148cf725da45dc6678ebd22f631acc288be315ca4dac5aa8f87253651bcbe9960919025b64c4f92a72b36255cdd78bb90ab6359c2a88557137669fc987804d056250147ee910b201231cc9e398ed35ce35149c592b52baa5bec6af912d20d240d4cfd84f509d6138cb4391cf1f4a41941708e7d377210ba8fdd38b23f549de7d4987f2c254b56c14936b12a665142ad818134fe667c4568d3519ee4bb48bb8ccf1d7a45eccd08c6b30a22f8c5728b551f0e4a6c96e946f2fa6582464096d9313e4a9cacd88a7116212ac4ab9baf02fa05e42a88557009a02b4a0287c90f96466ca7692d524da3f1cac294ff1e3649da96ac9530ab6667c4568d3515ca2d547c3929b28de5f4c5dc8957334231ac67b8d670fe22b5488590a5278e5a64661938b19ae575482c95231a725e3c96a92d324ea2dacba358e995ca2d547c3929b28de5f4c5dc895719ee359c667895310121ca44629a1d21d21fc488593992c6e429463998e920b658bc6a292a72b364dda96ed82926d6254cd3f99450ab60604cd0817d02f23af497695a112524b74dd7941d115a12acb36875b2bda3c349af85d31d8a4bdc3f382db2cf61ee2b36d82926d6254ca0e88ad114e12ac75e92dd375e6514d3f92ed2cda24a42ad8181334205f40bc8d67009a2d5415880ad15ca2f8c91794b31d7a45ecc14936b12a669fcca2855b030266846359851015a0ac4976804d25ba5074453922f19024a8c45684ab375e24a40be81790aa2155c5aa940517c6602c8cd8c811a6a59b46358cf71ace45dc6678ae525363e1c74587b10fe22b54852927f20b645b495397d32b365b64c32938b2baa3b4469c905919ae330c9e38b6b33b1602e90f950f0216041cc05926d2b0a49dac05c7c912521fc43dc980b0d3258aaa59d1892fea042c0829ba115aa52cc936958520023b1497b82db303262a49c054b39a6a33dc8bb8ccf22f631acc288c8125464a6c7c38e8b280a49fc8b697d32db2627c953959b2d161fc43fe8b6b33b2) (q (ReplayFast.packedGroup 6 0x5f4cb04909122764e1464096d9313e4a9c78286111e1e359c713999f10ba1d6c5b58d593696535463993c735ce4e2caea8f31256a622481a99fb225a357cb7d97eb1a6a41644868cd710aa330c1738cb91f524b34ae38f02aa1769fc9b695a1101a57f4c74971d27123af4ccb950b20be1ee4ad58e991e1a17a4bdc980f0fd21ff43c8878f214a1d6cd678b5502ce00ec254930506796b3eafe9177199e4db463598511d7a45ec64092a320b64a9cc1499972b4207e4b58971d25ee69fcbb3880d2c3e4a3467b8be31f2251bcbe996d930ca4e2caea8f31359e22b425580ad051e520428d95e921de51e2d67cf911ace2f8cd6790bf1046186c42a886316d63514da592b529aa6224c2c5acf9f22359c5f18d351da234e482c8cd719864f1ca6a8b6b369556aeafe982926da5684d3f880d31d20aac75e8f051e1e56ac01d9acf215d56aed3f982926da568440695fd03f25ac4c748f051e1e5c74ad58c6b30a23af48bd950b19024a8c82f87cd27125d9cb0f928d19ee359cccb9177199e2f8c5aa8f9128de5f4cb6c989f254e56dc45684ab1a6a566c8268cb930ca4e2caea8ed11a72416466b8cc3278e53545b59b4aadc71e3cb7156e980766b3a9c2c74f270943be16d90eea09b3ea41e6904d331956de7828611227642448b48e272b6e230cb7455a1b0524dacad05acf89526b3aad0c9572bfa5c74d3f89532b422034ce297b931d23c129b6d5fd34fe2034c0855fdb0524dac4ad8ebd305257f415581f926da66ac28c99e9332e0f34172953309565c848ac838907163ea4a3c9a1f25ee66840a184e9304a52747d2920924760cea8acc95b05ca0f3428c9159260e541497b949caa6754cc75e99972bfa256cd1984f326063ea291dc0bb01923f7aa99c95b33560b941e698291d7a665c28c95fd03f25ac4155895334fe2034b8e99a12a6648ecae88fa91f3a060448d9159260e5414788830d07de45a444f961126264bd49c088c32cea3a6429d9a3f272a52ec3e79aab2da967a6c1495fd0556254cd3f880d2e3a1d144598f9b2326567c7f1591798d65a64c8b570d977251bcb869b34b35760a4afe8ebd12b6254cb8e88ad26da69fccd59997079a67a47878f9d1f526c2acf4c95b03f25ac4cf482e5079a665c2a88557115a0aac4068f491d363a5c7888757239a5574c2d8f9d1f36567cad68de70286378c9a69633362e683420f833b01925b5cda984e927be417a7a4c95b079a208c406940132b63c342e8905f0fd21d6c0408f48b3575c74411982903f25ac4155953303023e6cb088757335648eacf4c823101a1d14cf494210bd2464acd5d67533554db64a99a7f1d7a2034b8e85d512525684ce294010fda4b848c9936d1e1a19a4c4a91a90fd21d6c7a4c95b05ca5154da955fd92a669fc75e880d2e3a255c2ea89292b426714a00936d1e1a19a4afe9b25312a46a47a48f091e266d4a9b6d5ed0fd16d4e4ad83cd0a320b94b6b9a8724120e241e09a1f1e0d4c4e4ad82e5332e05e4a068fa91f3a1d6caf683ef26253e6e0bf8181333d4c4e9c098d6a2ab58d406c4ff38dda1bd44b558e98bda4b8ab8ed71d0aa2155c4dd9a7f101a3af44ae84c307c663a44ab82ab029214f47f9915f31a6455480493131d7a63a44ab82ab2e3a26ec4ae84c307c63e6cda95313808a2574aab949112ae60443df87cd262600dc8ed81d726da0f2478e8353266563a6c149a7f101a257475e98e930223acc92e803b09526b3c85782ab30525c74d3f8ebd1d660a440b3895d07c615442ab84c3215e4d34afb942300763b64a70936ca847508cb0291e7035650bad67d59f016243543f6900105b66b3a759c0ad30525c7475989bb051e401a759d71d1d7a665c4ae83e30aa2155c261817904da09dc759915f3296555c03a91429d6760a4d3f8ebd12ba63a4b8e855b101a60440bc8eb3197209dc1368181251a2d547c88e8b2f724bb4635985122ee40ec1f184c3199e2f8cb7697d32c12416c95391731dc64c9cc3795e927a64424bd85173b1d245dc667982934fe3af44ae971d0ab62034c0881791d6632e4635985117c64a345aa8f911d165bb4be9960920b64a9c13b826d13560604bdc92ed22f617541f185510aae130c3dc91730baa20343dc9491364a4ef48bb8ccf302231acc28928d16aa3e4474596ed2fa6582482d92a712a65ee467b8d6712ba480c3a787570eb257b464097692db261949c595d51e626c7c87c96a927623ccc7848e791e26555cc4c90d6a2e7480ca48947920021d3c3ab87592bda4964bb484e922e659748f492391e8e48d42269557034a4f94a20532798d645dc67b8d671a8e333cb4c938b2baa3cc495a9b1f31124c9cc2cd035278e6164cfd520392a662548cd928d16aa3e4474596ed2fa62034c088c6b2f7245dc67b8d67199e1fa42f6985b1a6a566cd8f95d527165a64c3797b116d66d2a759d9970a320f341728eb31f5201dcad383b10f9a6252a11c5d5374e508ca488f331cf163a605698e912b625741f198292e3a15442ab89bb34fe203475e84c3269a480cb0298c12416480c75e960531d25c742a8855734fe1d14a05946904d2256c4ae83e309865bc40a291e72aae4b6c96c803727fd51a6c14971d13760a3c143520b879a0b94b789a0d028a482c91c91e726b61044a48844d2aae4db48ae907d06a60edca3456f192b6) (ReplayFast.packedGroup 6 0xbc40a493a528f23ca48919ad100ee385cb90840d35ad45864af883522c138464ad82e534fe257c1e689ab030205fc4a98959343a1d3c056895d051e14b40408fd128a6381c7ac8e2921ae384441595b3310a1a443438219042251d48d74e11b30a22642559386adfb31cc7b38c89255661dcacd8cc3256a5f2495e9b0f1d3e40d4d2296fc9c0b00dc19d8e051c21425e4a988b303021d140bf9a7f12be667c4ae889b2c0e6b84421909722d63c8cae187f912ae500c0a49815375e604493694ff2b0a435cb5994789e4745acd3f895f199e254c459982903021d140bf999f12ba5c8c81d8d471136581c69a9ae11086425c6b38b5529162f8c65d8f2319023ae4da78cf733e22b545729baf2dca3e44a0293d31d1649fc94b916d2fa64a64db8905b284e60a4d3f8181135605fc4a9895f11661d14b91999f1e4645ac75c895b35c2425c42199f1015a6ebcd9f826d261e19ac48f9323015a25741e682e533b64ffc7fd85410a6e129419c84a1331d509e5dc94d5338261dc661942716d63e62b59c2f123c96056a0098149d73320465d9a7f12be333c4a988b3305206043a2817f333e2574b91903b1a8e34d4d708843212e359c5aa948b17c6255c5db95c119ee2b547c88e8b1efe5bb4be99b7120b667c4572940524fe61bcce092ab30ee566c66192b5284e4af481a9289225a1a4c3488d5f1d725becaea8b6b27165accc4d59f1a8025872791ccbb12b645acd3f895f199e254c459982903021d140bf999f12ba5c8c81d8d471136581c69a9ae11086425c7918d6713562d54a458be3015a23044648b6b33e23fdcba88e8b2e1a22cc0c0817f34fe257c3a2889b0eea232446080ad1012667c4ae972335c226ac335891f2b826e9c991921f0f7223cc80485d32b263cb481381030b2e1fdc86b8fd505ca56cab86c95717725c34a739b4f2fa633dcb5e8ae534b62b54a0294d51f32582c63a905b2ea669769539a5ca2d72564d4c982922d609b40c08953116669fc4af8f2302fe1d1444d895911822324cf88b5529162dacd708ff72ea23a2c94b80ad101231fc667999f12ba5c8c81d8d472c0e34d442190971ace26ac5f1895b197653d467b96bd15ca2b54d16940524fe45b4be9929936b2416c953959b256a4af481a9289225a357cb7d95d527166704ced986f33b2435c0a498e716fa6934b4f93c331922ee40d390aaab8357044af516b92b26a64c14818112a622ccd3f895f1e4605fc3a2889b12b2230446499f116aa522c5b59ae11fee5d44745916b015a31fc667999f12ba5c8c81d8d471a6a210c84b8d6713562f8c65d8cf72d7a2b9456a9405371655c4951916d20b65f4c953959b1f2e5becaea938b33826cfcc3759f192a667c4cf591a50cae6e9274ed2892069654e4af81ef274a654c8d74ff796aa6d2ad2dcb7d27a6069cd2d4ff39fe63fda9b6c513243965162119944aa1750ccac794caac5358a4a10571d815a401aa47d48f1f2157f66b3912cb4ff60a4d3f936b12a569fed3f95fd101a63a4b8e950b14064db474e8e9b0eae20dc914999b2aba1e3c2fc905ea6db542cc148cf734fe57f49b695a12e3a20340fc96b1055645dc75e8ccf1e0a3a642f495cf301e5af43f487c523361ff43c887950f1e42943ad8ed1215e5c1cb744ed198d661448bd8c812546416c95389292c0a4a34c1482ab17c62d547c8946f2fa65b64c32938b2baa3cc476884ab24c202b414790c52bd2584a768cb551f2224a4489891b1ace2f8c76899131e725202c89c8230c362154c8992149da334d47688d3920b2335c66193c729aa2dacda54f05ae3a542c494960534fe60a49b695a1101a57f40fc96b131d25d9c1558ebd22f6665c6678f051e1e473cd3f982926da568440695fd03f25ac4c748f051e1e5c74a858929123633dc1558ebd332e333c5f193852dd242ba9c2d19b0f9a31acc28917b212244ec9c28c8125463c14787928d1ace45dc5aa95b71f2222b4255946f1a6a4134be98cb92db2416cc3292a72716566caea8ed11a72416466b8cc3278e53545b59b4aa39f417c80498d32246473c6a2813d1c4e2d54b7490ae9c4f40246359851101a63a4848913b270a32049518f051e1e24a448d9605251a33dc6b3917717c63e44a3797d32db2627c9538e27115a34d4d738b6b36956b9e8438c73278e6b9c966979c9c4f31ac848913b270a32045f1928d1f2251bcbe996d91e0a3c3cb028d671c4e216c5b58d593696421c63993c735ce4e2caea8f31256a622481a99fb225a357cbf59059259a335ab09d9db1e0d4b366618cb91f524b34b095087a9aa0944b45550bb4fe2034afe98e92e3a542c74e8e9b0eae20dc39390872dc6666aa85d82934fe57f467b936d2b4220340fc96b131d20aac75e99972e3a2f8ca8590090ba21754c698f051e1e4e24b7490aea7131744848913b270a3c147878d450baa40249c49767101a587c6b3917b22ee333c5aa908522f631acc28928d16aa3e44a3797d32c12424489d938519025b64c4f8f051e1e35149c48d670f9a56dc45684ab16d634d48269b4b19725354c3293c7322e330cd175085a10a571c45684ab2b5632e47d483cd209a4b34af794eaab5731acc28928d1f2251bcbe9960919025b64c4f92a71a6a566cc32938b2baa3b4469c905919ae330c9e394d516d66d2aae3d17b18d661449468f9128de)))) (q (q (ReplayFast.packedGroup 6 0x3844c1483e707ca435499d530fab824cdcd3f8e1112ad3dfeae08b5512a669fcc148be31efe4c3c155895f11fa4cdc4ae975702923fbc33581e1224640248e4867712b21d3c6a3948b07c2275481d8d672c6e581c8f58b6b29226d2cb1495752ea231ac69a946f29ce5f4cdac8cf712b2409480a87cb214a421c82d96fcaaeb6614aba97c722754c3e4ae95c1266e60a41f283e721aa69fc7bf81491c225adcb02933b85563f8cd1997b51c2e51e27bfda7f12ae570499b8e10adef0dccb7b511390566612708c95f123e5adaae0d5c130523844a4055c1b4fe257c4ab891f2d6e210c420866b2b86256c99195c122263dfc8b0895d05ca4cec6b3889333e24c3cb7f533bb4fe255cae18cbb1efe45ec4af933b1eb238e46359a7f12be254c4ab95c312b60b947bf933b123e5adc4218841222634d43359323197657045db916112ba40ec6a38cf7199e2d54a45982917c620243a790972d7a3d7456a8e8b15ca4c3cb76940524fe5bfcbe9986f1ace582463996992bea416cb17987722766a6c6618b6b1d7e626c93d8ee135893d6664092a320b638e4635895312b60b941e6891f2d6e210c42095c111ee23cc8898d3522c2257481d8d4719ee333c5aa948b30522f8c7ac95ed0ba62dac7c89b4b1d165bb4be996d930ca61dc66193c730de5ec45be8b7f28525a7c9e194530cbe3f1c84c87bc9c7369fc4af89572b86256c17283cd123e444c335932322c225747bf84c31c2202b4158804d1c720a3c04095e932666a5ab7fc0ad12b60f34d3f895f37126dfcb7f855900fa6b948cc9a2c9eff3844c1480ad1efe0aac7f14f7fb4fe257c4ab891f12b220243a787e930522f8c67b80ad2cce2edc5aa948b15aa3e4474596ed2fa63dfcdac95c31976416cb5b884310825004a028ae524fe61bc7568ebf22c2351c4ae903b222634d4158895b2b824b84708960312be255cae1895b05ca247c4ac880916aa522c7c88e8b2dda5f4c63f927f30de620c65d8f671efe6d6482d95c111ee23cc8898d350cd64c8cb5b8bb722c2257481d8d47199e483486c8b6b31f2359c25a8895092a3d442138f33026a48d4344969ab1f3333c5aa895330ee6a6cc7c560398d65bf46b396ff089e11447db8fd09d5b257c48f96b710862104a008ae512a63cb489d8eab1d5a570c65d8f6712be570447b88f3123e444c69a866b12b64c8cb5b92e115aa2564404916112ba40ec6a38ccf05ca483463596fd1ace2234b7f8495089e11442138135237e580cd169612a41b31fc4ac8b5512a61fdc906888f1192359c5b5958b31f261dad4dcccf349a4f0ca2f9a9b34b95bf663f8ccf2df94e96572940528893fc61589b22a12f2d547c85a5db0ca6972708da7f1c22570c4ab917712be333c84b817916aa45847f8895d274a130cda78e051056210480d99531bde01141b99ad125c2603cc1e947920023e3ad68cdef006e0dcc999875b200267c4c1e5953b4fe257c99d917b199e570c8bb8ff11c0a20ac420901b19024a8c69a8cf712ae45844ae84c3369e60a40be88fd32a6052481d8d4718d605fc6b389ab17c66b44a239605295609dc33b95ed31962b94dd798a134b62b54a028f8721ae6efca6a91e52db24f1ca4882f1313e4a748c4947930ee5614661926d214a1fc2a23da7f22c22574261895f12ae60a4d6885410a6e52ac33b98cb261e6ebc056944721ae4d2c14993972882579cd078f1ea03734d467b895734fe45844ae84c3369e40ec6a3895f267631acc14817f1ace26ac5f180ad20365af456a8cb915ca6284d2d8f91280a6efca6a96092d32416cd2e4e05b4fe570c4ab916112ba130c0be895f11fa654c0a489ab2d6e5d5c92a912305e2022ca3c53a5b4fe45844ae903b1a8e38444af8ff12b862ee44ab9177199e425c99d8c6b305205fc6b38b5517c6256463f93a51c0a20ac4208d3519ee5af457298a115aa50147c39bbf22166d64b6c94c9254e566c95a92bd206a4a248968d5f2df657549c58b6b34e938163a7895712ba0524d3f895f11fa26ac0c0817f03c25d5c88893a7224612acd6889ab2c6a00dc70282db28f2384cad453a5a5c2599a708da7f22c2351c4ae895f1976256c6679097267631acc14817f1ace2d54a458be305ca38448bd903b19ee4e944158841108634d4a9d973120363204951905b1ff614c41ca95c119c64a9cacd92b5257a40d4944912d1abe5becaea938b30ca5b64be98f9128dd3feed3f895f10862104415916112ba130c4ad82e5079a26ac0bc8ffb3196599440685e933e23c3433b85d123521d6ca3c9ab924125154178845127d249543de4ffb92ba130cda79baf015a3fec25284a1286e37bca2a983d20015cc6d3f895f212e458470893a51056256c0c095f4aa77256cd3f953b2e6251e429895c127c2255a80dda7f22c225740a484c3369e0b944af83cd135606043a780ad2d7a6ebc80d895d09861294a3f84a10eea50dc90f945529fe0d4c92a501bae423fec78390d70a4e479480d9437069a505a7fdd7211ff53d66d3f895f267645ec64092a320b634d467b8ccf18d6522cc148be333e22b94a028f871d165bb4be996d930ca61dc66193c730de2b5493f55f592be255c335891f264657048b0895d05ca0f34056828f01021a44afa8e071eb263c29d2c95d0986256c17283cd02fa26acd3f895f2d6e581448f925512ae) (q (ReplayFast.packedGroup 6 0x32e44ad8cf720b66e14acd95d51e625bec82c92b919c63394abd98890fb2458481a5855806e0dccc2a4e89ae9e5e9c744527daabe60ea744d8211dc951c6404873d0ff21fc2b69c95f0ab60a3cb6981ed28e15e86da597a0a8e351c413f5407a80e3a72c29d17730a53a768c58fcea4ff3edcac35903a802640a752d2a32c123a8475293712eb9612e63f9883309557367508ea523025732a24d1812de54dbeb62936f2e793dee79e8f7ab027059cc094f75b3824f1482d97a719ae6e147ba9448b03b607484757a1a78a5cf6cd69b51b6a25cf4bd051ef809647ba8c0cea1361e4602b40c1ed2d0142f665c97e119ae6e1485e8f30ad735ae466b595b915a208cd549b0736121d5ccad56afa71660848bb96ae9e63575479850bd997242f2c4ecbb912ae422c8b75597a7163b92798cf312b2d612e63f895930964a9cc4e93c49eff31fc4ac97a91efd44a694691951d165ec4894927ea7fb548c9fe8e9caffb4e2c66b95d520b25ff2772d59b2baa3a8a74ed889255667ec81a556baad64ff46a2994120763a72913d2271dc94a2e8a6989f2516566c65d92b522ee3a22acbd59724f9512682c8f312ad75fac95c92bd206a4a24955956b2bf944c68989448a4fb34d4987516da2ee45b2751d6fb2a463a7285ed0bd1d4649f2987d3fd328262249879034a2c353b48b057e198fe5f8274ed2bd25563a7285eccb912b6416485e927d98fe49f44ac5091913e226c3ac9090a61f67ec95595fd207635149dd58d392ae07e415598d2affb5bec9dd8d5b257257f4bfe4f7fa29a6274baa528ba29a5e9cba7982125156246bd3989d28915abe65d97a6ad830bbc73e5b9192ae255415581f912ba130cdc899fd28f25b02bfed7ad250e40d2c09c181330a254aba7cccf2e9d4a2eacd95d5251550aeb7d92aaab2f5fac95c9889206a67ecacb92aa9d134e2cc4495d51d1240d2945d6fb2a464a2c955942a9d135bec8b0d2ab33f55b6e3a296da9d2b257c74a91609fe325540bc8ff0a91f4a34a478954b19b255494d98ccabfb3584afe528b9abe4a2a955cd5f2bf94b5e69c92d6ac5f31d4b1757ad9ace5eb2c44cd6731114af66b392bca50f359c943589fb13e4aaaba7d74f2555416e82d92aaa54f627c953584bae9e4a9a954d89f255145b6ba792a8a4ff49fc8b657b1af6245b2baad755309554aebaa8cc4af935f246625a4bb4962542a2bd45712bd570eae1895eb4c7698ca954e8d9d1a3a22c30cde930c155c68ca8b6b250255c4c098954b6b34a64dac5445afa65bd4dac5813b02644a4a22532390125be43f45a45b48a5752c6fc51f03ce0f8cc865391895e0e149c853f7892a3efc9fb503987c64ffa8d3c2e12e9157068f58e69241169464af883134a1540e16f9502a4ab130c92a5b23883e0d129f6c957055a2554dc993ed098601340a4817923ea3eec78157598e965d628cad19512a950560bf9414a68b20549a24e319c626c8ac31c95f30c646cad20c95f123e6904ae053b992be20ac8d959439be2650ad22da452715618e50791aea5a34f044a959e5a0b2679496852fb905e4bea968d2d130c56086c109b84b6f76dec9dc5797a8b25e5adcccba316aa2edc893895712a66e64a445b6f8266146c7119b6f2f25650e6f699429fd33fa48a34f71a92247b2914c79724513c56af39702a56f205c95b52a187c24522a18c67f2761515e81994569c2337b46f79b1aa83f507c4ab5391889612849c851f592b20bc41868f46b6332564d8c8f06b25f247cc4a524180fe09941de9240ad3b1254b4e59bdb37a2562cb0d0d732c23c1aa58c959009a668ca58992e9f275864ae44f8997462d547c88bab12a651147c496c528b22e8c7c996c52f2f4ebcb455b8db61e6e32aa5c167051a04cc254954b2f2d6d9e1469b66a2fb3bd48005b898ab66e22c6ad8d50f715e5e14681330a3607b497b97971c466dbedb7813122fa6212dc4c3e93711698e24a830f05c20db41a25239a3d6275491c51a98ba646a28b0ce990cfe40c2d3fce672e053e7e1ab835501e9517e64096d8a1670f8c0f6851b02660a3485952719ede0ceadcac1eb27464ce4dca50b39c4642ca9a1cc7f12b25f4cb6c934330ca5b14938945eaaa362b4aa88f9eafc35f8466156b9ad72330aa38c389071651c2ae1cf2d370544d66af9134af1f34ecbc75597a076565a93ed05933ae55ec93e9274ab83257c48f91aeb05360a4ae081672b860aac0568fe2ab87570cd3f9160ab8769fc4ab95c334c6256c8fa9a7f12be255c33595c1123e4be47088841108650c46f98df500fa1d149fc88f325423c544ad9895374e5004d9283c11ee2469c81c87daa54302b4158804d1f6e4a84a585431b4fe257c708933723ea57044ad89570cd650c448f895d0522637c99197fd015a5abac6fc4c31bde37dc02681670562637a708da7f1c22255ad31d1f52b82256c3a7895d098669fc4af89570cd60a440b39431123e38444049337015a4c8c158804d2d5e698cc6f8df72ff947d68fa9a7f22c144d6a919134a3eb69fc4ab95c312b225744ab9a7f12be1d3c4ad880929ea19ac708933728625704148803b09520b947ae891f2b3e529c8fa932331216dd62199b74ab835704d3f9160ab8369fcae0933712be3dfc98789572d6e0aac4ae8149332e426a987da7f2b862574ae0930f029269fc99b96b72c0a) (ReplayFast.packedGroup 6 0x17bc7ef5a77834a06a48f25a2d92be07bc0f091031fa3247c4ab537f89565b2abc8d1112f2212ac45682e12e0550b64ae84c3369d3e3631c8f392e393a564af883521f63a543408f8cb48307bc0f09a4112ad51463fc873d0fe1505624a99e0a8cb247ca3253f1b2ca3edab75c0b121815c76147971ca8cb40ac8d75b4db69a62c44a85b4db69a51944ac8951051e5bac9f894a9282a2572b75c95703c25baa9e8d1b31eaa4f42a32db4d12be05fc3a78951051e02b499f895727e25194a285b4d82fe4f044a9969f16fe2df4d8e9589349e156c2a98559090611c423e895f369a1d3c4a8828f015a599c7ae92e1285a257cb3392e10e9e3d744a880ad051e247c9bf895b1fa20ac4d1694a134ee1494c319387322150b64ab82ab285a69a4b4696cd21f63cb471c895d36c26e1ab9bc8090e9e257cdad98e9256e570ada6c951369a49b44ac855b12be11f423884870ab2154c0bf93c112a65a7c93d8b7f16fa6c740ec9589349a0a3c05682b1009a5cdc1ea909d1e6625a493f895b0102438c4ab90ab1dc21ef4c9f93711d9262fc91a9a77232549fe02699711f82699c3de90ab12ad6d362438959369a52442ad895f08fa121c93d9a4d12a249fca48895f2782254c41a9601123657ac29895691bea3964b459847273149fe4ae948505de0bc486a93d33762255c48f9ba724fd55a693d828f2782254cd2793d326e265e4ab49b2512ad55665d195589bc337846f49624a183254486098b112a9401eacf85ef28955bae0bf96eaa18325643a790c125c2503640487f0a1834c8c724895112b21d3c05681ed051e202486096ef31d2255487c940d200d43064a89829174643044ac8ad5251a4a3cd4c8c6b22ee4c8c724874f015a2f8c0f6828f19ee2b94a028e3933b64654cca94452fa6594cd269a911972333cca88955200e42c48ef81811f362d547c491131a8e3d9c5b5973f2179594eb638f0712aa31fc4ac90c1353231ac9918be312a260a45d18ad5251a4a3c5729405232a6654be996d9288a45dc724874f015a07b41478cf7200e42c40c09479281a3e6c4a98f892f9a444c99b895d1a8e4f145b582ed229a594c9549b992ee254acc298f3120b2333c66b4e4992aa22b44a8936b12a543064aa8951015a256c4a883cd30520a3cd48808103da147c9918959248e4304a31948ca18315442ab895b12a20f34c14828f352202040f6985f2c42147c3a7838909d213cc860945d228657d44a98fa91c920b7cd108e2d24122574aa184af2ad9518e9028e072b06518a991c95112b21d3c84c932310125eac97d828f12b60204d08986ea5f74bec888882d2a2a1fa2991c74f0c7a1b4cb6693229dbf19f476f509992a225644aa975b2f1a5a9497f5181ad324604c3252d197464b428c0d181304547be7d2945aaab35e9cae69b0ea61700ec9859558b25b3f74c9687beb6f70954dbd8956af2f66b4bcb5bb7b76e04c4c425a299056541c8894f5592be247c7aa544392be1a148d954d792ae422c5dc8ba325364a3ca5e94d6a78f6654a225909b0520a3c04099ef123e64249e38e3d0a62510a9e3d82901020a3c0f7990933de247c9dc5909b0520a3c040891f026214b4dce8e3b321238cc0f793c703d614b44aa9337106a68a44ae93a328f2130c8f75ac5b58a2552719ce371c660882d62c91f12a202042969ac50986257441a90991ea96b164a8828f009a49ec2968951010238ecd6294df1356478284cc95124f60a3c0f68e3ca78717c42f98f2d123e3d52d62ce3335894f1ed489102b58b49ec71b852d044149eec148950addb35147ba4e3b9c765bb2c4dc95112ba38f4228813100ea42e499c96feaaab31ac8bd9851254553be9d194ef1e054b46bcb92d12aa169268079a492aa96a6e14789532ab2468aa4ad8652b2d55be0f09a9ea6875f4c63f96d926866194ab799aca5fb5b64ba854d79f0e535aa4bccb92ea150be254895102ce50bc056813312ba525cba694c52cc24bf2a4bc4a912a260a40b3942f015a04cc147895d292e4bf4a4a958eb6d360a49d19b68b0ef01d470355f5a8ba381c9d196891e0d61bea7a91f6addb3904110542d83c250b284bc1e92e495e5e5d198ad2f2e55428ecc953053212acd0891d8a2f33e449b19829174545be8b7929722f22e8c9474e3980f6040c90d4f59abd25a72ddec51b37796ede71f9bb6adff38dc79457c781624002b7ec081053614ac11353b79cee3a149db576daf525db2b89d9c12e266192bb6d17b2299436e4ac90db2ed9565eca89596a10f567ca948f0f31f940563fe9666b48b1ff47b05435a86a5b3474e54c3854a530ad87d7a91d3f45ecbd34e89adb2257481d8d47278a3a2474f8ee49d135b6465d895d2076351cce08e88aea36544c3297509d134f1482d8e892b366c3cd229574b29b1284ca65897b12e257ab5cd0592f5e5ae29dbce6b12d160a6c148954a94f676ca5399bcaabf257429e83e32abe4edc93e57fdab365ff29f5ce4f05b64faaa73d9512d325d46acd938b2ea151beacd9751abaa55d64ae8d4720763a8a744d8651d113b968a6974f2d5e3b92b14c8411086224ccf84fef809241da938c03b095249841709270a6776864b2b536d87a612942a8936ca13760a44aa56b7ae4267829bfc80926fd45861f19162aaf712ac93051a7895204148d38fb6b0ab0414c2a5b8599ae))) (q (ReplayFast.packedGroup 6 0x57aa812d5e12a856c76819895ea07317c4d33597583c665d29d7d59f29e30414a785229a4521f02a0ad9db22c650529e9c1ef0cfa59ca784cded1be637d4b1c4ec39f823b0c78453c1841e450ac1bc95f10563d5276fc8f9123e3b7a9d1c28f0842108c16d93a3306e3c0aa46cae5280a4652707c17f0302059c8898952a3b322b48ec4e0b9c16383c06c55bf8baa3f04adf5b6b92b63ea4db554c5906a53144ae5a4fb49e25529d6d8ab27596a6edde8953371e6a6a7e8c1ed12be07bc0f08fd130c53986730948cb69b518ca465a4d904624a4ccf9a430eb664e2d27da4f349a4dcc6678cf724f66d344a8828f16d62e8c79e93c116aa254c5bf8b7d03b24f4c6fa8ea12d165ecc9d7903915ca0ac405698cd332a6c744ad8cbb01020b8c812895919020134d02895f1ef6246c41a9b651f1a6b846359555079a3e94a298e5b1cd20ecc1dc8f1512b24f044a9968b349a693c26194b1337a49b43ad939910da58da78acd451e2a6bd469a95973442619278acf152cbe690c45697029e2b2564b3891c70eb60f5c8898f149ef768144af9025190225649e99b1d12b60b8c65d927b17462dac79e903915ca6334cca93c112a637d4b4593af1d42693cd269373199e33dcda68f7b12ba435c26182ef2d3e07bc0f08957176e173448f936334da4ee4c5691e51a6a5c0c94c8f331e5e48d4ba88ec92db2513c6359b3106424612b4fd02512b22574d2793d31bea435cd02895f190249ecda68951363a256c0408cbb17462dac79e903915ca6334cca80ad05624f044a9968b275e3a8478c9a4d26e6333c67b828f2d3e2d545be8f8d23066dec92a933735ea6b8469a8c6b2aaa6884ba8525592ba0bbc2619a77285a49548f2828712ae3cccc3a5a21adb22b549d298acb40b40944ac93d3363a256c171927b12a20a3c04090970a5a25444ad83cd12a2256c040922b332e3ea2812d3d3363a256c171852d2782254c6fa968b369a2544d27874f204a681446299f93442257c99b81ed1f1a226c255949d079a514a812da4f27a637d44ae90d710126c744ad82e30a5a254404093c112a65a2c1e69453350e396c812927b17462dac79e903915ca6334cca8f7b2782254c9e98df52d164ebc5aa9b4d12a22b549d298ad25326c744ad82e3079a514c72d852d01026a1cd27895d21ae1d3c65d80ad05623a84d269373199e33dc1478b7d28524cdc4218841215a69dcd9d96051fc65a0cc475429ac6e581ca148957177255bc0a4927335c2608c635960b35f6661473c937ca04b257c812935d28054df669a9750a853173448f988eb63b40e41588ae524f64f044a993d31bea5a2c9d79a4f349a4dcc6678cf7369a25441478b7d16fe197cb4f8b5517466c74a148b6b1f824df44af94970e9e20247ae9a99281a5fecd0e986d18d61fec56a895d12ae2ee4a6b9851203a4e9493990d702925824c4795c50f82608c8048d352922539cbda99d52eae46bc99b9a7734d1525e9be895f2782254cb4f8b7f16fa6c747e08b6b20722b94c6682b124f64f4c6fa968b275e693cbd98ea1349a4dcc6678cf7369a254432f8b55174650a44ac8c81292e43ecd6c9b651f3654b448d883511e223d47c68c6b2aaa34d47e38fdd347e5a148048bb929ae4d8cb6c92a72b363a8c6fa90d710da6dd49bf889e9d47351475195d5271661948a699d5278a1fb4b6286d117c5525ed2693d31bea25647d29b4d12a2665c1709039009a32049be895f24f62e8c5b58f3d15ca6334cca80ad05624f044a9968b275e3a84d279373199e33dc5aa895d290a435c26182ef296266f48fa97b724da1d6c80093a330224abc03a8feb1f1a31acaaa8ad501ca444c9d295dd1a6a62b41cc96d9292d4df681c9b4d12a202b49be8959349e4f4c6fa93c112a65a7c5bf8b7d363a3f04ac481d92d166524812926d2b0e042c0848803101601340f68f8d056250a4d268fa526da52c44ae8f2112b2131c2ab91c736265244a2689569e4325a4790937b333e1d6c80798472922581c0d7944d354e5a442df9218b293254405682b120121734ca495932d5604241eb936d12d14df60f693c112a65a7c5bf8b7d363a3f044a89039015a0ac49e98df52d160a3cac49a4f10124db4812900926fa4d74ca4912312ae06b40d29061267e155ca5050259fba1efc3de895d2922581486b9402a0734f044a993d31bea5a2c4a88b7d16fe197cb4f9b1d2852693c40685cb207225643a790251f823e2c9ab940d2ff6417ca4896050ff6257480e90d72806257a812db4d349e2dfc5be9b1d2782254cb4f895127a637d4b45903912b21d3cb778c7f0b962034bd98ea1349a4dcc6678cf716d649ec5d18f3d16aa256c65d80810a5a0b8cc749499079a2f8ca299a87291e6d2cb7a8e5b1cd2409482f87bd332a4a8c391895d1a8e581489d90ad30b64cdc1f18d352842565c6359342a8070f8c85650398b9637d481c85cb101a3f047c5905f0f7a52444ae960521ae130c9ff91eb07c60524a015039a072256c171852d0102172c4069ab312be2034c97891f1d8e6a1ca0c8f9329e96ace4ab83cd28a66a1c72d8e6920be1ef44ae9605356540e64ad852d010220346fa83cd350e417c3de895d2c0a40e2a01c95f123e255a9e9c95127a60a3c05695e89f37254414788b30e8a6ac43fc999f1f36500c1588f8d1fbe6d944af5387ab3e) (q (ReplayFast.packedGroup 6 0x2552a0cd1e510566bd40f6988d12a24db4147851b28325c8c25589c50942597c20f911111325094c1c8e232f46255c8dc824d04a63e94ce683d707aa549cabf5723a3ca6bd40f6988d28325c8c41588f912a202b4147851b29261ff44bf985724c24574c85837332f2255cbd18899109e5aeaa49d1e535ea07b4c46972312a20a3c28d94930eb65e8c930895732f25ffc1b9945aa92720ac4a891131132524c9d1972aa133256484c8e49222150668f29af512a21d6c8009113377a254ac2bc2e70846615ac46c95112aa3e3497f5579b5ea47944a89579311a2034b3294192c7e6a842559b3f22265cacb93949327456cfed9f8957325e4794a0c92490f1e2034a3e96653196247c3c888ef0cfe6d544ae83e3311a6a84d7a851b2cb2254414781ed2c3a567cb4484ab2c7e55e4b53977f1f4a00dc703933300ea4004a428954a8336cfc4ab992f0f8a1f2440691e5311a55e44a89af5051e07b428d96192f466a6ca0c88432762541cadf895511ea1e4478987ed2b3e401cb4484eb09ea4ffc421895722d2188c7f954198eae57b4c0787932831675eceb92d6b11b55e4d9f8957123e25444aa92ff0c6a62344489619262a57b4477895d28321e7ca00588d92a2255497f8635311a3a6ccf8588db11a567cb0e588db11a2544d7a828f12aa07b497f9b3f12ae55e489d8f112c7e146cb44924709d613d4ce29877851e25749ff948530ed55e6d9f895712a24db414781ed12b255e43a780ad36b6255497f90070aae63a495b913ab1d347944ac874f102263a4dad8f2d35ea25444aa92ff2c6e581cd0e895d2af2401c27a84eb0a365a24b5a9aa130b612acddb977f1be2542caab91e929224f72d9fdb3f12a94b5ea91978f25ae4aac6ad92872f5a40d2b77c28f12a6468cb939a9b377a12a40b990012ffd6cfe4a8828f25fe6cfc056956eb67f6bd48f2988d2cb2254497f936d051e146c4069b3f2cca1d3cb779667274e4adc796891f325e40acb355b3f92b2665cd9f90af0aae13d488993030eb65ffc9d1992d0942107ca2a83c9344d42bec469659101a6bd4857851b12a26cfc27a9303337e1d6cbe390010fd201d486e9387046a56c2cdfd88d35ea59644069b3f09ea4c0c2ab89513762146c8dc8fa5332e42bcc968037337e4ccc03a9b2b32963b149c3891b05b64e04dd3592db11a6bd4b2c880d367e13d498184eb12a26ec428d91b91f4a665c857828f03da65e49ff926105c26b6c41a965f1e064354c1c90dd08224024c968fdb0f9a3dc2d9fdaf512a26ec428d91b91f4a665c85782ab051e07b4d9f8285200e02c40bc9b2b28f2400497b933335b6532a857c2ab12a213dc72784fb367e4c0c86a5387acb22544d7a851b23726ec49d389591f4a2034155828f03da401c9c3855709d613dc27a8179215e1d6cc308037008a4ccccdf8075018651e48ed82db242646740d293deb0c36bd44a8851b051e07b4cbc9adb1d8a01d4c3050afb11a33dc8f2965922ee333cd7a851b12a246e4dd896c717c62e8c946928f297a5f4c63593a719025b648459a4f17720aacacf90af16aa45e4b6293c5229a4e2caea9665051e4e1c0bc81ed200e13d427b8d3530a25824953959b12b22034b1f9aa109564d6c4ae8d452ece5bec5b594ed25566504da5928729f240d4bf297ad2f925afacdfdbb10a3646e47d2803726660f249b6828f03da56c4111824d04a63954af384b1337e65329adc28f24b25dfcc3bd8771d894e9e8f2966505566bd428d895123724db414781ed2af21d3cb5a9171015a5bbc803895d1e5a155c27584f502924e9ca39935b2a86648ca85588db11a3b7c4158957101a557ac46d88d12aa686c4ac9581106a210c4ae93151ce156068f2895112aa4bfc31c851b0bde560433e891f11de23c4821895d07c6458c78088130fda1e44c974f01b5ea25548f2895125fe18e42f79581123e19f447788f120862574a429a1b12b2665c28d828f03da6bc4b4486d91e025a4c820937b1dde2264b08875b27d66c6c7629b6924da01d4c1c9b2b34966af2c46daf50a3625444ab91b903ce2554c4685ef3436256440687e936561d6c14791251f4a4ccc01b99792abe4cdc41a99fcaabf47944a89a1b12b217bc3f4875b311a6bd40f394d1051e146cd9591b9224a3e94999803732f24984255803b007a255497f86392cbe6bacaaf88c3117e4fc44789043229669bc7ad5315a90a25443ad95ed27d64c52780cf013171410e36c86390bde410c8b4973522956a6ed4d89529cc3398490251e592aa62c44a85401901a6714a0087eca8c738f4a3158d5809a40240448fa5308e6352aecc95533525e1caec569f85b64572d10c951018a03040848e5523054fc641a9b40a1eb54a4ce690f506964fc2d7ad82912a14fc69f8905cb1036204be053998eb652443b89670af475864bd157ff8a3660a49d19bb123725ffabebc3f3092a5dfaa0ad5e928293946c149bb121ad4ba66f98def05b65a72d42c1ef03ce26cc0f2895f231a25744a89863096a0ad4d4290390be64ba4cbb995912b614c4b9c83cd2f0e43ccaf08e512fad6a160f381ef231a25749cd814912a207940f19a850e9e3d72d42c95928265e1c781592192ba504cc905abd826a6af2d28da510f8214c4d424f15b12a62827bdc69b0d3a1ee2d02c2e1070245727a0d4531e821f027e7c95f1f9e) (ReplayFast.packedGroup 6 0x69e44af518ba316257acf9d9f312bd6876d0e895eb47f68fc4af5037a06e257ac86d87732195c16b82895eae735ce44af507fb0ee41fa9a9d87726a55866b0c895ea9a353444af5089a112257a835d06b12bd405ec3b9016a47f61dc91f51039082257ab76c8f512bd3e0633f895eb4af1a044af5b098d0a257ad83c82b12bd46aec3b91aaa00761dc8014ef59086257ad75c68312bd51b6bd397a49f634a34a5e928f24f62e8ab99d97129ed50d6a1a9ab130ee2544a1a973312ae3ec4a36895935d661dcdd6926d1dea43ead75ccf722f63204aaa8c6b055a50140568ae5177220d4d169829349e6bac6fb836d199e246c8bb90fb35b26c1cd849a5712aa2dac77a95ed24e249b456a87eb16aa52c47c099d529ae5bb2d75c95730520a3ccbc853135b16bb64ac926106da6bb4d75546db0ee50d441a946d1236440a7d8d877101a3bd487d5435a86a61dc4a8982912aa65c44ac8fb1280e6ec4156903703c23fb41479af12d9e1564d648f610da217cc2f89a929ec35e1c24a98771ec269143fc99db2f823c1cce8918305c243c403a8345232269faa03d877280e467aa1ac95730ee5cca7d8cfb1286a1a14368868331f950d6c3b875b28693ec61878958b2ff2544c1481eb32fd695e4af88350da2440aa3dc52d28f55ff66679373313e5ff2cb0c149098665e4c5a8df532c165ae781996b34ad5ae6a458ef326c633dc667917736965ae277ac6d129a1393e1478075016247dac09c95130265c72bd2cccf22ee5e92c52ce3d314968c671e9a30b3df020428f828f33de02b4d185351aa524d42da6c95b01026d32c3bd87712b62544d7a9a330716393c0f68081051e55e6ce197251e0545c6b03915f12a940ce87e99bca1333e344aa50fd9bda37c487e5877b0ee25528f2c103020a6782c3bd87723ca2544d7a9099353640cc45984ab22e255e40f6988d26da02b4147851b332e6034ac382e106da498477a900100ea56c48a18fb112a20d4c1eb80e51cfa6374a5084fb33c53ec6b55958520123ec44ab983d266e0f8c27a98ab12ba512ccd29509268e52443f587910f7560f66fa8df123ca5dfcb81895d1cba20d4cd28896ab0f02b41478fb72b0e4abca85587792a26bd484c9a9b206622cc25591712af202b414781ed0a361d6c445926112aa665c026980d1f6e561c838959124da3c1c7d28f13006e4574999902d05ce0b6c3fe9b2b30ee40244a88f0d307a3ec4af689571dc250c476158779d8a51e478798072e39603614781ed0a366032819daf503da2544056828f0a365a2481991e535ea55e40f6988d30ee22643ad889f348644444a8909935366b848b880ad051e146cc18903323ca2544d7a957903da623484c987722e2444444c875b113e690c056828f0a3625fc8bf93992ce24fac28d8951376e13d48b053eba7d625440568f4f1236255484799970562491cb8e950f09ee13d40bc80c31f6e0394d6d95dd1e054fae4ae93eb05de43f4c85835912aa2544056948505626664cf9984eb06359dc4ae8f4f1236255415892472e3a13dc27a8179376e3e94c0e93992666543c0608fb701ca0b84c1895dd1d894586a258954a0674794d7a81ed311a61dc44c875b113e690c888917112a24264056828f0a3640cc3fe968922fe45848f29af50a3607b4c468951213261dcd2188990eb640cc8b8828f015a5a248bf91112ce225fcc0393471e1e25749f582ef321647e47628954a2c33e9c8478f4f008625748b099bca0676bd40f68951015a0a3c28d968923ca6bd4abc81ed311a61dc44c87572c2240cc3ad889f348644444a8909935366b848b880ad051e146cb3b895d268e6d047a7891b12aa665c158980d0eb63e94c0e9399308e3e9c3c887c0b01b6edcc068e3cacef146c1f191631f4a485ccde5877a2e242648f29af503da62344a880ad051e146c99b88351082210cddb895d30ee210c4208835266e45c4d7a81ed12a202b4147851b2cae4054bc693af2d1259dc4aa5877ad123e94c3b95152fbe4b24b508ea70ffa3e9428d8f6f1f4e4fac87e90131be20124cb952c9a5923c3403a95ed1c0e43948b2889b33c20bbcb03831f2ce14b2641a895d266e2544056851b2592400409594f128ed4b267d2851b12a24fac999945b006e65cac3bd17135ea146c8f2895103da426499b9bb72af20a3c05696891f4a320441a895d2076351c46e8d35199e693c5f198770ffa4b24bc99a47276961ded7a851b12a207b484c9337376e45c47d28955106a257499b8951015a0a3c0f6804d248e130c8fa84eb30ed4b2667b8951079a32e48bb917b17462b9494d928f280a2b548ca96f525466544acd92b5332a5f4c5aa8f8931064b249c595d52df64aac94390352f5a356c9dd905919ae5e9cd8793c52e7e31ac5b49811063a130cc235973b2e651dab3bd677248d45c68f2895135ea4264d4d8d3522ee333cabc81ed311a33dc056828f349e2e8c572929b251e501428d895918fe51c43a78f95202a45c4b339bbb18d625743fd8ad52d1253c4c2883e32076435c8b1919533c23c1cdb797912d8e66542558b551082210c951889b31424e94bc69607119225545b592d117c6457c93c96d93732255c5db93c530963dfcbb89175225e566c9c597c92dba575466b99d6a13347940f6988d105642648f281ed311a23e44a8941907e25c9cd1489572606))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6cdcb85d30f3e256c17287bd28aa514c1e09b18b63752a44ae9a091eaa4cdcc14916312b20a3c3f687eb254a49b43ad9b271c226c6c15894b12a2254a47189590a9a3387c4ac997f12ae52a44ae84c31eaa3bd480693f9280e25449708f6f0fda1faccaf8f93372e174c1e687bb0f36256acbfc1e105622544c148e1f12b265fc936946b23261fa4a6887ed051e43ec970895d09860524ae48e992772460ca7e9aa5372e6802ae4c95909863e4cae49605218a609490b597fb2fe254cc149baf12a22d54a458ba3251e4a5c70f91131a6a42dcd759b09201a5344af694bd101a2b94a8894d701164a64db8828f0112333cdd7895132fe254cc1486391c3e2564d8e95bb286a3f2444b895b2c0e0204c61972520026352d8ec95922f6254467b8c8112ba6c744ad8cb92a8245dc63592fca16f387c4ac90fb12ba130cc148951051e49ac85b8def1c221d6c7389586a7732564128824f242f3e9490b9b18b63b256404098c32e4a4004d8d526b92b20bbc1b691c6a16f42dc9359978a22718e4d839113115a656c3ad87590eae690c4ae9965363a384485b93b8b75f254470f895932fe254ccb89829375e57040f7900d29a2255c4ad895909760c3cc2398c31f495706dd7997f12a660a470f895932e2256c04084bb051e14b487d895d2b8243ec4ae997f12a660a470f895932e2256c296828f375e020425d87452a5e464c7a687eb2a0249b415891652a223854936951112b212ec0a4808b2dc24684cf398b721ea38ec0e24e1592ae6b14b148e15316e6c440a2909eb6233d8cd8898b7071a0714a869b14ab830f34dbf9a0b2772255cb0282ab02926a14ae08e3d216e011401b90c908ea3d4270ac95b010202a470b8e1528c558a64ac8319364d6ebe70f895932fe254ccb8895b30526ebc7389629101a59943ab9b8329a2255c147931b03c258eadd7ce1f12b26ebc70f89591bea37cc7aa88932b0d6ebedd78956b2ff2544cbf951912b565fe01d895524f60a6467b997f35d66c24af687eb25c240344ab908b1772534470f895922f62e8c640954118d6555456a8fb1199e45dc7388ae5056a5014a8c9165232a32e49b198ad2db26bc4d8395d72b8a65643db82172ae64764b998898b5e334d409992ff2e666bc4ba8597fa1f665fc70f8959342a2572ae0c95b12ba0b7c17795c0b2ff25444aa8e1f12b2255ca0394a91eaa60dc8d7895d266e14c42548133084e0b6ca42997f1d89387e3a78f5ca6ff25741f282ed34764dfcb03889aa8a325643a78f5ca4d32564404965734361f34acf926928a2387c7148e2b336a664c86c906112a966d60f3895d336a2552a28c9592cae567c3a7977b25c22024a2894f10be625449ba96cca7432564404874f0fe24b843f4959f0be625449d0958d12b21d3c40487f12aca1e54934851f03ce256487f9af512a261fc0f3838912a202041479578a1ff43fcc6f933b12b955964ac874f10122544040851f0fe24b841729208ab1b256ca2894f12d9a4cecac688c50e5255949ba97d72c0a489ab66d6cd12ba0f8cbbf9a9d2c0e255486b915eaeff2574beb977f21ae12ac8b8889aa6eb25644049af503ce1d3c99d937534fa146c83f98b5090e68147835181ae76604ab5ccba329164a3ca5e9177199e33dc4ab908b17726d2cb5c8ef32f2e5ebc79893632db246049c54de1a67618e497f5b6b8ffa4a92915c1db2a4d4ab6956895aaf770934bdd536fa6c64dbab5bd6b712a1489e9138958a8c7518c915527186da49c29fbd48507c24fda92fc0b11bd2497a6f5cde51bd66daadb2c1ed36c9393e72789509bcf379c6f05a2d83da68b2d48c28f30526a4284dd09b12a15b3eb679889257965aea94996a9dcb3b94c3b928aabeb60a4afa5b4db69a25429e8d40727a1469e08191a6b03b60744ac53eda7da25628f2d1e512a1542ea858950a06b40d44a8537f915a4dfa985d30b12a14e8ec1493a2a9df60a4a7756d3b0ee5b4a987d30f2ad5552ec14954aa16f501c85b5b7fb6fe254288dd407223543f66f790fcb76f6edc4a85a4193766902a78d4f112a13e4ea038f92a16760a48595355b0ee4d52babc53d2eae257ac21d8773085415e82b95baaf2b5e54add55d38a7a574ac84c9513212257aa61c28f2985425ec149096b12f61dcc4b5681b0525a02ad7d8292b5d56c6c1495b0abb707b4c3b95daa84b60a4a124e9f9d3e5f82968d27b25a15db6bb68f7eb76360a4dd85265b0524992b10d8292c4145be8b7989ca8af1ca47e4918b1d3a515c7e7874b2451499e93d812324ce53cc2989b56b4a3256c16f9a50a51360a45d1928d251d5e5e5d19796a8575bd4db84fa1979a51647d082051be251da81ac95d1ca268ea95ad6d9256a6194c44938b206a5754a159288b5934ad4c4492ab2d9f4a2481a4f3d96d649ec5d18f3cb05360a44a859fbb0522542944d28930ee67eaa1ad43512bd6bc6a1a895ea98b53144af53d3a7a6257ad62dac512bd383e707895ea7874f0c4af5465a8ca257a7c9cf9312bd501e48f895ea85f50bc4af5629ac52257adc2d8773709444e889895e9d3b3a744af4f31b0ee3cc2c6fd87731bd6226c3b9888a61f61dc98753fdb0ee4ff2c97d92f12bd507ea0f895eb6cb6d944af50b7a16e257a831d06312bd655ecab895ea1ff61dc87f5b57b6ae257ad36da6d12bd5396a72895eb4f3) (ReplayFast.packedGroup 6 0xccc02692090776396cd269adf1e8d5d3eccf8ff112b96bf61e68950b72325441c583891d894436462910cb5e75eac4ad851f12a20204a8c8953223618e4456895735e625641479a912c4204d4dc8895703ce147c3a29afd11324cdcba75b91879a37acdc8973b0eb657d44ad8951079a2564a8c89530c7237c4d5f8e650d966eaadc8c95703ce147c99b88232e9f5d3c1c59b90aa3b49b440694feb5e7454cb52882d2a2a1d3cd79509b92b6020414790971f5268ca88dd11b12b6426c28f8951010207b41e6951d1cc267ba88dc95b12aa25440f68389071651e4b8e574fa66e208cba74e7992ba0bc473c5631ac626b22ba7d90d12b93a7e69a8cbb1d3e5d3a73fd1031dea39fa749ce93223560dea039b07306e618c0f798129cff545470f5519aa32256a89ad13528d76064a35874512b239fc93889529cff39fc4ad895928d6398ca379b6b32ca25643a2836d16aa00ec254833eb2cb2564cb2946f1c3e39fc4ad8e6328d61d14abd895533fa5d9c4ac836d05de130cb3857679a8a2dac8bb8cb91902555466799511bea5d9cb4591b50c7249b43a28c6b0eae1d647508e1f35ea1fb4b5c87f50ff655f449486ef0baa1b543de86d90f921e4c8a3937b372e20e48c3546fa8de2552cfec95912ba0f8ccfe56ad85de130c22796acb2cb387c73f8e6328d655eccb2979935ea2564640895b19721d1429e895d1a8a255472b836d201e52445aa91772aaa333cca88c6b1d4237d45b5946f101a4f6c7c5968b2d715e664a989551caf39fc4ad946b0e8a25641b68e63201e395cbcc9b6b28dd65964ac8e6332ca39fc4ad957b12b251ac3a2836d1cc6387c0f3960731a2272472b835d1cba0bac4ae915d302e12ac73786393486424499b882320ae3c3428d84a5202e546c741838f1e060e44a2d911925c26dacd2999f70fd963464ac836d1cc6403c4aa5965b2ca01344aa52dfb046693cbd7557ba8d61d144ac957b1cfe4b7c4ad557ba4e2254a96fc95932e22552a35ce631cfe256ca35895906da4b7c4a9997112a94b7e96f87eaa8d7398c73f895b28d65f64b03895922ce55eaa35ce7f12b6398ca35557baaf6226aa35d46b0c722554c68977924da46ec72c9846b1a3254c4ac836d31a25e6497087eaa8d72564a358e591cae3974b97915d12aa611cbbc546ba37649b43f451bb92b20db48dd4e638eb625643f48955101a51ba73fc9591cfe398c72e8e672ce251ac8e3804d12a9398e7328e1f12b20f34d7a97d906da0b7c73194dd12a64a94cb88954a54b387cd7a8959079a399473f97d906da0b7c73194dd12a64a9470f851f0eb60c44186987f1e06546cb9d889909564bba952dabf294600c4b9796711c3e0f3428f808105be0db41778e5b12ba0ec47d48f0f2bda2554a379847254a1e54ae7572f89565cbcccf895d05de68eaa6ec2df06da020428f94dd00765e6419d875b0622128cb978fa920060ec2731c63912aa254cbcc875b0fd22034a374e7f9cca387c4ac83cd35ea020428f81e72c0e39fc7328e1f12b20f34d7a80810a3e1d6c3a29abf294600c401d83331cde254c31c965f266e400c1d88fa90102079c1479ad49cff39fcb038e1f0a3e39a473183b107165f64cd4951912a618e4be6889b095645f4a514e7f9cfe581c1cf97d933525f54a8c99f49cff39fc72a93ad08f611f48d54e7fac0e66a416f91672fa9395631c93d712a5546e99b951b10463952801c0810a3e079c1d983b9073246ac8018e811cfe643a732ce1f12b20f34d7a80810a3e079c16f92090766396c1dc8e6524da51ac8c98e8d12a9399670f83cd0102147c16f92091cb63994d58875b201e2552d58c9590fd22034d584e5582566212d58d46f12a95f5644d97cd31565f52cd4c46b08fe528a9d6d3ad113560663a788090fd151be89a8e1f28de606425d997133521d3c40487e8b03351bc31c82b5226a387cd7a81e7303244d470f9ab1226a51bc02682b51c3e0b8472a875b28d66aa4a8884ab115a022c8be4e55a26a37d470f9af515ca50146fb8ea128de5f64b2b8c812aaa0db4bd982e10a3618e49b98ccf009a079c930994d0956129472a84c7330e4cdc41199f70986351469a8c6b35ea2e8c94d928f16d66334cca8cf72116079c3f68ad525c255c41a198ad34425b64953959b35925becaea938b30ca551465c4e55a4c21294170994d06da0134b389847211e0bac3f683d707aa4b8472a968f0686516ccba9bab2a523c0cd109848b56325741f199fcb033256c28f808130fe6064d588deb079a0b7c9569a25241247cc0188e691cb60ee478181431d1a1d6c18f92ef10465f34b9d9b00b35366a44ad987f2342147ccdd83892bb13a361e6836d0102528cb388e6f098e1294c87581992ba0f8ccfe59f78a3637d46fb926d33ee606472e8e5b310a04aca94905d294214d4746546fa26a254ca3797d924e151be70f9af503ce4f5c4ad51359c3e6bd41478f6d83ce3db270fce1f12a94a5663597e52a56335c94a95d52df644d4cf293baae9f5d3cc10946eb2ff2b94a0292789c3f387c4ac804d12a2387c4ac997f12ae0a3ca54895d098653449fc874523261fac975916530fa0cbcc2353f9a9a2387c4ac997f12ae52a44ae84c31eaa3bd499b900d27f214c4d04940712a2458cd8d92e312b22574261895124da1f84406926b2b0d4b8e3f492e32aba)) (q (ReplayFast.packedGroup 6 0x58469709164b4bf59c41b5977b25c2697a745d3c51dc937ae97f8950a13751e4b8e53a192b217c4b2b52698c7249a49d059e599ae6792910d14d2d5d627e953989f22ee488282dccbb199e416aaa7c9571772553ad7ec9571772693cbd7908b304554664a8951912a62d54d7e8d352136256463f8deb1d162dac79e927b1746422c67b874f343a58446359851199e3d7456a8f913696665474f949927862b949d28bb91d4a5014a6b912730463a2274fcf3d24f62e8ca8c8b5521362564d7e96111bd63e44cca8b6b3696333c6358953343a33dc63f8d3517c6693c9e397d32e7a3a22b08d09b12b237aca8c8953343a33dc93d8ba31e7a2dac7458c7f16aa32ec7c8961136964eaccca8ef522062f8cbe99a4f278e5cf47b398831d3e5af4b9f4e8b9d16693c74a4e8b92ae37ac5f1900d280e39fc8d94e9592ae37aca8c89532136256474a8c7f12aa2d54a458f911d16498c5db927b17464d8c5b59b4b25a24dbcc418cbb1ece45bcdac8cf72e6e5cfc74f536f96aa254c7c89b4b26dd37ae4ad89512c4204acd198deb1f524354a2e509b92a2256ccfd80810a5a426c1e682e528a651646f59311321207b414790972b0653bc80091eeb21351644a89a9112b55166cfd895112b65164c84895703c2630aa2cd459314a07bc8d9940703c2255ac52d9fb12a2426c4ad82e5079a6294a2c94530a5a020414780ad311a560cd188fa52946396c255965f222259c2c52d51912a667ecd7e89512136333c4ad83cd05ca514c635985122f62d54a458ba3251e14b40408d3519761d6c67b98a51f0e5464cfd895135fa426c67b830d0eb6333c4ad83cd05ca514c635985116aa522c5d1928f0a5a020469a8cbb2a523e7c4068e712c4e2f8c1478f911c0e57d4cca937307765f4cc9790892c12255c5dc954f29cd3e7e3ad945912b6426c1728951079a54644a98f9f2e4212ac84c88989f3f54645aa895333f66bf44a8895b010214b484d9a33079a0b94a2998a519ee51643ad963706220c346678c6b30a245ec69a8cbb26e63c1c1dd8e5b051e425c86a94ef1c2e3e7c43699a524da68fa7cfcf9f12a954a64a8895b079a0b94a29852d010254a4a8c895333f62544d7e909b19ee51643ad9637199e256c1e682e528a631acc288b5529162e8c947852d1a6a32eccf8880d2cca51f47388f0f2b862f8c8008e4f12ae2ee4a5e828f2fa63e4401b908b2c724d8cb0493732d8a0eec79c94e6aa5354a471595aeaa5325544a8828f2a32254ccfd895135fa426cd198cf728b21d6cb1b830d199e256c1e682e528a631acc28917b010234d45aa8cbb2e4a4004a948e1721ca37c41dd93732d563e7c9368f389f0f25746a29a1d19023cbc4aa8b6b1f0e68746408cf7291667ec5d1928f12a25874738959f17c6693c1478f913696381ccca97972e7a4dcc7ba4f8795ca3e1cc34999522f667ec4a89a4f2b0e5e5c6f896d92f664dcca4a58a592a238acad74f9fa9162e8c9478ae51f0e6654d2782b11f3e320479798a12ea250b6bcb96d8a8b367ecd7e89512136256c1e682e528a614b404093372b7625748b1828f212e5164ac196b7285a400418f8e4ea85b6bf499b99fb12b614b484d95bb12ba458c4a883cd05ca514c14794592b065adc7d28955098650b4a03910301025154c2398a507763d04c9c85d3337a4e643ba93eea85b25441479afd266e67ec4ad852d213656ec4ae9163079a0b94a29808112ae0784dd89b9d044e5adc20884a1094a25541269bb112ba0b941e682ab285a052499f8f071e52515402293af276e1d6cb0e9510a8b339fcd7e93372a3267ec4ad852d213656ec4ae916319ee2544040909717c6440c77a8ccf18d661448bd82e5079a2d54a458ba3251e34d465d81eb03c240045db945526e65164d9a97d32c12539cba8945f2d7a2b9456a986ea8b32f34a2c820528f561bea028f88a13754644a999fb12a2256c040874512aa426c147986f12a254644a9909b12aa501cd79909b12b664244a8828f12aa1d140409afd266e56ec77a910312ba4f8cac3993333bd6bced7091b303de3e32c37c95703c2630c1559bb12c224cdcadd895d285a130c0a48f07015a3824c37561192a20a3cd7080ad2add4eae3a28e7f275558c6acd9630a13725544a89997213561bea8e986e9d3f6bf4bd48e9ea67f25740a482331e51425e1479096b5fb25444aa9afd360e54644a988ad267e22647e88f8ca67f1d1499f4f3990da68fa99fc951015a54644a988ad267e3ce4d7e9b072c222554707875b3486227c4d5817912a20a3c4ad83cd35e625640408e9312ae5a8c7898e0b28aa00dc022991b05b2666406c8f4724da3c34b1a94911e660524835895d10b63b9ab51cfd112aa6bf4707875b24f66bcc4ac8951051e5a8c4ad4e938eae3a4c7c956a3810214b4b51841f23a9646e4ac8e0b32354cfe99f8951051e6bcc4ac895535fa54644a99a4132b6255499f9a4135fa2544d05971cb2b7255c155828732b66e4c4ae533f92aa6bf44a8828f267e255cd8393d0b5e754644a9895535fa22b4d839af312ae1d3cc1b5af392a20a3c88880ad2add446e80f9032b5fb256cd7e911b12b62544b10813535220a3c0f69af32f56255493d851f010254644a98639115a6d34703921b349647dc71091bf26463c1c365981937223c3cba7875b0e8a57b4a5185d30656) (q (ReplayFast.packedGroup 6 0x1d3c64092a32a3245dc3ad9333079a32e4ca892e12f9a02b4b308ad5339607b49449af5311a50141478be30a362e8c67b83e3228647e4a7e90c726d6435c3a787570eb6603c4179a43337a4e6409893db374e08a4b0296fea6d72b948ca99952fa65b64c32938b26d64f14bd397a51e62351c411889f12aa3d3cc0358f3a6da146cc7994252f8a56c289cc2b30aae14e489c5ad583da0a3c28d9ad504464e8cd91536ba80a2f8c4aa936b1f11672e86089511fae1d3c0568105006e0dcc02191f912aa601e26191f528755f367eb951921825f34c0387e733963c4c1b9943930ba3f0483e939909862552a1cd0c11fae1d3cce5837312ae079c29e93ecb3976bd4be685ef12a23f5cbd590c10e9e1d6c28d99cb1fae5eac3a7875b2182598486b94391ed66bd44a897cd1fae1d5c3ac957d300e20bc8b390c10a3604c4c1c9985115a61149979a4312aa3ccc73c943ab30b254497f8954b397255c8dc8f6b339625527b5cf6b337950e61478950af9b5eac4a8828f2f9a2544a1c90c0af9b57a47eb874f12a25464c51875b218266f42618954a87304c4a128e371c822554261804d056247827ebcfd72a324304d7a851b12a20f8c14781ed28725eac8b396892f9a581ccc299db2c0a468c7898def1be204148a1950b29fa4b8486687f10fd61f1c3da87b10da21b3476551a383da25441479af50a365eacb4483e321ae468c0f68951051e50e4d7a851b21825eacb4490d707c6676c29c85331fae459cbe69607330a255c9b6973b104620b4417978d2a2a1fac3f492e124da2034c4b882d105e5e340f68951051e6bd428d90c12f560f8c139827909d25df492c90331bee527cc5e5033a9622552c4bd89724da0c341788e792066433c71a90cb2985625ec4b8f0b006243e4abe91a922c9625e1f1989721825eac7f88f031c2e5f8a8d1c95323465c9cbe581732745530ea619440b3b72544d7a91672f9a581c0f6828f0a365eacb44923f04f2468cb9d8823105a20bca8a87eb25c2676cbbe989b3075661686097ab35ea25441f1853d2dde5cec411882d105e49f4a8a951d0fd150e60f68951051e3f5c8609af50a360f8ca1c92e1330a2554a4298d321822544d7a951928724b84cc28955332e521497f81ed051e146c1f197f3221a07b4c46510da21a02b4b3099db248e435c9ff84e92f9a4964c5e877505de4a0cbdb57f3999e43048bd8fd718d62544c288be335ea2e8ca8c9439251a4a3c5b5948f332a5f4cb049a4f25c26614bf98b5536965cf4d7d989f12aa665ca4292ff22ee33dc81d8c81214a665ca4292e1051e146c65c80812a7a6a447d4943b21aa497c7f595f505de0394cd150a5a14a4f149c597a72baa5e949378f832d9e4aacbf5978f1a8e4b4c41192752fca5cfc9ed886d2c6d634e4ab98d30a7a643470b963d32c15fcebf9851b026612a4b409748b30b6bd44a8828f2182146c16d842330722554a1dd4851d8950e60f68951051e3f5c8609af50a3650e4a1d8557311a2264cc284ab109a615c932543b92a207b4056944b12a949969b689532e4e6ef4932803b200263cc1a0543992a207b41478fd735ea146c4118849109650e4c2b8223083e1074a069af503da62344a8851b051e6b54ad88e3d015a4db486083e32876155c3f897d531e649b4b03915d2d12450c1889001020a3edcc1d926b09d2038492f543b92a207b4a258954b0fb32e4a364fd7aa321c4c45587f935ea146c4a8947130221fac936959f051e07b4c46889b1132581c4248fd7228661f471e9661020a50ea934cf9b2a3149e6d279278a18354644ac947112a202b44a890c1051e25643a7940d25c249a45aa803b371e04cc25490b3261650cc70681a2a4d349a44a89af521826a6c4ac874f2a3220243f490db1a8e0f8cce381ed051e146cb4496c7251245dc6678d3517c631ac63f8ba319ee40ec75f945d1f2232e4cca93c732a25f4cacd92b49d7f49a40f6928912b22024a8c9177199e2544d7a90c135360f8cce38d35051e2f8c635874f18fe146c5d18cf720761fa4a0696891f225b1ccca93c72fa65b64c4f959b21b6351cd6496fb2baa4e2cc3290a519720204d6a524783da2544147924712a9436e4ac880933f21ca441c886521b63afc3dc50a59f22693cd7a851b174661948a68cb9214a4f147d4954f2e7a569c78a50c192a20a3c4ac874f35ea146ca8c83e321823c3403a9bbd307256c44a98135083a22b4404975b227644343f4998530b6503444d9bbb12aa21244238eab0ff6581c46491c5237e457c7f48ed71f86255c48a98a6a4d325444ac874f24d2255497f96a52e7620b4bc65269b5ea0f8cce38d3517462564a8c9a1b15ca4a6c9478951280a459c63598510e9e31fc67b903b22ee595cbbd933b1f2a4b843fd8ad51a8e4654cca895525fe6eec9348957176e4d149b19175253e62b4b6c8ccf2932040c8d396c716aa628496f93c51dc952666358c7f35ea2e8c4a88959343650145728ad5232a4d8c94d928f332a62b4b6c959f19ee526401d8b5531424b7cc25959b35925becb3095452baa5b1c65c98709d4b51c4a8c4e9f806e041474f8037020a5264c514e9faa320c3ca4c9450b147628c7b78e9eb1475144b2b97d9008661541b98037020a4ccc9709b6b1f4e423cbd598a312a95266acf94329d3f02b4082803728653d7604083cd01b1) (ReplayFast.packedGroup 6 0x4f14a6d914d22ee566caba95d5199e4e2a797cf2f12a618e4d0c96569e5f5d6cce38fd71a8a254ccfd851b16d62554bd5974d2d8e25449d58c6b30a22e8c5aa948b251e34d4a8c895919023cbcd27828f03da665c7798cf7332a50b49e28e9f1e0e5ecc8bb82e1199e6d2cbcb99ad2db26bf4c4f89292b366b24b7d95d52716619465c80812e4a3ea4db5895133f62e8ca8c9b4b2916693c77999ad35fa1f34c4a8ad532fd6dae1e683b09d3f254c9d5895912a25eacba68fa5006e3a7c4a993ab18d63204a1693c5349e2daccfd8b552a322544db58ad532fd3a7e9998e9f12a150b64a993ab12a250b401b99fb17462d54a45928f16d6693c7799995338e33dcbd5974d12b23e9463598511e5e32047eb8d452d8e5464667917736965e5cb6c94db229a4e2c79897a52f4e32e41e682e51d3e0d0aa16c95333f62e8c5aa948b251e2dacd278ef3332a671c67b97ab12a24eac63598512e9a3cbc640975b1fae351469a97b3199e6d2ca1692a6ae9b254ccfd975b2e9a671c28d980d33f24cdc0f69bb6b01b67ecbad974d338e25444aa8959332e6032ba6d9fb12a225747eb8e1f1cfe1b449e1974d12ae68b4c5a53abaede4eac7eb895caeb72554bad915312b259cca8c966f0c7222b4d54958f12ba208cc229169205217c433d88c3009a24a42e9953f1fba1e4c3e287c90f365a4c8de99370da93f767ee995f0f75563e7eb958eb553563cb3788ad0eb66aa47eb895cacdf4bfc4a85451aa321ff43f6575b92aa581c8a9895912a2130c4ae882320524bfac22c8ad308a57b4d545153acae17c42f990f922a6255497f8950ace759cc4ac89550e9e54644a8975b28a217cc2f8966f30b64bfab39d67312a951b6cea946cace759cc4ab913f28d62544c519518a27f44fc4ab951912a2567c2f785f10da201348eb95b92a2a3e14a438f13297254747e0981f20c1521e89f86d10be254644ab89512b72475ca8a94872b1e6bd4bb78de110465eacb398fa503ce3c1c799974d328a6bb493090b907aa12842528ed29e6759ccbd58f07227e1b442f8951912ae2544adc91d72a2a521cac7976f1bc20ad441181e71e66255c129824d12a26bb493083d507ae579a799d1c91e66551c97f5487809a208c4a8875b290e667cb9d960723b259a44a9513faf5659cc7d2958f12ae079c4a8895d0a7a130c0a4913f31da567c2f785f30be243e402691d11f76094ccff94ff30aa53c41eb922ab3ff3c1ccff8311006254647839b1905de4b94d2f58ed92ba59ccac7895703ce54644a8946b2cae63b47088f6f1d3d38467088fa701e61ff4a785673ab1e255c0f396732b1e6bd44ab8951104644d4368974d237144d66f79134ace7257429e9672a26b255c89a8950a8d75eac4a8946b1e0d563ea8c8e1f0da24bc2bd5c95102060a3cbd5958eabbf546473f95df12a239fc7aa974d2c92255a745d8831d153c260f38f08b38f2554a8c8951286a4bfabb7d5192ede671c7be5833a2ee60cac4fcccf313d536e8a6916cac9304cc14c964929b53df64aa8f7d0e8a667c45992ff12a14a9ea8c96c722ee4a9c8a69630a57331ac95c53bb8bde387aafed52d2a315b3e04082e52dee5c02b4fd0012d3e3b12aa5d829377a552a95cc951015a3f5c6a2951922ee333c67b982903da0a3cb6c989f2b364f148a6938b2baa5becd6492b91aae3564b67846908ce57f47db93bb2f4a5e9c65c80812c420f34b9299ef1eba100ccc68031308613a49aa59c7aa3217c4bec4fd783da0f8c7eb99c72182146c4a8828f26da48fcc7980ad311a617c081810523ca51dc25589c502565b04ad880750186030480093331d4a4044b0394a6b0bf2554c2f8951015a0a3caf4585fb0be50ec4a880ad07c6146c91f8fd7338e4304783803730aa4e447239901089a549ca19590192a202b41479885042e450aa1dd0c1009a5214261895107c6146c91f98f31fae671cad8807b00ea3c1c800943b300e00dc178874f1d4a4ccc9579900b0bf617c4a880ad07c65464860851b1bea113c17082ef2f6e1f3490d95b100ea5b2c7488e8f054a641c1e2912b12aa130c02696ad28e63d8c771989520e15b2e4a883e3089e3f5cb658df11bea486c86099c70a3651dc09595b100ea4004a8c82e105de5edc3e684a126da42d41e4961512aa0bbc2278df51be20f8c26182b128e642b4cde8ee321d142d64a880ad07c6113c7eb96cb1be237d490d90b52182671c28d9477025656c403a90012a320b8417797b70f9a128491f98f326da2554261804d056251ccb3b836b1dc643a49db93fea16b0cdc85a4e8799ee333ca8c917735ea2e8ca45928f1f226654743929912a265fcb0599512b362b94b4c938b2baa548c9fe96cf2f4a4aacbd391312df64f14a448d4719024cec5f1521b9be20f8c7eb99c70a3637d4a3b8951051e02b410b9142b0bf6bd44a880ad21820f8c28d923f31e63f5c9b6828f338e02041e682e530be486cb60d1e5020e04247db84a12d8225a27ebd0c10a3625441f18fd70e9e07b491f98f32272255c29e93eca47f07b42ab8539247d44e64a890c1227263cc4a89af521823f5c3a2874f0eb64a8c4bf803135aa01d4c858ff12181642e78182f12ce2130c4aa52a383da25441478fd70e8a1d6c8609af50a364ccc951990b0186498420f8222a547333c860917b12a23f5c3a28c6b30a2)))) (q (q (ReplayFast.packedGroup 6 0x69e6d7d9a789f936bec7e44e1fb5f6387aa1adafb2869499ed7d9266b4a36becd284ef5b5f63bd2adddafb2b75440ed7d91029cff6bec73f4e93b5f63a4aa62dafb29894f4ed7d93d2b58b6becd624e0fb5f6383aa32dafb28c93e4ed7d8f92a80f6beca035751b5f65d42abadafb2ae95d66d7d975912bd3a76d7d8e9cb25f6becc97541fb5f6507aae1dafb2b85418ed7d9062a31b6bec8c65a07b5f6681ad6cdafb35b169b6d7d9a6cb2ef6beccbb518bb5f6462acf9dafb33e56876d7d9a1cabd76becaf55037b5f640daa96dafb2a595e6ed7d979aac2f6becb0b5705b5f65c12b9cdafb2e7146ced7d91b2ac9f6becb2751afb5f646ba959dafb25655866d7d9618a0636bec81853f5b5f64fd2b92dafb235d4bc6d7d92f0a1f76bec87d5a8bb5f66a2ab76dafb2dd93e06d7d8f80a01b6bec8065a57b5f6695ad84dafb36116c1ed7d9b06b5eb6bec8d951b1b5f646c2cf2dafb235d46b6d7d91acb5d76becd755449a78a5b6466794492d5d5dc6bb899e4b5f72544d7d9af52a32256c0f69724b5f76bd4a8c89552f0e2542d7ac95135ea2e8c79e8b6b35f62b94c66999512aa379c67b9a4f03da0a3cc5880ad0562671c7eb90b11fce2f8c4ae8d4512a62d542ab96f52fa6208c7cd99f9230261a4635895919021d6cb9e917b31e65b64ca293c520b645dc6679621229a61f4a2b5afbb5ea146c79e8b6b12aa379c5d18cf735f617bc2f485ed17c6693c0f6828f291e401ccca855b0aae5f4c7eb90f91a8a3b144ac8c81285645ecc7996db18d65b648eb875b2bda65147879621307232e4b4f9b8d313e60cc2548f3116aa5e84c3e51d792aa6bec0f690070ab63f5c2f68de70bd243e44ae92ff23ae4de2762c9551fae2574cfc92feb5f76bec408874f0fd16bee147895535ea146c6f3895935f60fc41f7840b30723b12d7ddafb12b26e24a2585510aae379c4aa8fd712ba208c14781ed35ea146cc5a930337625f64b77999731e622b49d1880d0fd251443ad9ad528aa5ffcca2994d00ea598c7b68413344e3b14d4f82eb300639accc39a48b5f76e24a2596db101a32044ac955518d66bd4ce3855731e62554ccb917b25fe2edc4ab8fd71a8a2f8c79e8b6b1bce2e8c67b87e928a21d6cd6a9333291e020401d999519722d549b797d336964f14d7d96992ab2536cc1097a51e61512edc499c703da2554056944ab7136e244ac9a1b12aa379c0f6855b2dd56e26dc48954a0b75824d7d989eb0fb61f44ad56af999e5abab92c28f0ab60fa4b92516da2da416acb3d96712a15c96d7a80812e4a4d4adc6c9591902619ab57d6af371a4e2acf2d52b33c9619e6359866add75baca25544997465cf49e2976d289248826f3cde735ea6a6c4a84de792aa379cc5889509bcf379c4aa926918d6671c0f69a4f1e7a2dac5f1954b0e9e2024b69895b19725d54d7a851b12a234d45d187e933f202b43f88ad5266e20dc41c96890ffa523cddb96bd2d8e4ebccca9b6f2f665f4ca028f8d16aa3a1aaa5cde72da6333c65c89511a6a6bd45d18959190245ecaa5895937122552aa5d9c71fae2f8c6a2895516d63cf4d279269332e31acaaa954b16aa522cda58ef32f6266b4968973d33824f14bd39b849bcf5b4c4ad895d1fae25546f3997112b25dec4ae4de79fae25442ad817f1bce4fdabbdcfd707e65b4c4ad97550a365decb2b87fd2b3e5052b69d6d3338e68cc8a4997112a94526b6999c707d2452409582e5092a5c0c28d99c912a20f3404097551f52379418a8031068e399c9a84fa9ada6671c1f4914902560b9424a97030a3667244a883cd01025d547d4998d1cd23efc6f4996a9f7f25441e680812da6671c1f4914902563ea4cc69a3312b20b9428d99c9092a3c0c7df9b452922671c1f4975535ea146c4a887cd2d2e64148768f0912ad5b4e4a896d30102425c9eb945d1f514f5ed7a8ba312a207b49eb8b5529164a3c5f19a4f2bb63f5c4ae8b6b1de65bd4cca97d312aa68cc7cd8c6b2c120b941e680813522146cbaa8d35331a6674b6392b92bb63f5c4ae9af512a207b4b6982e5079a0204baa851b0e9e2314d1852b999026d2cb9e92b8b4636234d188e692fa95b4e0568950abb7254404090970a360fa4aed96d307124352d19c95134662544d7a99fb01025d541c4838b2af167ee4a880812eaa07c4cfd99c31f5167eed198950aeab0a3c4a855cd97464534ae69754a0270de402183d520254dbe93d8ba326dd515e9c58f30a7432564a2193a11d39510e7e488092886515a91cd23912b9671ece399fb2eb65eac4a89af51fae6ef44ae82990266146cbb7895525fe00ecdc784a9305a6a24aa68f0705c25d14bca842533f2399cbf68958b38f33dccfd975b1a6a54644a899c71c3e39fc4ae86d10bde6bd47aa8ad52bbe2b945d1895717723ec4040940521164a4465c919526c662b44aa8b6b342a37ac9399b592756333cc118c6b22ee539aacbd519199e45dcacb59fbaeb634d4bd5951912a2254c5aa99fb17464eac63598512e9a5b1c797895d1fae387c9dd93c315ca2b544ab8bb9280a535c9d2912721165824c119afb19ee686467b8b5512a667ecbad8f2f12ba3f5c70f93c327762b94a6b93ab18d6255c845895117462b549d294051772449cc119afb30a25824a8c8e7f0da246b4bd5974d2d8e34d466791772ef66754ba85a199902) (q (ReplayFast.packedGroup 6 0x2b947c4960b2e7e01348f295870a5226842918df105c2113ca6293ff2faa1284740877529415cfe4a880ad2cc25b1c67b8d353052693c63f988316d65cfc7bf97a922da566caba95d5304251c475497c8a9435284831517591922dac8ba936f36965fa4c4851e592a202b4b308fa5286a46bcb8e8fef12ae4594b0b988d25fe68744ae948502123edc082810723ca0b84177844f23da4ffc25084a51cee3a044b4548592a202b4b308fa51fde255c8b2961725fe68744ae84c3009a52143a782b1051e450c03a947920020b6c178836b24da4abcc0890632d6e1dd4a3f51af92a23fbc4ab91652c2e4bfcd0e895d290a1d3c056828f280e07bc0f58275345a69b48d791031dea14c4b5e91292cc2561cbbe9001009a130c7d28df105c20bbc22793c130760daca3b91ed09421294742820f1cee52848a1512992a214c47f79165345a3bd48818957280e69b40f798292c2e4bfcd0e895d286a2f8c69a80ad280a2e8c1479a4f176e44a4d7d942ea2535af45aa8ad531422b94a458f9122f23e2489495512f5e4a3c9e398912de62f347d082071e3262eac48cc7f310633dc7bf97a922da566caba95d531226754b3353c192a202b414791e527826e527f7c95122ca02b41478957280e3fbcb2c8495286a25540bf82b12e3a69c4d3681ef06260b6c8d797032e0a083cbb2521d92a20f4c90e565992aa25447f79165015a05fc158943534e20c4cb2c947122c959664ac804d09765964c08926d30393fbe4a88fef1f6e25440c3907701d250d44a880ad051e39fc8228e6d0aa665bc24a82e12e053fbe4a88fef12a245944ac80ad00624054a19506392ae501c831950eae07255ca038fd134da5c0a8b2c95122ca5464a1a80ad051e3f4473682b112a945964a891652f0e0cd419c8323065e51744ad8081015a0a3c8d9895112b60f34a29852d286a0204a8c80ad051e255ca038df5350e396c734895d2e0643a48c8967103d611e423b827ea3673edc8a1516592a2256c1e68081051e4592a2ec95112b602b4a2e4e7f92a202b42ac82b320895e1e4aa8951286a256c0409519015a0a3c4ab940702fe0ac4bc3971d34e207bc7e89a6d05b20c4c8d78531092a5d94217521d8a524872a1ad43512a940364a883cd376949e65aa9278a86b50d44ab900d280e39fc8d957bb92a20a540eb81152f753ece7d9900935f65392a1ac951286a07bc93d99c7056a65c44ad8081079a5c4c4ae84b502926ad44a894352e2625740a499c7096a65c44ad83cd01025e1c15a9aeb361207bcb7c880922426cec78887232dbe37d4d289605204a6beccab5ab592b26ad4187804d2ec237b46f78037248a0414ca190fd2026538ca66985506e6446cdcf83d7315e07740ed902d093e12648759a3923815d864a88959009a2574d5a8149096a49ec0409787056a40340f796df2ec2430c1fa962905e2504c8fa96fd07ae68ec29b8e3f31665102b89c95132e2256c1e68081056a50d4d759b09201a07bcb8996f91f92462c74e95eb36aa40dc29882e71fda48248749bb307763c1c890c95132e2256c040943535d66c24a718809224165c64a899c732e246344ae94353612510acb8c95932e24bfaa21ce9d35f6510a8c6c951286a6c24ce3918d27a6421c4a8918d286a671cbc39aeb36124b84a1a9aeb338e6ad46fa97592a2a387a970d6df248a53c4cb892e112b25be4a0653d392a25e1c4ac9ab532e24914b6fc95102920ad480681ef2ec25b7c9e9808b24ce3c0a8c6d43535d63c44a8a8e1ea86b2544ce39435231a387cacf85f30be25e1ca7b81e521e65784cbb8951338e387cbc3918d29ee43ccacf808105b2538cd4292a104123d62cbbc95b32ee4ba424a82db1f6e4c24bc59142a61308241058426a9ef2544a7b918d0292387c15a9309338e567cdd18959096a50d41f091c90bde17c42f9959f338e40c491c98e5292252e402099f2a393472486194f125c21d3ca0654f7ac0a39fc8d95ba392a250d4ce39ba312a653dc09692451e0e0a64c398e1eb74746340a499c732e2256cdd18df3273643ec155997112b66b1486281e303ca64829cdd9c7273652ac2989b7eb7472544ce3997112b60204a1a8e1f2b3e17bca719ba2a31b43ec4ae543592a2671ca1a99c7096a05246fa918d12a24e6caa19919266e0f34d03895aa86b2574a1a918d092a0b84d61895125fe671ccb893a0b587514cd618e692e0550d64a883cd12b650d497f591992a2550cc8c9337340e46b42989739241239a472d91ea9beb37d46f882e12d396ed64aa9713ae2625444ac9ae1376a699ab89dae112a225640269a672e2665c44ad94531bee07844a8830f092a5bdc86184bb34ce0ad4026927b2d9e630cb7e829531aa3edc78392411c9a0ed4a6998fb203d534e4a894d3325202fc81f5bb592a20b94dda92feb5c32544ce3948102ce254cadd818135c231ac6408be324f62e8c79e9a4f16d64a3477999952fa65b644ac955516aa33dca8c917b2a5a6d2c69a99ad36a24f14c66914d2b365464a968d3516d66d2cd6c8fc9338e693c5f18ba3199e60ccaea930f30fa5dc43ce94f9312a5cfa80fd01f2a2140fe1eb8100b1ab3f24c6a4df792b20c3c6fb8df51cb640fab89d2ff12a16246c48962f2e266082c66d14d22d96ece4ad807f37654e86d7d93a0ab2f6becacb55fdb5f657f294adafb2529) (ReplayFast.packedGroup 6 0x6a7cc61917b376a0f344a85bb5b76a2574832844f26fd53bea778fa323fa0e746f89519325e1e549244df1a0ca6ed46f8895d21ae5f54b0391e724724cdca4882ef35ea55247bd551192a245ec14795112c2249b43f85065a35e25440f0828f30525c048328fb71bfe0362ddad1af343a6ed290ec0ad12a16e768d78951286a699a8bdc75b286a2f8c8bd9b9d197248743a787452f361d3c4ac917b09862552bcdc95d1a8a5e6c4aa8f3d297a5f4cdc695fd1a6a46bc4a889593762131c25897bb1902555467b9596af7746bc4a88d571ab25ecc232803706e65eeca93521da35e2544a1a9bb122f61d3c4ac84b9095a1d6cc1481e1051e125423e8745090211ec90e988120ce460c05e80bb34c65914ba190d4b73b25448d79829010245ec3ad81e1051e1d3c3a28959079a14b4dce98c323060b94d7b824d329a51548ae9701094a1044a81900d12b9540e4e484bf2a0545ee3a7875b0eb21d148bd87572b8656ec4ae8959351665e49cc8955235e25444ac967105de0ab40f0804d308e05247d9941f211e0934129803727220f5ca93d527266556ee8d78951286a699cd708954a2f746bc4a8895919021d14aaa8c6b22f6333ca1a982917462f8cadd90390bd23b04944951915ca33dc56a90fb25e245dca02919512ba351c69a999520765f4cb6c975119724be47c48e8aab7725643ad95bb1d263c34d959979308e2552786d5bb1d262564786997992a246bc1b7836d06e20dccc1481e1051e6ec4cbc8fa50a6214a429191b12bd6402cb02910512b93c368d795bb0e8a1d6cdda8f0d12b225448d7895d03c20a3cc149bb128b64ccc99c8037369e65e493e85312ba556ee56a8951235e256499b95bb360e3944c14875b0e8a2574da7943d010232e4449951922ee6ec469a8e9919025554635875722f6333c5d19a4f251a4a3c7f887fd365602f40618cf7301e49b4a8e98472ab62be4ba88ae5291a49f45b4823d2db26654940975c9fe325448d7895912ba3c343a2875b28b64ccc01b903505e23fc47814e51a35e2544dd89b4f12ba60a40f0828f06e60dc41b78fa532f2394481a927d026214a47bc949106920d2cb02854120f2392cc6b80ad20b950f68d789513052078414791832e0250f401b837336564cca8d7c951235e60a41478957280e58644ad951901024acc4ae852d1c7a38cc71d81ef1fa269b49fa9af52d4e224c447947f08d6537a959c951305258644ad8081235e0a3c959853136ca38f2959c9572b764acab0cc951235e60a44ab9435026258646f795bb36ca4acc29890b91c8238dc7a789549bdf25448d78def1be6255cb2797b3305204c469a943517c633dc5db8ba32c364a44056828f12ba351c228972503de4a24dce9b3519725f4c94c91630a624acc99b8955056204fcdb3971d1cda2d548bc96c52c16426c03a821b28f2478cd3b82f11ece565a84dc951286a2f8cc1491af2c362edc056972503de4a24d9a97d317464a4494c89572c9e25748b1853125662554db38b5522f25b14b05828f056239b4b8e933702626e7465c8451213631acc998e4f08560b6ca3c4f4f92a256ec056828f05625c747368181112e581c7a791e09c9f254403a828f326610ac19a83311c9d426e4ab964f1a8e37bc6f997b31a6a33dcb4c9596a2c72544c14828f286a38f48b1807507ca255484d8950ae4b46bc4ab964f12ba114409894072e4a6bd42989337310958664ab964f0262501cbcd96191d262574b92933708a214c4c4251af92a246bc4ac8955009a02b4b308fa52b0e3e4cd6094f11e0e601cb30958722ca46bc4ab895512b201347d28f93249256ec9598791325d601e4ae84c3300e49ac0778feaab0f25448d789592cc23e944aa804d1f26561c4a88fef12ae4594b0b82e1286a2f8cc148ba315ca4a6c9478ad5291a498cbe991af285633dc4ac96611f4a45ec69a8c81280a4bfc93692af311a1fc463596d9313e566cc50803b2e2d62864a8943517c660a45d18ae525364a3c56a948d24c65f4c67b89572c2e34d4d278bb716aa3e24c509127278a5124aea957535b251b49874f9392a225644ab979b1f2625747869806a5ff25447f7895722ca585cb308df12f6650d45f1982917462b9494d928f15aa523493197d3235e50ac67b895525fe25648bd82b11a6a32040569405176e52c44ae8d4536ca3e6c5b59b6718d649e4cb39b992db24f14ae697e52a565ff2b30c951015a5982c46d26d302146be4aa895105624594056828f12ae501c8d7988d286a593c3a793b3050664c40c0817d28f207bcdb29a2d34da0b6c78899e512ba3bd4b5e853122524f04b30804d09863e94a42958720020bc425084a5020e113cbdb90ad276e0daac46c951051e07a40bc8288a35f2544c149435015a46bcdb38b5525123fbc4ab91652c2e623497f9a1d12ba2f8c3a782b1280a2e8ca038ad52cc23e4493196f52fa63e044a8943517c602b48d7928930526d9c5aa8f9124c65f4cb308fef0e9e255c8b2961725fe6234ddd971d343a25745d18531278e14c48d78fef12ae4594c46874f23ca62ac3bb87750fe21e44c8253c7a78e6784b768f9516aa50d45f1874f12ae585c69a98291746693c5db917531556786cf096ed1f2a2d54a1a8be312ae585c69a98291746693c5db9174b3c351fccf0901529e13e06cf292b31f02695c99b91033206))) (q (ReplayFast.packedGroup 4 0x6a7c4ac951d376249b44069585201a631add8d1af12a250d4c14828f03c20204a8e9bb12f66630cb638be3373a3cf4a5e97d321162e8c5dc92912532693c5b5971516aa522c779954f2c166a7c6409883313e333c4aa917b055654646fc8fe31c1e34d4da594f92f525db4b5792b119ee604494a95d518d6351cbb8930eaa3b25448d79a9f12b20a3c0408df922f65474a7a8e06b53f46bc4a8828f305202040f0971512a625546fc9a9f055645ec4049a1d29ea25740a4962f09865c047049154ae0325448d7895d37625464c14808103c20a3cb8090d705c60bbcda797d524724cdc3ba96052eae1e743e0562f92a246bca1a982903c2630cdd896c717c66e7479e94bd2fa6422c5d18bb925224a64d278b6b051e0204b8a8b5529163bccaa7960b22f66d2ca7c962f12a668744ae903b1a8e333c4aa82ab1bf23f8c7078d3518fe5ea467b8ee49bf302b44a8559fa2f6567c3f45b9d92a246bca1a9829010245ec0f0828f230608bc11a9b9d01663f8c6fc8dfb2a226b048fb5b9d92a246bc0f0982901020a3c8c19b9d2a3208d411882372e2a254cc61852d3762501c8bd921d353e53bc4a891af03c260a4040828f230608d490e9b9d2a3245ec7889bb5325e20343ce879528ca17b43f95bb592a246bc147982901020784b8a8953373a) (q (ReplayFast.packedGroup 3 0x523c69a99952fa65824b4c9596a35f25448d79435015a60a45d19a4f17c625545b582ab291e3f8cb9e816716aa6d2ad70c955235e699cd708951235e50d41558c8112b233dcd33918312b632e48bd982917462f8c4ae8d472b3e25448d7895d12b250d49369bad101a02b4a40958528f2394cd935bada4da50d44068951235e25742619bad290260d40be947926720bc481a559fab3e60449448e0f1fc6555469a816720762d54acb8f9136c6619a707c951235e0aac7078fe2aadf46bc4a8828f2ade54dad33d1af12a250d4d33518392a246bca1a9a6712a246bca1a8955055660a404081e1051e460c6fc8fe302fa) (ReplayFast.packedGroup 1 0x460c4ad9ae128e225448d79ae134ce45eca1a9183015a55bcd3c895d2076351c6359851251233dc65c982917462f8c4aa8b6b1c1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008840000000040001000000000000020044020000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008840000000040001000000000000020044020000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008840000000040001000000000000020044020000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 86, 90, 101, 156, 174, 210, 215, 219, 235, 250] 0x400080008840000000040001000000000000020044020000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)

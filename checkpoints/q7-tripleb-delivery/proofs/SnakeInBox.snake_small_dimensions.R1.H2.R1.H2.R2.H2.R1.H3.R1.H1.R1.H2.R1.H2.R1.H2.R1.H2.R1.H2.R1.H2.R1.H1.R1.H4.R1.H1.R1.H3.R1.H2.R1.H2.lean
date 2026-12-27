import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3545a875)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13a8c4)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x720dc1a833)) (.fork (leaf 0x13623c45883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x133836)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13de744e6)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x79072)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xc7d8830e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13365f4bc)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17a2ec568ab)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13683c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe3dc037e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ea1d432855) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12e8ac)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xea1cc32863)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x110e1a268)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x143856)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xda1341680d)) (.fork (leaf 0x2022043c871) (leaf 0x1508f0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x105e04262)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x122814)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13866927e)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3ac738e3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11c63126e)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xeadce252)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x15069928c)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xea1cc32835) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12d82a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b846)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xea1942a845)) (.fork (leaf 0x15e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10de14426)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12589a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x14167b284)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3b86f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x102dfe3fa)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcbd9031e)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13f8ce)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c678c7)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe214426811) (leaf 0x118e2a26c)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe75c738c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14ce9228a)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x4e01c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xfcdf23e2)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc4581300)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12f65727a)) (leaf 0x1151dd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c5788f)) (.fork (leaf 0x13625c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x113e2026a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x146685286)) (leaf 0x1161ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xde19c17827)) (.fork (leaf 0x13224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10960b264)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x123816)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13ae6e4da)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x11a804)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x139842)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee5d53a8)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x148860)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 36 3 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1d439865) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xf45e1258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb9d6c236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2b44888d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10ce12422)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13f6774ec)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x640a813024043084)) (.fork (leaf 0x1021f43d86d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca13422843) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1346614c0)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11762744c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe5dc4250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14585a)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xfbdf025c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc2d7e23c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12d653278)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f44087d)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x111e1c268)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdf5b736c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x145683286)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x151872))) (.fork (.fork (leaf 0xa212422809) (leaf 0x107607262)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd1d9c244)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x139e6c280)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb1d5c2b6)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e635270)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xecdd2254)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x152e9e28e)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf21d432835) (leaf 0x14b866))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf85e925a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d88a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12964b276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1348b8)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14267d284)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1322240c809)) (.fork (leaf 0x2022043f879) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x103e003fe)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13766727e)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c668cb)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1298a2)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14685c)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x6704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfedf63ea)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xc658523e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13165b27a)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2d4568a5)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x114e2226a)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x148689288)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19226444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10a60d264)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb5d64234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12263d272)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf05d9256)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1576a7290)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23dc738d7)) (.fork (leaf 0xf21d439865) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x125643274)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x10c611266)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd7da8248)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13ee76282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc3583b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca12422843) (leaf 0x130830)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x120810)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x133e604be)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac578ab)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x116e2626c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x128820)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x149e8c288)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc39867) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x11e80c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c440871)) (.fork (leaf 0x16224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11161b268)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdedb624c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144e82286)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0d40e815)) (.fork (leaf 0x12622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x106605262)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd0d9a244)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x140850)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb0d5a2b2)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1388c0)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x12a824)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x14785e)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf75e725a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbdd742e6)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128649276)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xa213c2684b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10e615428)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x141e7c284)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1035ff3fc)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x121892)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x136e6627e)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c6b8c7)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13783e)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xe7dc838e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x14d69328a)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 23 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5602c)) (.fork (leaf 0x1021e434839) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfe5f525e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x11f80e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13065927a)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bf))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11462126a)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12789e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x144858)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x620bc1682b)) (.fork (leaf 0x19224444809) (leaf 0x152874))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x109e0c264)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd45a1246)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb4d62234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12163b272)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12b826)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1566a5290)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1d439835) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf55e3258)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbbd702de)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126e46274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x20230440841)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10d613424)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1428d4)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021fc3d877) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcad8e240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x134e624c2)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x11862926c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe65c5388)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14c69128a)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 37 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x10a13f) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc357f2fc)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13d84a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3345688d)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1358ba)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe05b924c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x145e84286)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x15a29416825)) (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1328b4)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd259d338)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13a66d4d8)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f637270)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xeddd4254)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d432835) (leaf 0x160eba296))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf95eb25a)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbfd782ee)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a64d276)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x20238440861)) (.fork (leaf 0x14224447889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x110619268)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x142e7e284)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19222424809)) (.fork (leaf 0x2022043f841) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1318b2)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xced96242)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x137e6827e)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c678cb)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11b62f26e)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe9dcc252)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x14f69728c)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x6d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xff5f73ec)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xc758723e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x132e5e27c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c578a7)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11562326a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe35bf24e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1622b41882d)) (.fork (leaf 0x11e23445883) (leaf 0x153876))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10ae0e264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb6d66234)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12363f272)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf15db256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x149862)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12c828)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x124e42274)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15626c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1338b6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13e675282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1ec3583b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc8589310)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x133e6027c)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3ac568ab)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1368bc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe45c124e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14968b514)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea1d432835) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfadee25c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc157b2f4)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12be50278)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xee1cc33863)) (.fork (leaf 0x14224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x110e1a432)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12689c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x144681286)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xde13c1780f)) (.fork (leaf 0x20220438841) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x105e04406)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x122894)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1386694d0)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738e3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x138840)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xeb5cf252)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x150e9a28c)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ea1d439865) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12d8aa)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbd5732e4)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b8c6)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde19c27847)) (.fork (leaf 0x19e27c4788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10e615266)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdb5af24a)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x14167b4f4)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3b85f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1035ff260)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121812)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13666527e)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de39c678c7)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x118e2a452)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe7dc8250)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14ce92522)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 29 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 44 6 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x4f01e)) (.fork (leaf 0x106a0b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12f82e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc4d82302)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12fe5827a)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c4f897)) (.fork (leaf 0x16625c49883) (leaf 0x2bd))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x113e2043e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12781e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x146685508)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee19c1b827)) (.fork (leaf 0x15224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10960b414)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x123896)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13b66f280)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb4561234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeedd63aa)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1488e0)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1d439855) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf4de2258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba56d236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x126645274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e27c4888f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10d613266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x142854)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1025fd260)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xca58d240)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134e6227c)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x117e2826c)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe65c5250)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14be9028a)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x85)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c868))) (.fork (.fork (leaf 0x10613f) (leaf 0xfbdf03de)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12de54278)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1a22c448889) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x111e1c436)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdfdb824c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x145683504)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xda19416825)) (.fork (leaf 0x14624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10760740c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd1d9c336)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a66d280)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb255d2b8)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ee36270)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xed5d3254)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 24 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf8dea25a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbf57723a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129e4c276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xea1cc2a853)) (.fork (leaf 0x12223c46889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10fe18268)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdc5b1360)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15222414809)) (.fork (leaf 0x2022043f861) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x131832)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xce595242)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1376674cc)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac668cb)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11ae2e26e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe95cb252)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1468dc)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x6a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xff5f725e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xc6d8623e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e8cc)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc578a7)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x114e22442)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe2dbe37a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x148689510)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1922a444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10a60d418)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1418d2)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb6565234)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x122e3e272)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x157ea8290)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xf21d439835) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf3de0258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb956b236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x125643484)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x10ce12266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xd85a9248)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13f677282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2402803004003004)) (.fork (leaf 0x102a03) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1308b0)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13466127c)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1722dc5a8b3)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11762726c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x149e8c516)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023c470881)) (.fork (leaf 0xf21dc39837) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11e88c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12ce52278)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e440879)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11161b434)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xdf5b724c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x144e82502)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xba1540e815)) (.fork (leaf 0x14622c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x106e06262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd159b244)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1408d0)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb155b2b4)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11de34270)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12a8a4)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1478de)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xf21d432855) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf7de825a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11d80a)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x128e4a276)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xda1ac2684b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x134838)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xdbdb035e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141e7c4f6)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3783f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x103e00260)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xcd593242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x136e664ca)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c668cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x129822)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14d693524)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x5b036)) (.fork (leaf 0x1021e42c839) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfedf625e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11f88e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130e5a27a)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x114621440)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe25bd24e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x1448d8)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x109e0c416)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd4da2246)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb5563234)) (leaf 0x17e2844f89b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12b8a6)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x156ea6290)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(finish h)⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 77, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xea1cc32855) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf5de4258)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x126e4648a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xda19426845)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10de14266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x140e7a284)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11620c05803)) (.fork (leaf 0x1021fc3d85f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x102dfe260)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xcb58f240)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13f84e)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x118629450)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe6dc638a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14c691520)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 33 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 29 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x87)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc3d802fe)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13d8ca)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x13625449883) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11361f26a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe05b9370)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x145e84506)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0xea1941a825)) (.fork (leaf 0x18628c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x108e0a264)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd2d9e33a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13ae6e280)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb355f2bc)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11fe38270)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xee5d5254)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1546a128e)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 42 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xea1942a835) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12e82c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13c848)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd219c32863)) (.fork (leaf 0x16224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x110619430)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xdd5b324a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043e879) (leaf 0x150870))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x105603262)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xcf597242)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x137e684ce)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac678cb)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11be3026e)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea5cd252)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x14fe9828c)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 24 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x73066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xffdf825e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xc758730c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13365f27c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1622bc568ab)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x115623444)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe3dc024e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x148e8a512)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1622bc1882f)) (.fork (leaf 0x13623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ae0e41a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13de74282)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11b806)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a844)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1498e2)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37a2743c59f117a1662742c8010fee0ffa741c837036e21cc0d94dcd90761bbc6e686f29d0320c4186805f014139fe16c82d71bd13906720883c9cfb0ae415f8dec9cf7329c65b4e139c262bf273cce1315f539de7098af89ceb384c57b4e739c262bd2715ce2b141d39c67158a0c9cdf38ac5054e6d9c562822735ce2b140d386670c8a009cd338644ff4e679c3227f2732ce1913f5398e70c89f89c3b38744f14e619c3a278272fce1d13bd397670e89dc9cb738744ed4e599c36262a72bce1b1311395670d89869ca7386c4c24e519c4e25a2710ce2112b1393e71089569c47388c4a54e179c462522716c93b1c5a385c4964e4d9c5a24a2725c82d01dd3926396883c9c8f20f438f88dd0e41391633b87749c8720f4720c73b0e3938fe2cf88b10b3938f627686249c7720c402080a09c730f0c1e6883f1c6f14a42ce4e358b4614842c04d059a0a37a2719cdf3097612d2718cb110cf62c4a709caf11bee2bca706c7610ec637aa707c1250b0533861478ce1052d38764eb8df513b138664fa89f71c2b14d429b883701d620fa708c9e510da279a70fca11142638960898553106938ae5018dfd140938be71789b3138538be7178e2b1c362634714897f1c4a25bc710895f1c3e384470a8e191c3a383c7068cb5196623ba706ce0d11f9383e707890a9c3b387448a4e199c32248a70ace151265384670889429c3f387c4a84e2b9c3638a47138e211c46267c4d08991131625ec4be897312d625644a58e2b1c2e384c495892d124e246c6bc89189c5724ec71589369c5f268c4d84e2d9c5a245c6f889189c5b384c48d4e2b89f220ca70dc9811bf6260a714ce271c4a25b2713ce271c52386c70b8e13127a24fc49b892b125a249c48d8d77123138a6711894c9c4f38844ad4e259c4a388c70f894e9c4b38844ae4e23928a37e44a34e2192a637cc4aa4e1f9c22386c4a04e119c2a38444984e159c3238544904e199c3a38644894e1d9c3a387c6598cb111d9387e70688fa9c3b383c4844e1b9c22385c4974e119c2a384448f4e159c3238544884e199c32386c6588caf11d5386e70688f89c33383c4834e179c22384c48e4e119c2a38444874e159c2a385c6578cad11d1385e70688f69c2b383c4824e139c2224347098e15195632a44724e159c1a23ca709ce0f120138467088e13195a32ac4734e139c1a23d2708c9031c1f20b447f4e0d905223c2705c0091156002a704c0091152002a703c009114e002a702c009114a002a701c009113a002a700c009111a002a6ffc00510ba001a6fec00510b6001a6fdc00510b2001a6fcc00510ae001a6fbc00110aa000a6fac00110a6000a6f9c00110a2000a6f8c001109e000a6f7c82f105621226f6c82d1052211a6f5c82b105e21126f4c829105a210a6f3c00b104e00226f2c8210015378e3ec800a9bc31f5c0054ddf8faa002a6eec7d30015376e3a9800a9bb31d440054dd78e9e002a6eac68d000d374e34580069ba31a240034dcf8d0e001a6e6c685000d372e34180069b931a040034dc78cfe001a6e2c67d000d370e32e80029b83196c0014dbf8cb2000a6dec657001536ee32a800a9b73151c0034db78a8a001a6dac543000d36ce2a080069b6314fc0034daf8a7a001a6d6c53b000d36ae29c80069b53145c0014da78a2a000a6d2c5130005368e27080069b43137c0034d9f89ba001a6cec4db000d366e26c80069b33135c0034d9789aa001a6cac4b30005364e25880029b2312bc0014d8f8956001a6c6c4a9000d362e25380069b1312940034d878946001a6c2c4a1000d360e24f80069b0312740034d7f8936001a6bec483000535ee24080029af311fc0014d7788fa000a6bac00708f600126b9c00708f200126b8c00708ee00126b7c00708ea00126b6c00708e600126b5c00708e200126b4c00308de00026b3c00308da00026b2c00308d600026b1c00308d200026b0c00308ce00026afc00308ca00026aec00908c6002a6adc00908c2002a6acc00908be002a6abc00908ba002a6aac00908b6002a6a9c00908b2002a6a8c4570011353e22a80089a9b114c0044d4b88a200226a4c44f0011351e22680089a8b11240044d43886e00226a0c435001134fe1eb80089a7b0f540044d3b8632002269cc317001134de13980049a6b09c40024d3384de0012698c26d000934be13580049a5b09a40024d2b84ce0012694c2650009349e13180049a4b09840024d23847e0002690c23d0001347e11d80009a3b08e40004d1b846e000268cc2330011345e11880089a2b08bc0044d1382020012688c0ff0009343e07e80049a1b03ec0024d0b81f20012684c0f70009341e07a80049a0b030c0004d0381820002680c0bf000133fe05e800099fb02140024cfb8106001267cc081000933de03f800499eb01f40024cf380f60012678c079000933be03b800499db01d40024ceb80e60012674c0590001339e02a800499cb014c0024ce380a20012670c04f0009337e026800499bb012c0024cdb8092001266cc02d0001335e015800099ab00a40004cd3804e0002668c0250001333e0028023000d33360028021000d332e002801f000d3326002801d000d331e002801b000d33160028019000d330e0008017000533060008015000532fe0008013000532f60008011000532ee000800f000532e6000800d0005) (ReplayFast.packedGroup 6 0x1b445b350118bf220da807c72d0e5209e4147500d9026203441f825b06c1402e1e688390f9a0f1c41f500981d20d7a803c297200b217c149500384a620ea800c837036a3f0c1af8cef1ef93ffe3fa87f110993ff63fb87fb1076094c1a64ffb907a3a347b84ff98f8e3e043cb4ff784a6107c1a64ff58e1a1c244264ff3849e0da41a84ff1906202a442f80a49fdf094c207834c9fdb20dc2688eb89fd70f2c08483969fd315542ac8dea9fcf088c41b865110653f9610581f49fc706040bf8de89fc3134427f4fdf8a6616527eec11103e93aa63df8ea89c5b035c7b14e1b85fe1c4441d4e29892e1264713c2b3107138be2b385691bd5395e192839f069939661ad883e9c3b37c42424e198ac615746f54e2b96ca0b145b34e118e3a20f27eccfd91c2238ac70c8e6113e6387472c8e571c5e389c7148e1b13a627544d18e2d131e27144b0808f106138b64b4897d1c5a26444e3897309ea20ca716c98b12f226244ce89ad136626fa72bce571332268c4d54e59934639644d689c11c5e2752708ce1f14393f665188a2f1fb2287c7088a209fb339844f78e691ce2388e70f8a1a9cc339847118e2113823f6472c89ae9c47274471089b3137938867ec89a313553f6e72a89949fb3395472b899a9cab39547ec8fdb1c42388c7eb8e2c9fb738c44b34fd99f7625da7ebc833126e126449a4fd595c638045724fd3963e37fc5904fd1907a2cb43568b2e9f9f20f45f3874117c93f3662583b318993bd677a8c77082631d277acef51081394664b8e0919313f2e64f8e0b1941396672b899d1cb23eec714897a9caf395c7e58e311ca13f2e7dd89789c632584418806b12c53f267e48b13162238c412f883e9f9320e4588867916253f1e0df818f1f8b018c4184fc3835a20da7e0c83d1bd61a7c38e4fbf863a3af27dec8411dd21f927ddc9711e4625ca7dccb5f16e62dd45b28b6716b222645a74fb7958208245614fb59bde37ec6f64fb38a52166a74ac60b0c123a527d8c7a90f313ebe3cf88df0f313eae615837318593eb641c87c71d523eb43388faa9f5b3e043604fab9d5237aa6c7c5991b56363c6f74fa98dea20ea6d5c5951b5616627d3c2d5059637b27d2c83701c23dba7d1c15b024d3e863f288409f3f06dc41b4f9d8f3223143d04f9b87fa21027ccc83309da191427f4f97908220343aa87e49f2b20d408883a502553e4e2be88349f0b06ec0de81c11bda0b1c7c2884a9f23058c0b28de89f1f0a5c6708355069a34d46878dec9f1b349c6f64f8b87360e8c4254f898cee1c127c3c03f10693e161cd82c9052d3e0e0b2805a9f031a843538dea9eff0e84193834c9efb0da41b58dec9ef702240458de89ef30cec19c8de89eef20e415b874b1065366641985031b3213fa7bace7d05213dce377883a9ee31c8441e4f6f837a06d27b6c1bf1bd93dae3d587ad04a60a3a7b4c06901413d9e38c871b1bdd3d96391883c9ec7063443281909db3034476c4f6186d603441a94f5f820e3a827aec36110e20d6a7adcb8b0dbe2e327acc6951bd53d5e41e86950e3d3bd663a8c771dea1fe441d4f558c2618444264f538b3a22bc2cd4f518e2e1c546f74f4f8d2e1d843cc4f4d899a38327a5c41f05d53d263ac87571bd53d1e15888389e631d147984f45949629827a1ca9703862a627a0c54b1d513cfe3328dee9e7b203479dc6731e731c1445986fe9e6f1bdc41d4f35864a3b5276bc6770f963b5a799c705116a1c0a798c653104938e61e58e389e5f317c7028c609e5b22140fa4f2b985630b43c387891bdd3ca66f786650ded3c9e39f8e9e9e4b15443ce4f2389a620ca790cb8717393c7e2a887c70d261e6a78ecbf11c062fca78dc7c70f453c4e6408f129e33226c1ff4f178c0620da78ac32507f1381e7038c8a9e27381c6444eff9dfe20ea788c54b0a5e3ada787c31f1e013c363bd883e9e133c242824f0b83ee220c0f94f09915e141a783c8090c922092782c5570f3d3bce4068ef29ddb3bb441b4f038cd21c0a780c841085a3b5277fc2ef11220bc277ec54d0c6e3bee2d2859c9df316942d4884c9def30ac1b68c2c9deb31d42108c769de719dc37e4e07990a381c6434ef18bc617846f54eef9d2e1f92776c80f0a6617e2775c8371d72204475d85ff1b5a37ba774c5df0bba37aa773c5510f453b9641b8603119a17ea6d8cd9f1b6237ba771c595117e165a770c67b107d3b7e6d08dee9dbb200c405884c9db719bc3604ed986a222441a94ed59082059c76a4ed790721b0c46b86c09b9b373441d4ed588220ffa769c83d0e761c8a768c7ab0aa23b3e3e386930f353b3641c8ec911260ac2765c6990f353b2615a88389d8f176c4204ec59c0e10e2761c3fb10813b0613d82771bd13afe03684c110753af61a683551a1e0da46f64e8984fe3a2275dc6fd1b921c0275cc837102217e275bcdf50ba6147c28c4eb581d20d5a759c8410ba63ac63fb87e69d5f20c4103805d01493ab62dd85c11d153aae103816d03f13aa629785949d4f37d428f85550a313a960b081fc9d4719cc37e4ea183fa22240fb4e9f8e0623543804e9d901a1bf274dc6c511a61b1a74cc83100d2081c0524e978eba1d7c6f54e958d9e1b346f74e93901a2102748c7330e7a2132747c42f103e20da745c70b1d153a363958727109937366e686f31d171c3c6f74e8984fa)) (q (ReplayFast.packedGroup 6 0x459e5ea8e16a2cb2ecc5e3516397622f1a8b0cbb31789457e5d88bc4a2bb2e1c5cf515b97122e7a8accb6116ed455e5b18b76a2ab2d8c5bc51539cba2d2a7e4cfc91695384e55e8e12a2a32afc709512d957e44b28a7ca95155145365498aa8a2972a54555514994d229f28a3ca6b14fd3f667ec8a589cab3f6452b4e619cc239544cb4e61932626a273dcc8f1cf5397e6468e7a9cd3323c6494e71991a324a8a2d1451481388e8a28a3e9fb345147ec8a429cdb39b45145145a28a388c7388e691cbe39844f851459cda28b28a1ce6d145539ee6488e7a9c0f320c7034ef598e63bd28a0cc711de940c66379030a27f31b48184f2f98923cba89ecc471e5d3f5e6228fd6a277310c7eb4e4d988239327e7cc3f1c99385e5f18e169c9f2f847274f1d97be3c747e78bea9e3b3c745fb5139974644de5c7913596fa44ce5b4913196a644be7e88b3c9cbb2c3472e4fc9961e3972732cb0b1cc9399e5848e669fa72c147374fd19ce63f447e98b031f922c527e9cfd316453f467e88b309c272b44709512d95a6384a73ccacf1cf1405e5668e789cef2b2c73b4fd5958e39d2739d12b1ce63f54562901715b13f567ea8ae6a2572abc894ca9b224f2a14892ca6f2247297c890ca491cb728d4731ce1f144539ae4e58fba9c3f3f3470f8e6b1cc627a44e48e5a9c3f387c50a4fcd936e39464c989a49ca7249c7294fcb924a394a73dce7b1f96394464e4fcb9f96329273dce7b1f9a394464d4fcd9f96328a797cf2f18ba3f346294f2f9e5e319a7ebcfd718b63f346284fd79e5e3192726ce4d18b23f346274e4d9e5e318a70bce171f9e2fba70bcf1d17f5393e7278fcf17d9393e78e8bf89c6338c47e78be89c633c745fa4e5d9cba38c47e48b1c9c633f4c5954e5d9fa22ce2732ce651cba3f2458d4e5d9fa62ca2732cfd1166d399e7338e651f922c62732cfd3164d399e7e88b349cdf39bc7338fc9162d399e7e98b249cdf3f445994e139c2639bc80b8ae09cdf3f545774e799cf239bc80b8ade9cdf3f545764e779cee39bc80b8adc9cdf3f545754e759cea39bc80b8ada9cdf3f545744e6d9cda39bc72f89ed1ccd39b670f8a189f773eec7368e651cba27aa7ddce1f142d394e7298fbb1c62393c70b8e4d1fad447e0208830a23b2f6c5ec911d17b20c3c5ed511d9c9220ea88dc74b10653e366fb829719c23e3412051198822108c3f45117840a03540c851159bee1a7c338865ea22704447f251119be612e425a510f9be612f425a4fb38b463eca886cdf300ba016a801c7fb0fee400c1aa510b9f5e1e7c1e98838a21337d419180cb01893e8e41a803d1f453e0e6f98f829db30dac76c4f6f906e03747b751079bee09241908240a20b37d408b80e50189440e70588249e63382c7984ed79dae20e2880c80d107e20444098eb5106d3c1e7058f069c6b38d441a50ff9fce08a287ec2071d4943ee2d88153138e27142859019016220c287cc83d0e3e22dc39150f783ea21e40fc50f59a5a34d41a850f39bfa0dac06f814501a2040a878c841080222241fd4f118ebe3c42877cdfb010d43b61ff8840a1d70fdc42050e988022102873c357107d43963008836a1c717f441b50e18bfe20da86fc5fb106d43762c18834a1b70bac41d50d99bee197a86bc777107d43563bf883ea1a71de441f50d19bfe1a3a867c775107d43363be883ea1971b0441c4e099c12112a864c0a51061431e6fd84e2a18b1bc441d4e4b9c2a392a861ce15105a03b2860cf23105a01ba85fcdf7048142f6379883aa17737e42564e9b9d3620e285cc6c9107142de3628838a16b1c8c41e50b38e3e20f2858cdf5018942be174883aa15b0bb441d50ab85de20ea854c2f31075380e701831aa14f37f42a450a59be6016a851c09f106142860548830a13f0284418509d814620c284dc0a7106142666f8802ea12f37fc13a509586b220fa849c361107d42461af883ea11f0d7441f508d9c0a0f62845c12f106942260958834a10f37e402b5085824e20d2841c12d106942066fa8518a0ff06c441b507d836620da83dc1af106d41e67008234a0ef06d441b50758e3a20f2839c2af107141c62bf8834a0df15e441a506d8b0220d2835c57b106941a67048822a0cf0adc41c5065855a20e2831ce0b104941863f28840a0bf1fac420505d8fd2210282dc7e7108141661fc8840a0af141441950559be612d2829c4ff1065414628088329fb7140c4194e21906a15443d5857e9cbf397c71089cf134620cc4d989b9134e3f6c827c98f13224136277883c9c4326cc710504b976a3d445db5049825220d2823c281050637a2822c841101e176c7d0504384ba096c74e883ea083170c745503f907a1c7446c8f70a07b29142d58a46a0770e7c1d987bf1e0940e61948de89c6f168c71b50379d0e36ac2d38deea06b33946f650338f7e1e7c46d87969faf3f5c49c4e219c4226f277acef518f540c677a8c789c6338c44b24fbb9f7625d2817c7b30f3d40b601e8ce705213e160df81bd1bda093c7c28296a04f315462b902707a620fa815c18f10de064a814c3cf077a212a813cc550f82315a812c0d31a260642811cb6505822d9a810ca970c1e2a6280fcbb50e222eda80ec73f1065406e1478d2d052140662db815b1bde37fc6f6501795ae3f9c56a5015954a2a9c54b8a991516222c541501396ca) (ReplayFast.packedGroup 6 0x44fc78992aea55b10440b68f62a56b437c46390109cab3f2c72a92b514664acc9568fd8a56b388c7ec52b3a49a287a958cbfd237a2ffa7e5c9e501ae279a813d02710721f1c62b4e539ca6447c7e552af992a39ea956ce6d22894aae27384cb20a94aa608892a787860e5a8e0c4eb09224702952c8310116082c019909ea54740f451052a18786439a94fc83500660e8406a9048a517043c945529d808600c484c529b860e0c444255299823604743cc5297a31243e294ac80f0eaa1fb26bccdeb1c32387627584911c39372e6e590cc9b2336446bc8deaa5270234859529189ce13ac6f54e21906a169c2a88e20a51f37ac7a485311d4d4a36408881f21d1362641a8deb1fd2147c6c4528b806642626c1cd831b1641426bbcd791aee414a944d0571b02414a943c84110224172942c8390f8e125c70c8d8ea5070f141cb52818f563b9a93fc24b24f549f641c87c7092e432a71ac8350aa238d290acdeb1c32148c90a527b84b642fa93ccd37060a37b293bc5a30a52165a6e5cdcb219d49d66888deca4e7168c2938e3ea4e32034925526f858637b2936c42d080538d641a85a30a4238d445690dca41b087c906526b8b4637ba6e8c6fd1ba21c146ce8deea4d316942cc52679e463f0a932c81124c7134437e5261986a30dc77b8c19183d497e33090d89deb3bd43d8523980d248e292ecc1f1861496e54b86151531496681e8a4ea4af0ebc20d8e08a4ab2e545d48bbc9cc3268c730525396de49465a18b58a49f29142df8a4699bb432466e909ea49b29140a68a46a403480441c4da39b4620da925ce8b1e723a7c33684c71bdd485670692149b6f14a48668db70b39492641f8e5911264242923c8350a4216fc83652459072125c3a38d8f24871c3c2638700a483303460f523f8c2e37ba902d20520e148767ef8533243948f652285b7148d48ee5368a74a47303540c552378822100a91aca970c2e2a627b3cbb51ece2eda919c0d506a536b68708dad202148c60569078a45f05d40bb8de8a45b05a40b58de89e3f1eac78f522b948a16c45235229901a10c441f4da389921c046d190e0a3f70d9c8fd52278e0a367437e5225841e080c42552238a364202910c81109a23fb46d690e0a43f14cc3df8fdf243b360c2ce52138c0e484a90dc49710653afe75f909ea433271c4e280b1016e37b290bd0811bd542360a8908ca42b37ac28e9080a42718344265211975a2f02907caff04aa2c02906c11b03e535fe12e90be9b0f361c6bf90509ba320e433487051ba242e2905d20b1d161c02905c8b5099247b26c4d06b1b1241b2904c7a50f522132903c4890f56169c710ce21240b22e47c952038f7e3f7a900c6770f7a42e28ffce1b1bd947f63e29062a3f70d9442551f99b0a363482851f78c1637ba8f7d1ef107d47d63d585510f7e1e6a8f9c54b0a9e37aa8f8ca7515153b5e24b8ed69dbf20cc26887011d763b7c82b51ef86ca0efc84851eb90661d1c8f551ed9d1637bc3348704a3d720cc268849720a547a60f9887703f1479e3d5879aa3cb40dc41a51e3906e149c30490e49e5336e46d790e49b9b20ec6e68e8b097e3ca28f0c84102da477e20a9058a3bb133482a51db87760e5a8ecc5510aca3f9441a51d78406086c75051d5840608640fc51d3906e14cc268881b202147461d2803f051d377e6ec884d1bbe378c3cd51cf8c5647362a68624a11720d4844886b2115402e80583c32195472e05d80b9109547262af855b1bd5471e0868de8a38b1ee42d48598a387087c0ff4d8fa19642dc6e38d8ea383121c70e51bf86460c846f451bd8eca210419b875b107d46ee0648105216146e62b091b78f8e1e5a8dac291111e0a528d9c62b0aae18928d8c421081e4172888c4c3222146be20a842120b540e619390389ed320c41098f68a35b0874113884aa35703541d882531fee227c1a551a9848e42fa8d3c83b082a018486d51a59062084c02e909ea34709246f480cb065a05f48d0c0e32161467e19a83331bd1467641a83b101aa421443a9048a33705140a48deca33301a486d519784a646561d8828ea3270cb48c8c40f08053d767ae883e9f0701747c1518f89ca41528c6c83d23171aac83a51898e5a0c3c41d518790624284433909ca30b01948644e4d985e39328c1cc0b184146066058c1c9c6330045ee8e30a2ff2ee45e5517d9fa22eaa8bdcb91175545e65c88ba4a2472dac5bf512b967e2d527e9cb3f16b53f567ea8fd29ceb2a745584e73953a2ada737d121150d44a65388a86a25f29c45464e5b9cb6298270fce1f147944c65128a3ca267387c51b5135944a28da89cd13722722eea89bcfd1226e2e9a7e8cfd1226a2e4a7e8cfd122662e027e8cfd122622db27e8cfd1225e2d5a7e8cfd1225239bc7398b069fa33f445a05129a25239d48958ac8a253449c8948ab2a24f44948938a9ea24b44848928a88a24344848918a72a243396c8908a629cb7398c72d8a4c9cc7387c7318a389c3f39ac70f8a26a2ef37cc044805f02ee016a7dac2d50da61b5c1658fb4a03316c40a990189deb1d343984e51862a01c27e6c43301e53eee223815e9cc339844dc8fbb1f9a2732735ce611cd639444dd4f2f9e5e3bd289ed13d1de945067979140a2eb44f48a05173985230ea8b8cc27187545be6148c38a2db309c61c516b980e305a8b4cc071829))) (q (q (ReplayFast.packedGroup 6 0x40fc83a86ad23124f6416c82d71cd630f406693231bd200d44184e6b9f6e268c41e903f167629b41f68a5b13224f6c735932514ce29e45478e6d226249645328a75202a2ae49708a8b15422ad473c8e65168e45248a6912d22a639dc7338b4316be45549ee8ba120ea2dec1f08c7d17920fbc63589b3259a44a473a8fd51fa62dd45c2915b22be447435193dea72f3c8c2689396a7bf2cec41c8b51204644ac5b7912317062e5c5cd8baf17522f045de8bd1179a393c78e9305260e45ac6099173181230329eecbb5060a2eda9edcccd1996486441853d987da0f6c9d3820710614f5e41e86a30e8641d29e5cbc1177a2f445e68e4f27953cae77b8f2b107d4f565b282d316cd4f4e5b382cf16c94f465b2889916cd4f3e8c48b3b0e520a2485753cda2fe4ac29e5d3051e3a45ac9838c13181e45ca9e4cf6310613d6634d8f58a78f307c6048c0ca78b20e43a190b7892e42da9e1c4f309e23d229e0c8330e86414a9dfc5670eb21e5a871d0e11176438a9dec3d307861eac2a88ecaa77720fc1b580e124914ee62ae87bf0eb21e7a9dbcdeb0d5241d29dad04d13224c2a722c7bd1c894ece085810f1bd14ec63df93af9c321e5a9d6d1fb015e02d47be53ab9a6637b29d4cf7d274f062c67a8190a74b20dc540902127472a2c55053a1883e01a40ca4fb99f724ada9cfc039273b0524098539b902220da9ccce0d0d524362881c65322053db60de8f6ca72f43bc0df8836a72b439c6959090a727168c293859ca72320dc9448dad1dbd3ae641b84cf0bbe3ae29c7c4cf20a94e3616b938b848e09dc93d5389806a0a3a7abc83d09da4e1280acaa7202a2a0454552c7907a1ca49638f571bd54e1e0fd886903e54e1641e873f207d3c267848832a58b4b1441e53839bd23dec84c5381a4b648d46f74ee183e22ab2978ca9725e22a62986d30d1dc14cd674b9334a6ff1c44762537d873e3dd27c2c39f1f094dee0aa815910954d4e1b68379107e37b43c39352a6f30c24425502da03640b46f65377a60a30429bac0e724914dce41f83c521214dc627984f11bd54dbe41d825126c54db639d86fca6d7176c9b4c8110fd940161cf82791cfa40147c753678d3e44f29b2ce7d10714d8e41d90a910ce42b2808c64320214d868c490b2a6bf1cfc41950d3907e435445e90d2a6bb01ac4185357906a0e949ab4f85a36a00ec7c2535b8ba21fdc3f6535980760a4a9abc03f20913dd613c8f74a6ab03340c553539bf237ba9a8cd0f1cb14d3e1298f8ea69b19cc86c4fc1907a390c39d86a51f814d163399344a69703249a4c21303154d1e066834ca68b19d4873534380760c34991533f907a41d48c6933ea6831efc99e533f8d523bc299ec69925014cee01d82909f131cec7c453398ce619d48495337807637b2998c811101a4cc299ac80d0fd94cce2768832a66320fc9818836a09b4134419532f89ce4772996c84124524172995c80f20c14ca684f8cf3213949a631f9268a3b70e648ed5327948a291c0a9815b1bd94c968a1914514aa294c9519130a647094c1cf828e9a1741246859088a643062c686818ea63f093414b531d9a6e37b298dc645239d4c66351913c9e2b21042078f14a62f0e7c7fb531586d2093c1a5531399f233cc0c45311906a0354987c037021e4122777c841101e3bba986c67904be20e2985c9b31cc138c614688970529459e20a90daa27b1d0c2769074a04f409c89e511da23a459a958d2b1223a38c2726d0271c993f3e8138fce9e3b447478e51439f96450a7ead20f1fa9399e9078e66a24f3f2c7299127156d39969078e64a2a7483c8a94e239f96388a736cfcb1cd9387e7298fcb1c3d45167e591449fa3394c9078fcb1fa22e92737cfcb1ca639ba892cfcb1ca6449289bce53241e3f2c89b51339ca63f2c89953099ca63f2c8938ab09cb73f2c7298e5a9cc73f2c7298e629cd73f2c7298e6a9cc33f2c7298e60a2433f2c72991211519452672a9148a28f39548a3517d9f96483c729917ca2eb409c8ba4f2fa04e3cba8a0d02722813f5e8138fd6a277409c89d516ba56245aa8b4d2b122d1393e88e8e4e9c2f44745eb8e16a60f4ac46015305a5623012981c0e721614c0641e84e720e94bfe6f68f7d04a20d3a97ed04919be420a97dc117023237a297cc83f25ef03a483b52f5823e04846f452f39e862a92978c61b0c3237ba977c6a310714bb69658e0310954bae32285610c494ba686288cf2179467641a803f042646727dacb651f6a2d9a973c035213d4b9601a91b4a5c720e424b87cb21954b8654b81d315314b7e12f8704a55f0afc01d82949f93483c88e92b1204e20dc5418f4322522a847398abb1cf244b47328fc9168e45645ae8f2116e6457c5c29167173245a45d6916d178245d45e88e071c9e4abc6028f13182244fc6118c352275442e885879f25bb1efc41f52db907601a420f90aea5b321042ed881120c14b5e10390f6a5ab20dc407853321c94b4e322859ea5a3046c967c21f03f54b367298fcb1cc640f47a252cb85760af442552c99cfa09648334f7380d201ac7b952c78d364b1639490b2a58720c484e886521354b0603181bf03254af606a92bca57f20c401f830d1ed148e620f9238a57b00fc1d88130a577172c2e8883702f64ae610f81fca56f20e48118b72a2e7409c612926122e6450489d8fd99c0e) (ReplayFast.packedGroup 6 0x19b4382543f8c963f7aa1ec83d0e7e41d2a1dca97039e2a628a5c6a90d563ba28a7d14f22962a5c54c8a8f1506222c5405439a7be103c87854378e521c92a1ac6ab0f3150ce103816d03fd3d063e58f40a863210482d88cd20bd4ae608d92b89ccf13942748e0ca60b0334882504f906626cc8278e60a25b1a648965001a00220fa88ed11d2609385e70b93049cef39dc7334e239c46294a8b5d14514a94c16982916a9cbb4c146094f1d9e3a2ee45e74e659cca483c72e8b4ca85f39945a453079cca2d1a78ecf1d260d393e5e98e4e9c1f447c707542da8521efc41f542b903e10c441b542987a61f4441c5427842e20c29dbd3b7107949ee660927aa84b358c6af86ab27614ea61a1834527514a063df87552501508e420816f26555086103922d03f136de6db883ea83f12ec9974e459c8a20fa8ccc83b083e4662881c7c522054cb6216932ca6334c6441e513da27a20f297cc811106e203491492f8a383153c8e052bd84264af2910d221106d49fe190927ea3b315848ec541d873e0ec41d988350aae3eba7ddc5cf0976463a804c83f085a4022947cd69251d4e36199938ca6a70dec9a952e9a5d220ea945c08b2515392e2e484b7098a415292bc30b24ad44c68a19130a81b3f9c3218ea0a30b461441854038766500a9e5c5c92795504ea09883d0e7e20ca95ad2b5106d41e635586a91bd53576406905ea8330ebc1d3884a9f171fdc82e4d3f9a7e212a7cfc811101a3a0c41f541b9082111482c53fb81aa20d2a09d41310794f665e88e4ea81710c482f4eb390821d8c7595415892e1652a08d1bd0eaa41629f9c4cd1d3d504ea09883727e60b9417182e7060a0be41808cf719fa33c467d82df0d561aa4419941102f250542168e8320fe088410c940b01ce4f649fd81d7099a12ec9978f9b0fc21c029ecd3d9087a495aa0accfd19ee0c0417c830528264fcc35586a90d32504441b883305ca0b8c173883f1d3e13346f594152836088410c93fb1f3e10f470483b71f164ee27cfc84b225a0e6c1d693b8a83733c467e8cf706020be417382e305ca4fcca0983050d561aa4a088837106620fc74f84cd282a05e483e842b283620fc1828cfb19e233f467b941327e61ab435586a90d4620e4a08883702f241f474787051f3e385417382e510663a7c26694151bd637d47a482df283220d475385cd1aba080c4184d5d906a357483c940d026616ac6658cc51c9605747dd80f0a8374fec35586a91bd6506c21e9256a8371a64425912d07360eb49dc53d98d321a8c41c86ad25960a5441890c901123dec01a927aa7f71aac3548deb0d321a8c41c86ad27f620d431a8fe90a3e4f641078830a7f708349fd5099808e4262a06c1fd03f650341ef8d7ea833080483c8157028e38643df8f52a82f0ed470453fb8d32212c1d5912ca82b502c41b53d990964b2c8968295075a4f62a08c83705ce2104a088841106650540b785d527f55056273932f0dd63dc2a08cdeb1c1a3acc0b093e31061502e0b093faa8274fcc17182e7060a33dc6788cfb05be20f435586a92826502ca0884d11065504e420881127fa3ba42679408a8234ff474f8701107e207c878833506665034852919f281f20c401a909aa81b3dec418540b82de05b4420881127fa133c41e940990821aaca03ce0d20c14fce1718cfb27e549ee8cf927aa80b0ea4a01c36506a9500642087f727ff172c94353fd90221c029fdd3e310614fe63aa8840a7ef372c6f753f5907249f43379284a7e720c483a808d1d314fc62d3859aa0d31ffc83453ef9b1636042cf53ed8cda487c6f7515b9036456c41f53eb9c1a4da29f4c52324454f9e1a7835501ae0ecc835526d82f249b29f2c16d27c54da63fb9368a7c7081c0c753698b964da29f0d28f1bd54f7e195832d1bd1464e8c89193065637a28adc81f102243c418f8840a79712ec9c7528f9aca35842e3928ea7b3447c8355169a23a45a27dbcfb7106a03549ec517f96762d0a735d3d327aa212a92cce631cb63d149268a32a7bb4f7480f883a99d733ac677818ea64b20c40318ff09dc32ef473cd307179a3c729b3d36710794f3e67b8cfd031d33ce6798cf9031d49ae2d3926a9f6f3edc7b8883d0e7e20ca7e2c6430c493ede9ec80d5143e39b4066899127b64b847db83ed14b629b48a4883d16f60f8463e8bc907de31ac1ed91891f8a111461e93cf03be39e41038830a79f063c7e38cfd19f22a045da914d1346428c864930b279e3b846689325226249647358e131cfe299c532915317422e2c53c8a750e7e1cec5479015151626d441c8b5115722a84966902322b2405c55a91291e42399473b8e7522be2d1c7338fd5223a2d745a18fd322564adc5b79123170a2e0c8bc8b99172a45fc5d68ba925624f2a896c6ad0d460a5c96588389cf30fb41ed883d27b22ab47e280d5143e063c7e38cfd150240747355041948a291c9279040a64717642eb8dea9cd739ac5c5883d207e0fb483a83e117920fbc63586a3088a30f45da8c7d16f62cec7db8a6d14b62644985932514ce29e45478e6d226249645328a75202a2ae480b8e65168e4524970914d1c26454c5458aa1156a39dc7338b4316be455479092b7170a2e648b0911d1072408c5a88b5916de2e0c5ca8baf17822f44727930522d62e845d48bbd179a3c749838c1322e630246064e6b907a)) (q (ReplayFast.packedGroup 6 0x20d414787a51f1e0d34a3c8e0f1dba3a1427588329c1f035c3188e0ea37320f41f783f5106e1a8c720883123b23b4c39487270e5646241ee93710ec61f1c8dc87a323a20ecc41a828f0f4a3e3c1a6947926b6147c3158edd1c1f169470751d9a09a4762a3dc83d10661cfca3d8f71231237dc69182d710760fbc1fa83e71d6e1d5440694871d0a20c4a0b883928fe20dc1ee8d1b1a3e341ca3c947720763e3a683c833101a20dca3c8d070aca154470c9387106a13347f3803f25120a5483f924a9a0f1efc9578755106e341c3df92af101a490c7f3821f23d20ae473e8f6d1bfa3d8c92580cf1ade122c8f251e98f7e1d5480383b3073e1e7a683d3871a0e401c1d983850f3d41fe6fe8e7c9a0f20dc15c8e7d1eda41dc6838f62a8f737dc16b883b107a0fbc1fa8eb7101a20cc39f883107ba4134276929109ce4b5c7558e191fce1efc754848b249638dca3b8834a07740ec41a4e859d0a4da43f654179d6e20f434c83dd250251dc41a4eb7a8fe0f9c1ee83f507de0b5c41d8d1b1a3a347c6918df71066522c41e873f106220dc41c883f1d6e20e441b88331062505c8ec8e19209a13347199478a82f20f4419883100c620dc0df8207031e065406b9417209a51ec94884eb1fe238342e9908119da41faa0bc833107a1cfc41b81bf1062018c103818f258a3dc48c6918926d220c40318837037e20cc103819501ae063c41f941f1c1a37ac8408e151cb2439c83b83cf221608641d982971c120aec8fd4eb79d6e15848ec85650aa241344349387106a3dc410c8221007e462414a94171cfa4b2c07083711cb13adea479487291620c441b8839107e3adca43948b106220fc8f480e1032e39f480383b32216424ca468ef126d2081c7559485068a062aa46c83f28fa20f439f883123d2038473e90070766442c7149093032e3854a46908125a64d4441f8ea71c2a39648738d13277a52229a8c835107e47a40708e7d0762401a969c20701ae062ca428eab09da4b4c9758f710ad6462441a803f05293ade75b93691ec64d4473e90070766442c1a290929d6f522c41e873f106220fc41b8eb723120c4c1848f71209a13b494891d52922524c41f83b32216439c70a9482a927401c73e80e11cb2439c1b890289d6f522c418883f1d6e20fc41b82bd057639f40708e5921ce41dc1b883cf2216086491292cb0766382275bd007052a0ecc01f910b106a439c8498e15291a3adca485351907e03849a85491907e38b47b190811c2a39648738d0f2911523ea43883d0e7e1d8c3ef87e31c1a4a44266932f1ee21b74380548d907a1cfc41892911ee246249578f7ca90f20f43559486a91720f434c872921f147a641f8e5921ce344ca44d10b1cfa0ecc80354839d6e520a719c5d51c6541fe70a907ea2170f0c88553698ba617546f5547fa8fe204441e82d7107637dc9b49489107a3ba48a59487106552263f694890d563834267905510661cfc8f48f70a91350f441950a78a4218242d190a6a3d31b749fe4e579fce19047555369a8fe204441e8df7106613ac2738ee91c1a1fb2a3fd47f07de37dc9b48833107a41343ee84ed09d6139c6f588311d5614b47f38feca7930c4c9bc536985ae20ec419883d0e7e13447b886db27f935f62989080a58b20f434c92c4a8ef346c69180d507620d32a3fc83d07ba0fd41f782d7107637dca3f8551106a51dc8268d7d26d238342738832a6d34da406a93c9033a395c8f45477a8ee20caa3fd47f1061395e2788e2ea52b172c94a547da8fa20faa3bc811107a50f439f84d10f22452c7b893fd29031b6c3f65285907a1a8c769547f9bee348c68f8d1d1a360b5c41e83ef07ea0f741f3947f102220ec1039285290220f4a3b9479107a17743b1852d2102035c716834d033a068c1d9941d21ce4ee472b83850d321ca49499432a8ef37ac355948710654a1641c873b0d4639048269285107a1a8c720947726e14a1687b8eab10663f9c9219284a90f20f4275943ca90b025c04a8294a83b50b41be879ea8ef20442ed87630fda51dc2fb908101ae50741a65483876220d29acc83d0d463902a40c83d26d238343559481107a13ac4195481a87a20caa3fc83b28fe1d5441e8831099e177ca3d910f27965204351869926b220e2a40ce43258a4d6441c547f907a133c2ef88110fda51ec82a86e71ee21cfc419547d87a23ad29acd3bb107e081ca3c93e3031639f40d18e59068a4d647be547b89ce20ca72bce5701a64012a3cc1bf00c64f92a3bc83d0e761a8c9fe86db216945165619427158145ae8b5914528ea28ea8a2d14514a551d65228a4710fe28ca9a9cc2b26a630b2a39c50b0a1a37baa38c0690426062ca37c881031151b63aa9422a8d713449445469873e09241474eb5907e10b475a51df908239fc8ef4f359e6a2102a33c4e509d237aaa32c14b028e212aa31ccbf197620fc8cf842d01ce3962877cded1eda019c675ccf3279e33ac87754618f42230c3cb545f9fc64f7c858524d944244c441a8a4f14a249345199134a8bb3f9c90d85989e5b3cb40fb545b9076392485e5459902e418aa2bd04d20e9515670c8594a38705848e154539fce087c87054519cf2513e80f8bbc9dcf1f1c773544d840e3dec0fa544b8f7e49ac2a885a0a8931efc7715447893220caa22c83f0a661efc867544380d2062aa20ce8b1bde) (ReplayFast.packedGroup 6 0x81c707555981323f1aa97c84103ea20cc41e904d1f2e452ca1e52d1908220c41c3837d07160e341c4942d25a24e1c79688331fce20f4a45873f209a401c7cb95211ee253b4a97886f01a63f1c7248d3526f953d654b94f51531555e3239062aa7b0f2c10f953caaab44dc80f93cca8470584a1188369e83125c7a05553819a42c292fc66724bd55462ee90818a5a42028f4c74723d1553e7418f230df940de71b8def091640daaa6ce8b1d3d552e3368f38aa9320fc29487891e19551e3208624aa8b3f9c9c355438c76193490455419bea41e2868c78721a154ee519953aa4a72d4441c8b3b2046494aa9dd1332a7554fe7eb8fd8aa7b20e47298836aa773d1495194eeaa731d248315537a162065c0c84da58b6216dc6f7552f906620e4a978da5292148a6914842d20bd3f3654b94f31531430e87f90c31f9a08aaa9ac73f0e4954be41988390e8e125c8298d951f0254baa99cdfb1bdd54c63c9905aa9a30354a68552f9072125c3a38d9927e954b62b89510a48b0f0c1e292449f93080410c81faa2731e0c3c2884c9f971b4c6f74e538cee1d1c69dc4d110361bf289fd13f1e25483e1be942d241e34ec167912d2789483e1e492caa5632104202842721d94966202840910955346211834ca9df53bca689258a28b2deca6894ef228a4ac49078e531f9644e45e554fb96f653ec7e45173a9f645ca966d4ef29a24b32891cb7b2245449ea6894ef224d45765bd915c9e432dec7904e1fa9a2387a7e8cb7b29a253bc8a28fd09cdf5344a778e6ea24b5344a779124a26f2deca7794d1228a44da899d4d122654c26a6894ef2611396ea6894ef1cb5398ea688e629cc353447304f45a9de3d12890d4ef29a244828a4d4ef22913956a778e5514d229fa8becb7b29de53448a2917c9c0f53ec7034f13a9f63c4aa95cb7b170554a6a778a66aa4f53bc532552596f62e12a91c4230822416aa90c755101a417c211834ca1d32104874888720b147de30491f6aa3f0354208834caa3b1d1c93e551b81b642c27ecd4fb22823f62a8ccf431501545e01f90a2aa2b2a8c53691289b1f36646c75429a8520f143cb55138e6e41fa819c7552065544624b87c70b3139ce7398e76aa1720d401f950aa08b1d54822550f87661e62a86cded1cfa090c14a550b906a032c824c3b1209154260669488aa0f34dc6898decaa0b190c2e291b2a75709dc8da4ce599f633949d555039cfa46d2a7ec83328520f0c1e288390e86125c351864529353e2e7c594fca9373664a4d550187620a327c5cf8b108153fe06a9488a9fb417421180d503154f465a793d116a153eea7d883f18fa207463f54fb98fa50ac63f5147a9de299c8a3501595224052a7cce1528561dcc92454f7a392191431254f58c1e071c41b54f383a6073c6f654f181964682a77ca5b02de2972979c83715062a3c97954c39082530c87554ed86aa21bc1a854eb9eda40aaa74cce31bd9539e9bb8c22a9cb1a7c3528deaa23f447c1475389861a4e22792c7ab1e49538e2b09032a1a70c3486951c7822a471aa70ce751fa94df66f6803b26f9537e129840f06a953761298296a1a700ec14c4dd39b8e374c86954db952e071454c54d981aa53626eac325082248ca6e4cdc91baa434aa6cc2132581535e41f866d21a6375479c54d5938e2714288850f109947f63a291fca9971a8ca6554d3a1b237aa985d30b29a3263c82689909b9f29dc54592d29b8b37146e790d2a99f125c3a386caa99b20f439490f8a9971d0c36554c9a60e2d72a63c40f064a3c5444390e8a4670e8491954c58d2e1a746f554c391423e6aa60c5cd0b9e37aaa5fce7d03964b2aa5ec0d30319470634d91c0a977046c8e154b99d161be437d9288a20b467c88254b78ace4202786cf0d11aa4332754c83309163aa47438deb099a360a8e9c8370c96474a7eec20502da3f727f9c24f1fe621bc1aa54b59bda094475e4fa796ca3e9c5b354b39cee2a8455a54b187ea0fbc0fa54afa5224f5a752c2051d49528ea519060a95b032c1a64cf7a1b633dc85454ab81ce442273bd1451ced3f568a28fd4a02f451480b5151a28a4542709d1451c2552a620f80d50696227c1a654a7881e0c7c1aa54a59022172c83054a39196417aa50c5610c8a1662a4fd1890d4643e2a4ec21f03e5526e41c87431b1d52662058e08a92f11149685495906200e48c353af8f8e4ebaa41d42b0fd93ee65af8fb89d633ac4420549381aa08149168061031552466b48d65092e51528eac0d306d60d4a91dcaa5202a408491d5489883e062a906d18921654fc624793f0a5a34b44434920ca77b29142e18a46a6a32d9436b8b66a5a73d0c55051eba3d6192c419548d881a38228f2c6a5092a432a937c64b0a6618129a9cc2b185a1e249a94e2b96ca2d9c715926ea1bb4374456906ca3d3490c8f6507f8c5218bc426503b891e169c2cc5477a726482a716d48f1c59341e8c4872923a1505e41e8d611abe13cc7e04eb79bfe37ba742c5d12635383e67993249da73a2ca2084c91d3d47660de8190a373343c1aa547f8a5e1672a1fc491287d4a86950883e9a3f168c838548f838206ec425547b9bee0b5c41d947b291e20caa3dd47b0f8e37dc6918d1f1a360b5c41d947f237220f41f783f5106e1a8c720883123b23b4c39487270e56462482683e707ba1e5c3d191130766)))) (q (q (q (ReplayFast.packedGroup 6 0x51567a2912ea28f20d44208d8f107a20fc8a3852f106220cc41a803f107e50b4add945509ce57c483c83b32b4a43e2a2ac73f1ee246241d89592a28f20f44188c6b107e20cca168835007e56ec8a395ef1036511432584e728aa38646db954ca28f2a0c41b8bc9106a00fc59d8ba114662ab441f901f144239b48b59529228e50b461e88331366413cadd924d226a268c81195272b5229ec9798dcf229e454455c8ab522a6405c73b93071686455c7dc952522ba457caf784e72be20eccac9830d171645ccac892d0a2e72e6c5d68bc122e557c69dc90790f414b1e6b892c6a2e74f645ca8e1717522ef46048e7922e557be419873f1ee246241d895929ceb39bc7a18e74abdb20f4af5c7290d3242d2af4c4910b29579e41e873f25223dc2aecc8391f0257629b2cde90aca34843cb9365200d573641e88330e7e00fc29795cd09ce3dc48c483b12b25579641a83eb1a0d578ea228ee8abc320d43aa880d0fee1fb42ea85d32b9a56eaaefc8390d465762aeec05d27bd511641f881b0ce61d5ca2255db899a3c22aecc8390cee5472aebc837103613443258533256957569269526aa572dc4a955173981a39748b955d3906200fc105909caba320d4105810b2a15573e2789078aa8f1584aa355c9ab922a82ae6c83d007e41e487c91890762564aabace7d0531494e9299574a4fb20e43a1927ca923192ca4855a99e8a56a45235597938e2714acb9218ab7720f4a1688390d461d0c9eb84e709d63d24add8796ab970d54435834e9b0320f439387352169362e6c58d810b2d57268108a82ab8f12547a455a9944256a441a55bfab7e3f52ae2cdff28e5570e01e9500a9e30414a7852d3a5a620daae0ce5d184556feabd8e74ab7b0d44450834a9f972cec41c8b512046448aaddd5bb10714d465b28b6726a23f2aaddce192b7319c497155b79ef63f92adacb592b3d56ce4e380bb138956c6a8a8f43154156be41e87290d3242caa48c52d2921412641a803f209156b605993acab570ecca7655a99e8a53bc87d8a449d4b087c752530f906a0ec498755a79572405aad2d1892b25568e5279526ab27564c14755a1821652aa98fc2b9263d406680c8a46ab0712ecac1559f96de54aaacec8410fee175482d559b80c639f2accd04d2589565e6fe9472ab2b522c419559385360a32ac8c2a70556401aac7c2c7291d563689a8f44ab17190c870558982e205cc6f455878e5243e2ac2c6ad10794de696593792a41560e2e492aaab030ae484b557f910241ea785cf0b185955f67a28a76aaf73d148945045a08a2102789cfcf206340c47895579968a2d62abbcb6f2aeb54ac5ca53819f9a37fc9c05573948a291c9938dfb1b49545653b9514a62320d410293109fb34ddc6358fd8a61f4c3c41a551595024e945459514aae32ea4770556f956a39daab6cded1cfa425aab5cf4514ee2a2aab4cf6d0329559e01e82bf05253f666118c3522763f62ab2c8410eaa203c8a58fa0aac70ecc3cf556190824da4758555f883a212aaaec1610832070488b52d1a4a654aaa90c29710c20a52922d3df246d4e6e20880d507624f7c1a653f79b6e4fda6c7d1bd1a0f0ec4a8f54fd8766547a785c37906f637b2a3fd47f1e1620f4419856109da53f2785c831071651fc1e1883d1e1620d4683883310721a8c87c4f0ba8fe0f142a88f0b078620e441e86a310620e341c4942d0e7620e4103816d106607ec0fa84971fce41346c74f0b907a51fc418838b078620e478588351a0e4a12785d47f10620f0c41c883d108254f43518551071a0e24a168f0b040e3f9c796883327364912a3fd47f079620e441e86a32a4244f4419552f8a3a1494a5b54f182fa53c294ac7f72529523610a831329194d1e2089346a8ff548441e8561107e20c41c5942d106613b4322873f1ee241d4393872b1a0e1aac35488351d5238dc9258e8b100a20549f98ef928fe4edaaacc7290d321c92907c7ff0ffa2132802cdeb1f7713347dd554d891613e427e954ca8db1d54406935aaa430e2c4189521106a20f4683820b28da05b41c6838903ea4134419873f1ee1448e8959122a69b198c9a6553da09a4f5c4195521a8da20c41c683892a4205b49c35521907e548441b883d0aa250b4a9e4d7b9af63d22a90c83d2a4251b441f8831071a0e240bc93871aa208644199005071a20c41c4946d02f24e1c419942d0432354441e9521267a483aa9ed53d106540163c987570eb24a4490787290e7e1c92907c38706fa0e24958920f0812083c1898e089a7f20fc40d93ed28893b4e2e385c91bd554f67f3953d0e7e3b4a907c37d0716401c9078d3ea58f35ac74584c71e4d3b4e40d8e37243a3b4aa90d46d02da0e34418838928da0e1c1be838b040e07d4419904d29164f5c8038839053e10441a680cd289a51ec85f546da8da20d441f8841070e0df406a9520a6cb1a8c9b2555b812e0254147546d907e21043aa838706fa50b4406946d0aae4d6c7cb952120be4b640b785e30bc221bc06988372ab617842f1816f107e1d54406935b10620e1c1be904d107a3f049639079107242cc8029559201d556e41e90790f461eacaad88390cee4a14a0b86e529a551b6420883f10620e341c4946d02c220fc418838d071254bc420880d0eaa20c443492d10fee417aa97c20703e951b641b820728da54baaadc831200a) (ReplayFast.packedGroup 6 0x11141e58325023659927a3cf471a4e4192b36c25906c559ae75d91f6acd34c3435e9064accf401cb1c8f632056566e069959aaccb0e7c1cb566389da5412b30c73f1dbd597e36c8702acbb096c880565b9e42457ab2cc2b91ed9595e1cd9655857a401aa46c43b291958e615c82bf2c713b7e9448edea97f466c0a15639ac7252fab29d30d1eed594673f82e12a11593e4e3850f1389552e745954b1bdd404641b9323202159362688836a5bf4c348495373908217443fb961899d73db46758decac7f06840d48190ac9320347d055319eda02d4a47562f906220ccb179531107a13b439f964b90824cfc7cb5647837a591ab1ed24f277a5102b22c0451e8d54c6419962f107a13b439f8e112a62223c127883f063a20f4b1784ed0e7e3dc48c48e112c8a58f4074964b107e0c7407483cb08461b6c8ea937d00c606fcb24963f26e650ac96f564bac9620fc42087932451592eb0f924926fa0d1c03181bf2c9154c642085d10fee54c2b24c349040e0622b23c1bf26f9591641e95bb2bd9590e425948f0422063ab20cd0f031158fe41f80e9211d58f6b17883d27fa20ca96ccf97107d4ff642088371022176c82e84ed0e7e13449fe86db0e4a1e4c96c545f818e0364a2f563b907a1cfc276903ea4bb20fc60d8ef724b958e60e881cd1bd958de03190a0ac6b1344745866d10361c1ab19cd871b0641c2696cd251a5a389a675c06319d536e66d78db921bd58c626686fcac5f0c9413c84450796046c4478396ac5b1bf479c8711272d58ae41b842d01d23f0a97bc837085a4bdab14cd251a5a3dda9d1ca75274655ba7f5c3a51fd552361d1948cac4f44c481e95a2ac4b190c7f0562381a63d8c6898352ac434c3437e561f907e037c1b59248ac3706f4b0d52238a4a488ab0ec7371ff5586e0698f62ac334174471905aac2f2a8480b54f38c2a3adca795615a37a1e5aae6c83710365732af9d3072be54b5698592d4a1c313448705613a79e37b2b08cf7b28653c5e3078f16ac1f2dcca9250cda9c24084aa6521da0262cea96ad1312b4553f63cb879b237a53f2776c83f0eaa3bb2ae3c6a32b8e4eba776c837107e203c2998eed25aa48746cd90ccac1b48d49709018aa3b19bca8e4e7b89a21c02adac83916a2408cada4f299d1616d47fa50638e7a206432690629b971e843cd85631c1943368668dcb1e5237ba9e0d22d2899486e90d93c0ab5320cc4d995a89c0f381c73d560b8e02234437f560989da34fab03d04d23d5478e41b86410b8a478a76bc8390e8e3b5ab02c8390cee1d1c9715603892e3662a4dc839106619143a1949aabd31914af45601a85e2d7290bc309291d478e41b85270c12478a7efc6410abe12447ef51c9a392485aaffc8b51e2d397e6858dec9ce339c472f50d78a52435a8f1cf17116a478aafed3a52add57ee4e39473138957e62d685af1099431e25f84c9218d57de4519058abeb398489a55f396ba56465b99528a2e72e848bc52cf820e4b3a7dcc41500d2063a8e5c9c723962712926d35d28b551468bd9450ab6329b453a912f2b61413e5d78bc0aa732064a9c554d94da4494a7095192611569641e873f09da3dc29fbc70f0e05563ea4782cd2b1d52fea5f81c92595406680c8a44abcb018c0ca4fd5a7663a829dfd38d1d0237a26d2ca451b4a291a8aec48b0b3139967bd8830a8bf330c65f945ea20b05fc65f9104a927330465c9492a733358c6b39398aa5f1d642e6952ea60b0c8c0b49304a2a345447324e139c2639928a9d15122a539a670991529c0f381c7344e719c0e39c2a92d52522b957bea928b9aaa5354945cc4e239c4654a28b5d16b2a51405e55d9016aa4f2944a9353e7ab964f9a878d0f1108143a68748840a95f52bc41e5439a87221026bcd0791af148569b49214aa3b547441c54c7a98e2102a4fd49f107956ee39f8832a3cb479441c551589da3a1293dccbd24f5517610f945ca9e30cb4a7851fd8ca647f2786cf0d107d4fa62a593e8a83b0ecca0e55c9ab925452a83ccfd2a0d43c620a8e7f21e1451ea16883f228e56ecaf793bf107939d673a8fd4a69b39e48bd8bbca77f1a649e184f309e24efc9a655efab5e56ea901c6412405433e9ef90e8ab9b14c4808536582e601740c555c5938e2714ae292189b6f20fc40d8db6a27344e46165011906e13448084db3907e14947868db3296d4c3e5e08ba11759565612b90bea6134c247ea4f0b9e1630aaaf1c6a30f2d564e7e18cef20ed555e40a9556ab77451cadd883d09da20caaddd5bb106a0ec44188835007e564c41e8e491ee21cfc41955bba6b220e26e7caa11ce55726ae48dceab1f563c7b64e7797422ea2893d1271ced508e41e87290e7e3dc2874c40f1cfe43a2af0c41127be4162900c73b2401451e41a9147020e04e4418820b007e422a69fc73f2ab136de6db8d3ea28f20fc8a38755101a20d4a16883d284a57841028831284656eca458832a8473e8482f94232bc6108c06a9117106e062c9d381bd00ba565441a83b12ba241249879365069956ee4188835007e20f441f91470eaa5094406942d10661cfc96395bb2b9a433caf78673209a139c70c95e51d563f9c75493f6abc320f441f91470eaa509440687f70fda17542e9934d106257844195411881e39fca085147a28e20cc41e87290d3243e29a6d4c5269a37aaaf8d3df21d1)) (q (ReplayFast.packedGroup 6 0x59fab7dc7570d521e82b59cfe91e921e7a814c84108562104220817921d941ee9eb95af16a22ceca6450579066134439f864309da415a676cced19f241eaa99d24f2a664c9a828c833092e1d1c32584d120a135569ae90549f8b176c7e24d579aae355481496b328395be635486ab2ac15bde3aa87bf0f3d5bd63cc93011c195bce2a887bf0f3d40d6994903523693b6e76d88389c13083c70456f19bd619bca6956ef8f8e40ea902c8350aa249ac90256eda09637e48ff56eb8e7657aab41ce8b0cd25a0ab74d42b10223c62b73cdef23ee18540b68fb8adcb01a4b444f1590823f8c78a56e3a54a39fab70ce0d10815b7e0a280d102615b761288e1b215d5b6e420840f063e58bab6cd0c526ba427ab6bc83f085a0c7c9dd52c9a59237b278dc6a31e355b563df8e369f830ecc1cf967eac9b20cc7f3821f2c9a414ab67d6cf1ac2357c7e056d38eaa5b463de8796aaff55fc7e156c982de5b22b67cd631ac24a4441956cd901a35744659060ad97081c91681fca2e739e48b98bbe9aef13446bb4dbb9b763e4ab64c3f320c15b1e0b785d124715b16826862303f93e6e0b0961aabef2104afb8f9a9e7f0c7cae5cded1efa572a79ad42b10363cd441b4d9790763cdc6cb8f3ea9df34bc69b834aa86f1d0ca1b5239842648e2a9dd30b2a754b060b0820725814b3696694ef10694ff68ea888f27f95b0e2ed9546ad8350b41e19460a85750ac40e883ea8b7516c12a828ead7f20d401b8d0aad7b35cc6b895fb106548d67a19235106d439620891191081447e13c911e9c47388c522916b1cda288450f887d148d43ae41d8831061a1cba890c3b30f5d54de4429536ad0b1a4cb4251c99ac2472284cccbd2131396e72d91209eb33d6441e55e1abc22102792c325237a0c7c96e8f24ace705ccb394d4186863502b2bc2792cad517e65d945eac4b58944194feb84f23faaaabc7c92aad3c664208f1921d5438e8718836a20f09dc88355ff906e57fc8725669a23659a2a79c61729e554e63279538a20b32ec88251ffa3fe2ed2b13d6272ba93f260bc8fc8a16f42dc41c4d5d9aba2102b5dccc9198a4c9ab5ccccf19964c9a783c7450f763c1ab5bc3b32cfd5ad62738e0ca107010484f52fd86a64bf48414d058f5615443cd4d219a42336468256b38eaa20fa7fbc0d51fed5ac601e96ae9fef0ec47fb4eef90823ba477755adab5a20ea9f7d3ef1bdd553eaa78840aa6f07540f095369c9f48243cf52639036498aa27d44f1c9d5abe15f91b4ad5b37f482556aba85a1e7aa9dd53b2b195aa641c8ec910c6419ab0cd61910815a9e40687049e9720ec1298f4aad4b20c466e966ead47107c1258f7eaa7f30c4634953ea4eb20fc8498873211d52569d69494ab970944ae550f3837a43caa37c0d5083e51bca7f51ff976e4f748ff4f459e8a29142d58a46a5fb4bf493a51999076094c8cc55ad848e436a9d6d3ad2b5a02b47be5495a92a46147be56a18c5620d2b4fc24b069d5a760b3948f03215a46b48883ead3733f467881b8ad331d54b475697907a13b4b4ac7431c21578e3de93c32bc559feb3f879aad2737a497d8047028553761cf94dc9d073c8c741510784b6441ab48c25928f95a3e3de86a328c15a360b08117019a4682b45d5a3207a5752ac6ca33106a287c81e958ca887081c20a816d28855a260b684152641594e38096530dfd4dd641f842d26e9570e15f95c2a28b177c95554cf8f96533a99ec7bf0eaa4cf27e8cfd1279a451480f8b8cac9720fcb258decad0f37b41278ebc9c9b46047265121a24255bab42ce0d0f563b9ab41c73b1e653b6e39d8edaa6734ce486c4ea38e7e3a8a846c3492119563e0de81bf2b1e0b241688decad0320dc32192b4a39314bc8e44f7f81aa3dfaa1bc691286d58beb1788409d973b2cb3fc8e10f31545e7249516acfb20f483c90f89ebf082c7af567ba37a51843df831f107d59e62e39080a1334bec84c50ad94ea4bcc548923a9fab082c7ea55179062082ca8b55ebabd620f267accfd19ea42b2ae4c25305e9448698591431476568c53b91212b9256c2b3bc9a31ce9367641b86432441365e6cb8d9d25d144468888deea6132a0c9845139a27230aab3ac05d269148ce18e8f7d246559ce65c8e7f00c2429273dc73f1cf54c9e993903d10694cae42085db2655553e2ed9060a117422c68594e89ce721044069060aa3305ac96b529f906a084c94f5127907e46fc7ae51e1908211148f055b1a616450c51d95a3226a3d14ad88a6d224a449ca8c8e729f230e94954541790661cfc747c8331d1e10b441b84d11dbd403e98690e6ace350ecae2566584f25992b17c42d1d85592e7be825921255996b328832a7fb034c1b5834ea14301748505665907a13b4b32873f27fa0c74b25883ea7fb20f427696650e7e592c9fe9665107a58ecb17883109da210439f839f200e50f41e5829d220259c29fed665107a58ecb17883109da210439f839f200e50f41e5883f27fa0a848809670a7fb20f4b1d839f1062401c15c82bf27fa3db427688410e7e3dc48078035287a0f2c10f9417261a096c9328f9125f2553aa0bd06522024d9ca0b86bb1e723bc436d905cace3210499f87931f413b1620c8ec4acdf586c675534981aa4d22b24c8411d2e5922693c0cd1ec53d663948f5921f146e68dc834c9a830d146a08f62accb) (ReplayFast.packedGroup 6 0x428e826943caca33d5c4d1930b228645ac72a883113662f2441e808b290a2e3441d81f103d241340ee8b3b04a6408c18692af1e02287cb28962714f6453c8519485107620c47808835209a3a12851ca6d083e01a48cc92db14ea42b49908ba12a1239fc9e790a30e7e47fc9eb8c691e1639f46f68091267e2d44a6e96dd138a3e5c61e92cd1836302489794fb275239ea851c831061a46d473e80b100ca428ab28d485107620c47808835209a3a144189651012a521441d8f01106a155c1868253255e07740f89257107a022c0f4902b2912542420f919925b634347bd8e7f279e350ca838df71a3a521c82b8e7d1bda3bc441b900705ee3e5c93a83a71aae523ab28c831290a20ec186825303d207748da96511062521441d8f01106a41347425651883e01a496d932119ca428a780c30d007e465ab8cc39f07960e5a9dac83b082e0c048575485a90a20c2acac2452b294ea6a15881121d94e7601e939cadfb21043aa8d5ca5fb4e9c97e5485a90a5bf463593a9107a4ed48a1916b1caa5c6482695af0762287cb138a7b229e0e7c61e88332d2e20e481183a7075e223c59d8b5113662f24044808b03e207a40ee8ba1203e1cfcad289a31c22392435586a9255e53049918a6d106e2a0c97995e108223c0453a92b12ca240a47e38c1915162e2c8e58f0b259a3024a7d5485a09a20cc41e873f1c221aa4355883d106641340f481f12e324ea4b7e83b1106a0ecc0ee94851bea37ac80284cd221e4912a42d4850c5654148028fbb106e36247808ed5107e50ac963952ea90b022c0448de9209a07a40f888332e325a5c41c95af27525bf444783b12b4a392495789a3073e30f450f83af16762d440ee8a6d2bc210448ef8d1d21da2e2ca15948501a60d146048d9d27ca3e6ca3c93cf19e6074c41b93972b153e6e615883d276a589c8a1916b14f642b453a88330e7e407c5d08c6b1caa453c81189b3179239f4ab68f9b209a024ca9e80911ef640fc9d588389f371c444e28e7b259a20dc8978f01183253eaa42c411107a20cc39f92af03d241340ee92ad274e062c9ae8095290a4774a869639276e40947cd8d091a965734847552faa5e552a6cec0631cfa5212922c41126a95bf6b8c904d076220d42ab839f10660ecc41e96fd27525c6482695af076220d4419969710725694724904d107a20cc39f933f0112022c0f881ed03d207743228411248a20cc2168d9d1d1d4916922947b20223deab7ec83f0eaa5bf4a1a902f0d523bc441e8f070eaa155c39f95a5101a1c9c3f687ef1ff641fc31c8e3ca0230334808546d906e03a480053a9ae320ec441a8833107a2104a8a9719209a20cc044808b03da07a40ee88412b5e0ec441a8557111e5a5c41c883d0e7e5694a1e933f1c921c9c3958f97255e20fc9d4946d019a4cc488c834ea8db37a4a36942b1016200c80694f9285a5c3412d9126a8db4174a0486e7265d5c36322970cae3320f441981ed03d241340ee969710725c64420959928da5c54a3697192b3220ccb4b883903ba07a40458089208a4dcc41b8d1b03da20cc0f481dd2a160334aa9951b2342155c9608e151cfa401c32287bf049e51242ce8ded288e16ac01d9087012646d268dcde91a36556c803902b057e5962b8ac83f0e7e5694a43943d267e392435497151f1a346c7bd80cd26624464b894f8da09a556c14792af012240aca768f7d106606fca8388371b3a4e5c32188111dbd5c567599004a8db20cca368e492b4951b60f881ed03d2022c0448833107a5c64a3695992d2e20e48269715019a034c6f48249220e35fcaad828f1f1a20fc04894c30e7e58b2b8ad7130846210441e873f267e41747cb93312e2a20fab86cef90b395c568838de8a8db51b4420571383da07a40ee818b03224e9caad8095049246d47bd8e7d1a12554ab8cc83303e207b4b4b883903ba07a40458089107a079482684112e32022c044883303da07740f4883d209a56bcb8984112d2e20e439f95a51c22392435586a92e2a37d4802970d019a540caa9571583e2382441e88330e7e022404581e9209a07746f4947b1a3643b480392af05725c54b335719a0b25664b8c8e492b495c66a3697191c12100c419883d019a58446fb82492b2a4abc39f94872ccd5c668249011031637a4124955aa02342c4a8a970d2a0706440c58d09012a540ab33d42b1066599cb378429106e404441f864309a25c5e2958edeae2b530498d5713906a574401f8de91a360a3c72495a4a8db20ccb4b8839107a413439f8fbb28da521c41f93b7220e37d47bd4d8d9c920a3ab4bc83d0d465a5aa8dc0c72a354c0e06693029fb736647ed8d8d1bdd47ce8f990809f0f20c4a13862b1f0e427aa6dd18921f15c4613c9711107153d6a7a94daae23561489e4dc39b8643e2844c24d052941be460906e9eff09247bf56bf906a00dcb5f902d21115c3e848942b20c15c360668cc32b1210449d3570b906a0ec4845824f05720a32a61d42b101a530ab84c31f23f60d4aaa2cdf12459536e81092f1106e37e4a6d8dec9d0f122c2d38e86a1af1e2486b5681ad02551495a5707907a1ca4af3570582de05e48e950c7a3ee3a2c8638deea9d31a64b7e4d119a2253a2b81c8412856206c8768179106d5c06264870f0e0d5bfe045803521315bf62ab967e9d47134440d8ea2adf75bec7f496b30d56))) (q (q (ReplayFast.packedGroup 6 0x5754b7f9610aebb2a0441b8e55229a453c8108a6d14f15d6e8a1916b1caa32e450f962714f6453c8a990152dfe563453b506fa0de20d2baccccd199e3324a15881b2c955d5e41f831d2cb15d5633b96a6a213039488450cd8076406a892d12521995d4e4e385111389437686e8834ace732fcb39575182ce586a6e8cd851ba140ee3e5903b1c6e37baba7d5ad1bd14c260348415269705c49a55347865a4d1a866d0cd26114e261299388ab13330465c95892ce95d3641d830d04a6436a817c7a5205d3d9641e8e8d1d223d92818cd131ec539367269030a46f059c91b574b906200fc85c909eae930c148575747a15e49e43805745999a33141038f6d00c605848155743a6d2507aba0c7932df15cfe97a9386a86f13b4a1b573d907a1cfc7b24e5f906a09341d28e5eae77010401f906aae73134439f86fca743034c7b693a09b0b36148655553aaa620dab9bc8411c1a3ac2b9ac16f02c24a1c41b548980d25222b99c84108220c7c0b3962ea3e737ac28f91f2a2571054222832f080554aeacf952b27a244aa84cd0991075339667292e4a33320ec18691989ddb20fc3df8eecae6320dc325852d1fd951f641f825b28f95cbe41984e70996486a7f0c8330e7e3f82b96ccc104924e6ab95c0d7069d41be8379070a5cf20c4034830d040e4b9ab94c27902365c62b93c03f1d01576eaed8832a95748bca558de8ae4b20447749060a7e340ec45d93f0ae47094c1cf831d23723af473e90d2ae4318540e18836ae3f2d4441c902322b15c761278deca1330c34ad650819c3a38343cc908120f1411e0b581691ef637a48238033213154767c0951ca21b48b488650e1902243829a4cde91be601747069523269138762b186ab1c395c6e0888f2ca4fb3f8c2229112a5df4bbc93e4dc790721a8c6e35611946640f48d05667a15a569a92ad42b07c64182a4ed2fb293939e673c92d124a9540e3a19300ac5b203c2e587550fc943be6628ccd21dd54eea9d9128ae2756141d983831f393e3633994d2ad5b5ab48ff51e5907219dc3e591e4a6db19dc9b65659907e09641b49274a933083421e83b52931469e41d82d9234d455e208831f21d945568aa915727a22d72a67c677299d556e9859134aac71efc2b09562a5a74b4cab75449ab0620ea6e3c83924fa1f1c6e393c4ab7356e441c51a19476568a68dc5e70bea41529b9d0791e92428ab8ac27d217d38c601d8e30a24f107cb0d51cd8c82473281ac27f27115b6641d8f371c925b6279fcccd199e33242078f3ea037427480d90349b3f067c0cc81429b37366c6cf8f08a4db0c7c936500d8eaa538a88cc80d0fd93b1610c82211095356e6ad948f1d894cc60b0820703f1422e84e9329211540467f98f6cadcf1f1c351879a9e2f1a8c83c88391bea4e346f44e8f8e7619bc37e525784f2495a6bbcd631066192c6bc873f1aed554e32584d1256933fe5478aa4a82f18fc329884ca1e320fc41890f1282e20c441f808b01122104826919f10d207ac419883d0e7e21040bf8df5106241d483c84cd19fe4c0c41f4cff906e192c67f9552a82f022c044884102fe20f4826919f27563c6441b942b282e3a3c680944299ff20dc034841502fe385467f9443032a172478b4e8f9066192ca15842d1d1d429e29390a6a1e320c441f88410112022c8cf90f110623dec045904d10660224268883f1082467c73f88330c9620f490d938b107143c641b842d21e1505e826883710d24e1c41994171fce13446ce8d6d1ae2149cb7390de9d1f134495a8527282d352e39d920aa75721040bc8d889fc320cc3258fe0a82f20cc3259416ab17291452385b30b7221329cbc7c7282954ce9de9532a3a302247bd8e89048e474299dd33b1ed93e6e39587271df142e641e91891ee156d61d996f69f9f0bdc12690aea2cb01140a48142ad9b5b3442052b796a250bc5ae9155256e3c84a948bad22ca45a48b68bc127b24ddc6118c3522763cbc73890311f9e30c460f8c0d1cf22ef4ada8ba89b0b361485c56619066190c26896609b3b134439f8ebaaa5f37bc8fb84c90c0936b641b864309a236b2807d00f0e053626420842d1e3146ee07191baaa0b2ed417d8bb69aaf164c2c88f0caa1f46f41bf950eac8b20e473e83d12c8a4b22b49d19b2d25343673e82591c4d422615c9088ab5b20ec03484152b5938ae41c8b511c564562739c8410bc239ca96cc8410bc63e5aadacb432b6a2e52a42d48525b22104195832d1ef620c2a7dc2b9057e43ba96cc833107a5214826873f267e4b64191832d1f2e20fa96cd48525b23dec41852d986560c8496c51d981a64762b69c6a32da5412641a80d52091435e41f90d706a9428e2b08cd18f7e1e5aa85c73b20e95216419904d290a5614a85549b9072125ca4d550b907a1cfc708563f88461044b0c54e98f5653a2a42d4851065495e1cf92a69e0b482478256b784a60a5ca6e96b6aca30ecc1cf879ea90b521441d81f103da07a482681dd2ca220f4ad2873f2c764f5c83a88390d521aac92b963f107637d46f5932f26ba5424418931b2a1558fe0f481f1290a20ecb288841081e416416b8f7b1061495e92b8253107a4624420840f1e325304991883708563f1cb1f91df19a20a3c8da83a7057639f4069969cac7f554c066963eaca3594441c90a30d4620f28eed1dd1c193a16211840f20b5) (ReplayFast.packedGroup 6 0x450c8b5975d150257541059437200620dc2e589b31cc2450c8b5975d150220cc9678b3b2a2a47045568e132b4e48ecb08810725024e942229047237a512470650479d6220ec18680692d46094c20f904725b60ec406a8253032a4e74a83834aa74b47048dd91bd28923832940d1c10d324a0441f93a5063a3faa9d2d1bb237a512470655d59442575491d9151202e4e9489a919d1465589e41a8a1f2a2a589c55691cea8933fdca245437a00620dc9678b3b107250dc41991c10c965cbcb42543790664b3c59d8691136639848a1916b20065d745408837106a575401f923b22a2569c55684ed290a50dc9068f691075400e41992cf167620f434c90031eae20f49678b3b0d32551c4199045061a5d8441a803f041652a4bb08835041600fc822830d106604441d28f951a16574c9678b3b209a4e12a54cf9d0d6e57449498253106a1a647ce83b92952094c41a8f9d0772428c76c951510625c9c41a4ed9a65220fc7608299057239f48458ed9021e46faa54cf2d0aca40cca54883ea007473435a90f8aec33d5c41e92cf1676551c4d98e61106646eca8a9761209a4e12822c83d259e2cec34c883310761ca487c4f57907a4b3c59d954710663d5c34c8f9d0d6e43e28e6c8390f8e4f127abd2cf167620cc7ab904d27093d5e9678b3b107a1a6441990f90d6a522c41d830d071e0e04222843f088621ecaa389b31cc23d5c55691cd007e082c84e9329208a416c8018ffd01a24eb472f883f0f7e4f12b16d14f2c5941168a1916b0b964aec8228a331c2628ecad3968b2ebd397e2228eb110760c3413c91cd074a00fc73e825305313d5e7ab8832aba709e441a83a52ba64ca46718e5f2ae95d868e6971b84165c6a8e6caad228645ac50f9627239a384cad397612b1a087c08d90fcaa8f1d843b18833259e2cec41e929127095b7ead38e12ac5b599c70951bb8aa240e63d58e68a39f384c91d95a69cd31a643cc575f94f64bca967d2cf2ebe39a4556969710655d7ebaf8a211cda45ac8e6930b2ba95d7ebaf916b2616450a8a9c83715063d0c8a6575fa59e3954baf92cf22a629b48e78e6920722ab28a9d0451cd22ab4b4b8832aebf29e48a78e69155a5a5c41955a99cc2450a81cc62b207220f2bb0ca7b14ee40528e7ca6d259e4734bae91cf2ec220f28e7c161040e20cc4d98e612286589cb088a1f092e087c08381fd107a41347f05761a042598c4da8e61228645ac72a914f229a29e45418a6d0c821714bb091cea59f4b3c41e4f45906e2a0c7a18cfea26b26cc73089a32c4e44d453b8f452b514b3e967975f1cda45ac4d98e612c4e473453d9153215a40549798a6d14ee26cc73088332cc6268cad49135233a28ca840c8371502408467f526f89a2206c93754e9849e401a967d75f1cda45ac5568e69239a4c2cb13575f90725d7c50f8a2104164b3cac2827904ee53a441e9585106613b439f8e10a9d32ab473494e9210239548e6975d229e48bc53c8a6d136639848a19611020e087c0fe80891ef646ecb3d88412c5a5b7a967ca212616450c8b58e55259e551c967975b10725214b328e291075551eb088a7b229e454c97990ad14da20f42e28a210c56551c2768832adbf52ac41f5081a2d64c2c8a154e9a08a45ac8a189b31cc1411654188371caa3d0c8a651cd9caa29ec8a74e29a57e287abadd2cf2616450c8b58a21107a5d6c41e92cf1c5228842ab8a1f020e5214985914322d63954105803f239a411441e92cf29d238a2822ca6d1e86058453c914f22a62a945478a830bb6190495f8833107613b471e90450aee15d42b9883f21020ec4b6f94d90996443cba59644aeb720dc540975d22a648ecb45975b14da29e4547943b15495d2e88d974aa9d32884a8a8832a4b70ec4b6f532b8eaa4caaa1dd43b24b620cc4d995c51346387a714d2cf2616450c8b58841239a20dc540975d22a648ec41e914322d62884b45975b14da29e45478aa524b650ec4d188332b8a26cc70f523b94f62a3c91d51cda59e20e4985914322d63954baf91cd043e20e4a428a1f020e082c0bc81ff087a110441e914314425a2c71494e925160ec406a92bd082201749cf8139026e052c0a3819503823db469693789c53087c41c9485143e041c105817903fe10f4220883d144220fc1e880e91c525d6c41989b309da268c70f95b32336052c091969d28c9466e0a194471fc138a641f80e910720f44216962b25ee3dbcac98f232b1e591488d88331f32511c714814304b2466a8e6ca7b229e454c85692f314da288431585c5107a47342768832ad3b101cb4e575b8c5640e62e295472ec313b441952cfa616450c8b58e55143e082c51088392ebe2ab4734975d229e29e453d8a6d2c223d0c0b08107043e453496781fd150620f40449761020e0584105821f03fa022482692cf088610fc81c91bb1ef63dfc7fb92bd0492106441d814b028e4b149bc5761aec241340b091431442584450f975b07d646ecb968f7aaeb7172c50f962d107e5d6cb9b93cb1076107c8d5576190824a2e8d1939aaeb735846af8d769ed7122ca2557379082287c01f8a211c1a5cdc8f9883b0d520c347b58f9ca3e738348f9575f907a09ec985975f2616450c8b58e5504f65d6c65c8aad2dfe4a2c5199447106628ec276968b14f6453c8a98fe125e55d7e734914322d6395465c914f14f6)) (q (ReplayFast.packedGroup 6 0x45d28a0cc69228144fe634913eab4731ac8ba50cb98d645026a9cc6b227d375e83a8dd7216541569ae90549f1b3e346f54e2f9e9238ba9d0ccc7274157e638495f89ab335646a957c98d3e5f22bdbc1072f6d5e5ebcb883aa2cf459c41d4d779abe35846bb5257863a495a8e4cd65239157be21f95eeaaff55fc41b4f299e5220fa966d13125994c0e1919302ad0735bcb4156ff99725bfabbdd77b2f5944c69859130ac4358848485769807e0dac1b493ad2ed146b641f80e924920d9c1e891ef05760afc8d6946c9af720e43de94611af6432aab4c167082255a2bccc83f07a25e6272cd30d1cb151d6a3a8b949c3f387cad157cd8f7e15843cf57cb9e424582a3ec83f066651f2bb8c3b12ee15886a15962124e95cf6b9e883caf931cec33786ca9d6f3adc1b79218af8f20ec186825305324b2e73e92cb00ca4ed2b9ec7292e79467e41f919f28fa37a2be2c83d09da1cfc3ca9074af8737ccba5574f90760c3473f974eaf8320cc2769624a21305fc884503584a640d2af7c39d08360c4470453798d465ca441c4eb7a4320dc48e54ced99da46128a9ce5522a554cea9994e0a49f493c9de8eb6a2ab45549bc95eeaf7f556cbbc562fa4b258ba8eac41123aa5a1abd6cb4f10725804bd657699cfa5da46f657bd907a1a8c6c057bb951644c4bd3957caf7310449fe51d588224752bdbc20b007e496abdacdf320f15ece54c9721152d5ec66678ccd1f4d4d466b58d6d26a135ce6b98d7526a15ebe6628cc71f4d5eb6ac8921d2f195eae4e391329ca339441164eb79d6e4c9abd4d38d2e9548069008838af4f5ae4ae257a5a2665de2bd1c03f061a094c78088952a015e860589056af3f206c267936ca97f564ca5f4e4593663982725ce4b1bd55156a2a97769b5f54ac5ca54a9947652a2bbcca832ef220da86ac83f0cee1ef486a8daf1c895126a2490212c2d5126abe9448af3b2e34ac8579bab3e57ba93fc28124fd57c6420840f2be15e66b0f964aaf2f094c2078cf6af2b5d2cbc9c83b061a017c86d577bac025deabc8cbb506062edabc6cb432f195de6abe9778af1f55f4a2a504794ea411abc6d4372a515e2e3da87a50f3557ce81195f2a95b0cb4a5650a99076094c20790a8a1b720ec129840f21b55e26a428aacaf0f20fc1b5831f01c210b472c5785a7be0d52bc1d1a51bd15e068c490b4ab8720dc7b692f8aacf559cbb595c2aeff46f42b283910f2d4a7e41a8de9238e4a7aadfc83715063d0cadf577d882259babbdd0232b214e8e7a193a2aef32a2cbbbcf43296538862448e20aeeb4fa47455773a8564eeabb8c25305315d5e41f83c32ead5dbe743954aa2cf01a48b3576dab0a446c83a576bab0a46248595769829201148434d7da10229b485655d596865752b8cc3252e3138be6f58e2f1af94a0e08d9282a4c71d1c93157679c023ffa7e9cb451fa53f8e7f19386abb320cc6b38d692bb137466e88838aecb0e84a8f5763907e4254451908eac8320cc39f84ed0c8651aa689cd132c8151663dd9458a79707f443d81f8a6a34d448118838ae6f583c9bc9524a8cb4c2cb088a20ad3b40f4afa957aa97b2ed48ff82dd037a52f28cdc831042600fc1d8901aa74b28cc9d25533aa6655eaa94d5912a524de69e88b589a5b20fc1919658a73f2e2c3748b8ca517087c04490fca87720f4276943cae975bfc6f4510fab3e53666e79250a9d30ae4a74537b86124dea714c111040a07fabadc2b9049e0a4aac6c309265155d62228325072d5d7e72490f8a14320c410390a09f0b563c7c25011837e3df4808555f8832557aa3ad4b325a14c2e98595a32a4e51d4aad568b9ec25a1a6e8c73b1ba1397e92190369ffb109c21592caae4f39f476cc03b2369574ea2a94b32ade3e567a191cea953568c9598e60aec355ec9599128a8e3107ca384f298662096c95053f7898e4fdaafcc70d2bf23ca2af4c55f2bd141166ad92f2aa8f210422293aaa25710b40b3912a9eaf556cabd572f907a1cec83a51cf950255ea89ac24f2b013fae1a9888f069d4c76a6f91b92639512641b8a831e86411e5459616ae1f20fc07490092e1d526e41984ed2935398673095a32a4e51d4afa53a5ab5228eca939611144257d296ac835143e40f496a5281a26255f481e8a20ac5b4524b1656dfa25e356c8a790812dbd48ee8978d5b229e4bccb6f546da8da20fa70fd5a91c3d54a65ba9528abdf2dd4af7552596ea54928aacb732bdd50bea179154a86f50bc5af5307a60e4552aead30716bd405e5519016aadf2a8cab74e239c4629e2b29ce2314f539567118e54a2d745ac53c4d5ba2d629ea897d16b1ca94b36966912ea2534b348945131a59a29da985d30b2261450e98591429cc3398489851f3a6d247cab91c2792e45354e6a98d5aa5934b2441c5725ae4a2102a55d3b329555c6613c9718adbb5b7441d56f1a9ca5bc2b05d60b2ca547266b491c8ac4f153431b86290c495cd60b69734a1df332c8775503aa0620f28abd15710814c0e0b19302ad0735d4b4156ebadd620f2b81c80d2e055b160b796c4adff09ecb7f532ba6562102884c1052211528ea518840ae5b32f4b965499861652628c7c4cb0bb2463ab18c73f2c615b268de96c8a8bf045ca2f549ba93620cabaec6b71f39400e41e89b31cc2450c8b590032eba2a0441b88332c4e400c41b89b31cc2) (q (ReplayFast.packedGroup 6 0x5a0641f816d2d0250ac4089156ad034dbc556816d2a164e1c10f89b32b52287c7308d5b2102569cb6f883f1dee464441989a31792134441e901f0e7e514c1e88c1b17425a0437e8e7b1c2a4c34bb1836906d6486489895fd1fc64134a11964d1ee22cec35f8f5b24ae30f460492b69fc74dbc0b692d6aa174dbc08c811728a6542ca3e919f1ef65462a85c833107e20f40b6919126de045c08c811b2a162e2c77b8107143e39b461e901f28a6306c5d08aad1fc62f24afb8b3b2616408c9678d5b2102569c9838f2122be4e448268f7b28f654d490893d91c2e45b4ad18e711aa644ec61a8c0929cd4e469b792d69fc720fc9b7811728a6441cba58f7b2a3154d67368d5b2102569cac894c923d62d42afbc73f2bd5542e18f95832a1657dc9f584eb0d5654d28c8c16d28a64dbc8c8936f02da20ec7f182d905ae4bec41f93912dd20cd4a26539182da20cc9b7883b1fc60b6416b92fb270e087c2689453107e20f47f3873f2dfe081c0fa904d2722172478b9074a32320dc10f947d2fda3dec96b4fe3a6de05b47f193870436089410f883309a220ec41e873f28a620fc1e8831f081e4644b749059084a5a042e592651c2a59ac9868df92ec63bfc1b2929a9fc720fca29936f10f23f8a847d291207d38168e58e0529a93bfe41d883f063e103c94697391cf64c3477f8f7d211d394e15d83090531514e41988390e8e4dbca2986771ca620dc10f8179292e20f4351953d26b25cbc7af8d7b1069514e41c936f28a620dc10f97ad24c620cc41c874726de514c41b8179107e087cb158f23107a3c0c351842d01d2564ca4b8c3d25ee2a0c80f89b32b522d3c5d08aad023a041c08b8119143e398491d90452b4e487418f89a323de361497897f3088210f45e496eb2e5e2ceca6490130d4658bc3e38796a027404ca598a8b226207048e550139812404c5a1915f22d220fcbed93d9242254a45c58e7f2db55fce41c936f02f254f496b57adaa7a43f2a29d19d02da20cc931883d1072268c9b7953d2b065a0c351883f203e26ccad48747169e2e8455694532f5a082c01f8f5f1fca087c11297f3088a10f49f58c3d17925bac85a8c092e9e2cec724831f2f6e0ec45c592cf265242747d393ad22b23c848af91692fb64f6490895912992569c8408d5b22de387abd6d45302da20cc931883d1072268c9b7953d2b065a0c35184d1107e407c4d995a90e8e2d3c5d08aad143e39846ad8bc92dd64d6485a8b3b09d64b3c9f5820725ae3a84222821f187a420460495a7260a4874a6497ad25ce5fc2bd6cb8b1e42457c8b497db27b24844bd695912bfa5ec4700516f9fe6565a700d5972261514e0b6883324c620f441c89a32a72560c35184d1107e407c4d98747169e2e849b78aad02360474083811710f2046461e831f2f16287c7308c0917925bac9ac97bd216a2cec275872b259e4faca298441087a5fd4700964f226245bc20895a727fa4874a6493d507c239fc5c58f2122be45a4bed93d924225eb4ac895fd27a639ac7d380e923f65a6c6ac57f5909a3fd44038e7aafe339fcbf854539072514c82691eaa8a74dbc96b574f876200fc105831f2932461c9d694deaa175ba436f8e7aa4c7498c41b936f043e20e441e86a32a1620ec08b81191cfe4662a85d50b209a43f2af8c179043e20ec9c397ed023239fcbc995f0a4c720e44199263107220f435188330e8e5d3c8269074ae9f20fc41d919905b24c14973974eacd759aca2955398f8654e2bf9c74709d6124cb26562fa90e38329eac83f063e302480f8ba12fe22e2c790915f22d25f6c9ec92112f5a5644afe93d327aa58babf8c6df081e456c380572f907a139cb974f5185f63d42bf7d48727d55fb608b817f270d41a6395863320d13b2e3d586991d955fae186805f00ca5fa676093df22415f9e3fb875526d24462bf2c8351fea18c4756906cabef103c73f95f69e071c2c78157d58cee1cecb80517f9832539a809d60f2e6e404c8bf5581afc656027a8c253081e3d441818df92fa95f8e17b82fd10954b2e41d8253061a4b2abead419263948965da8bb705f60c0c9124fe390765bfc9c692611fc55f7660497dc9fb33f64bea8c2aaf9f3024be757db981220fc60d8ef72fbd572620795c8ad170ec4b455121881e4d3a6c2c83f085a37e47be90091eba50b49868d84afab458c8b48ba9229a4f64a7391711fb2568c6168e070f12354cb7697d49deb3bd4890536fa6de46727a6c83f01d21cfcb878f4d2c415e56b7f883b1cfe5e52930c1172dfe20ec9c68e7f2f264bea931c67724c55f3ebe792612276354cbed8e06a5674acc8d057e19aa6381a7ecd163175245a48a68fd8a1b720ec18690daa6df20f441984ed0e7e41d435586a929824c6aa2fd45f2e954e3e01d82bf0519573eae7938f20f1387e73092b31c3d3f668b693d91fb1423e84780df26dd5f7660697dc9dff20ec03283051dfd4dbe6f682ff26dd5f7e9bb8fd8afbb3024be792612276354c73897db9e5e5f668b893772faf3bdc60c57d59dc244ec6069260afa73034be7521d969e20e48ac921d260d5f463379264a2df39b46ad89b3202a268c8984f1d977a3c72a93ca3b2a4d46068c08c329cbb39746125377a6ee45babe7d377184945365d78bc2a2c72eb48b1512fa25e45328a7d12f229d395672a914ea29345248a7517598d2) (ReplayFast.packedGroup 6 0x57aa804ce7f22ee433a800d36f2002082c083883328a620ec41e873f2a165e8c34c9075209a3d7c7f3821f201220dc6b484d110364ad641b904d2522503429892b4a00320eca29936f2002087c0bc8eb5081e59fcb7f830d04a657c41d9938f26c60b5c16c8e7f25f6517c9ef97ed01c60f84ac9931d1cfa42bca08828ca6c720ec129830d081e5e4cbcb936327be4c72af8d5f128a65bfc800883b23320fa4b468e7ea823025404e8ea0abe320ec129830d26de514cb7f840f200205e4a4b821f106a20cc41e873f2a165fb49c395f1282239fcbca811d101a5e4cbcb93631bee09dc195902f0f3e50d494c91931afe1eec9b48d6508565a9c91193350e265d9c7a8567fa6de400410f8835106620f439f950b0d321eacb3f903f209a43f275ac8351066514c41e873f2a16134440d928f1d464a447b89189207e3ad46f985c91cf6415483a95851076094c95790daa00320ccaeb950a9d6b41e483a50db90760c34207825321b65b7485782d7060a517c6f652999076094cb7f883d022e4a6473f97952b0a41e41958eb4acff046c08e967ea01320dc268873f1d464a44b8b4eb59afe58c2b8bc83710365c5c95a50a98c7a193c426518b89d6462aa85d50b087a11044448833107a1cfca29883f07a20c7c8548837043e03a421696591d6a4024b1590011e4601148d691d7020e52fa8ebd453215220dc10f950b111220fc1e8831f085a03a480080452c564bdc419883d0e7e475c930904d1b3e3dc481f907519ce337c8c48d5aa3af20ec41a945326de42a441b821f2a16222441f83d1063e10b40749001008a58ac791843d088240249d683671d6a4c348f792f7106620f439f870324c2367c8eb81fd0aa216ac6738cdf23f64a6ca1382fb1c060aa494e91b521ba426c06b805f220946b6022883f275a4c3441b95eb0e061c448d6803b210e053c8fd83091c060aa48da4d5bab0a46d2882d105233d42a69b78833107a1cfc41f9453215257ac6ad9109007e0ec46c68f5f043e4dbca858833107a514c6ad820b020e20fc18f843d08820f447af91d7281a464401f97692b1a47ea8c8d1912856424409a92bc9b1b41340448f7b1ee23b041248d8c9ab720f441990a92b061cfca298d5b28fa54e48268f7b2a823842a9ccd5b26de087ca9c90fc9ab74dbca858445106642a44d19143143e4c2c6ad883d2b065fbc39f95eb16764b3ca2990232dfe407c41f831f17422ab484095a7260e3adc82680891c223dc483d89b32b0a3c5c83c8e492c1e2e2c6fa915f2f163994afe8249220e44c495783e12fb53ade9b7950b088a20cc41e873f215257ac59d92cf155a268c8a18a1f2616356c84095a7260e560cbf7901f107e0c7ca2983d117423adca1597592c3e4864909873f09a220fc18f83d12f523fc4072900ea4272e2c790915f136644c4afe978a9d6f4dbca858445106620f439f90a92bd62cec9678aad1346450c50f930b1ab64204ad393072a72560cbf7901f107e10f4220945307a22e8473d8ff117163c848af8207281a26cc8c883691d6e44c4afe978aafb74f6cbcc4ff1af521b7c6fa907921f154e6a8594532dfe20fc18f843d08820f4408b81db03d654e4804919f275a01747f85539a6de20cca29883f107a42a4a8584450e7e57ac08b97a91716268c8a18a1f2616356cac197ef16764b3c80f831f07a22e8455690812b4e4c1c790915f2a7250acbac961f24325e2cafe89b3226154e6854936f1066514c41f883d2a16111408b97a917162ab408e95832fde408c39f901f174257ac59d92cf2286287c9858d5b2102569c9838f2122be2f2461e95390d462d44a64959124224f6470b97daaf172cec80f8bc9187a2e84bc6921127b2385cbed5539906a39ec3849143143e4c2c6ad90812b4e1cfcaf58b3b203e13445e48c3d1742384485a84eb0e5630248b497db27b24844ac894c916a254e4747978b1da6484c87157a9adfe103c18682532f5239fc02f915b05ea1c4473d50a9a6de514c41f90a92212542c41e883b2f461a641058107081e10f422088330e7e0f4481f9297209a3d7ca06821f292a46448ad8e7f00663da28c8c4d12e724ad49868e152ec542a641f831f28a60f448548eb5261a4dbc8c8883b106620f439f926521e24dbc10f90fca153287c736936f155a42a44d98e611ab65b7c84095a70112022c41e904d171a20ec41984d1107e542c5e48445187a1cfca298ba12a7a3dc481f907516a25c7c8c48b3b2b0a1aa43558f1729923c84811938d04a64abc76990552b22517c8ff90db22c648441f78fe4a153464441d883f063e4dbca85843d08822224419883d0e7e514c1e891d7215250acb0f92cb2152514ca1591912a1610f42208833107a1a6494b90e703ae20ec41f831f07a25a040729091275a461c8c2803b2f31439e9b7950b1112081c0fe52cb861a094cb4092cb01ca42c4873909123de0d149868367275a47ec8038f3305520bec9764fe5a7b2385cbed568190764e34bca50a9a6de514ca85919123ae20f44198e7b2e724c3441d883f063e10f422083d1271a0c34bca80e521ce5d8c1f091fb05f642a28c8c83f24c2514a768ced116a1542ea29936f02da542c41b821f28fa5fb49c392fb1ef65462a85d50b107a46440b688330e7e20fca29936f2d023f94884904d01123deca118f711c9200fc76082492329)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3822719c4e71c65542e248856f0b4151ae39f946aae0319ccb8056358e7e58d2beac81b2fa95166327874528b159fe9619325266d3ad69d69186a5674acc9855001987a44eaa29c83326de514c8008eb52cfe087c41e873f2a1620d47af8e79906a574473c550ba6de59fc41e8179292e542cbf686a90eae1efca3057edafda4dbc5e4883320023ad4b3f883d2a161cfc0bc9497043e407ca298ba12c5635949f995e7295e41043958f5b2de63d7ca788e78ade72cec967902316a24564790915f1036201440688151346450c61e936f155a287c98590452b4e5324ac8921127b2385cb7987a518125f3ca6a8c0d1dc22ea45ca92d12ef226cc73156f3901a30f460496f30ed61d9cbef562baa165fb440d942b10664dbc75a967f107a1cfc8008179292e462c963821f28a6408cb7f8ba11bd637d4b15883326de3ad4b3f883d0e7e40040bc9497231637ac6fa950b2fda206c402880d102a268c5e4821f28a65bfc5d08aad2d6639e47af56b3a0821c4459d92cf20463d247f496d116a245646f58df5205e450c61e901f143e5acc98583b30f52411460497eb29aa569c5c594c91e4256448af921122d24f64be78c0d1dc22ea45ca92d12ef226cc731562b9e4e3c8cb158fc320fa306406e93b9143e39e47af53b99e462cec967873f23163d247f496d116a245646f58df5205e206c402880d102a50ac4d19143179230f4556930b208a569ca64960f27721ea460494d51d7626cc7314ebb9d762d0c968915522ee3f629dcd3b91bd545de5ca8b8b1cfe45dca1c4ebbaef206fc92757ed906620f439f90012316542cbf68d691ace1aa43ab86731e765274b3e57eda6de5fb4419900113462f2475a967f107a1cfc0bc9497231610f4220821f28a65bfca858aad1d763c8c26684d12c5637ac6fa963d1cf23d7ab1ec4cd1e923fa4b688deb1bea30642688f232fce4b1c39f963d187a408c80f8ba1143e5f941d98fab171639fc18697eb22ee504cbf44fab96764b3c8a1930b208a569c9838b512992583c8af8c0922d2564490893d92f9e539c60691711dc2568c5d48e07172a354c968913b2ef230d46158c2d1f560ddc8e589b31cc55f969dc8dea9d7720cc75a967f107a1cfc800918b2a165f9ca2996ff26da3c9c37e8ebb2fca35946f984e72b06579c83a8e491eb656146c68a1f020e00fc1d891a3051d3636800901f17423ad459d92cf28a6408c5a891591e42457c9b7967f02f2525ca85883d10664b1c39f963d1346450c5e48c3d155a4c2c82295a72992564490893d91c2e36341d98c092f9e53a460695971dc22ea45ca92d12ef226cc7314d8d987a3024b79876d0ed25f7abf2d00126de3ad4b3f883d10661cfc8c5821f28a637ac6fa97e5007e36347af57e590664dbc75a967f107a1cfc8008179292e462c6f58df52a164f847f48f49205e2cec967945320464db45a891591e4e1c4438697e7258e58f44d19143179230f4b7f901f17422ab450f930b208a569ca64960f22be5acc1d987a9181245a4bf58b8b2b2248449ec97cf181a3b845d48b9525a25de48fe94d52fc9527636c94d29cf300fc6c656d18d465b42befcc19185a5f7abf2c9b31cc55fae73f830d2fd65722b59cdeb0a3e3fa47a4902f2d6641a43dd97e4afdb4dbcb3f883d1066542c0bc821f2fda4e1c73c8df71d463deca4e8ed52856530c674813b1f853b56419883d2002542c73c87571ace358c6b486730d52534c79d86d92cf939e69b7967f02f2087ca858e79101a50acbf694c325ae3b546918f7a9cf34dbcb3f8179043e4e1c0838a1f292e400441989a326162f2473688352fda3ad441e950b258e1cfc61e8b3b259e514c81196ff203e2e84556963d1cf23c8c26684d12c564114ad39307201241340448f7b1ee226cc7608e49251e0ecc6048249200e0a3c1608091138a398cbbc92b5168635843ac94372e6e5f9c8af90cf22d22e2cac8921127b25f7496886770f7a4354a65848d24954a3e41a928f1ac21efcb595009a6de59fc10f9330afbb5f747708ba9172a40245c5528f8e7e462c6f54e79a6de59fc0bc821f270e041c50f9497200220cc4d1930b179239b441a811d2fda3ad441e873f187a2cec967945320465bfc80f950b17422ab49b68f270dfa3aec5a891591cf235846b2928f0a3e2a0c82295a72992583c8af8dfd209a02247bd8f7113663b043958f5b2b224f7c12492111afe4f64a3d8e1728ea5acc3dd87b32fc937f69b7967f043e4cc273cceb516764b3ca29902320024dbcb3f883d2a164db45a8915910663c9c0bc821f270e041c50f949726162f24736811d2fda5bfc80f8ba1155a4a44af38e491eb63c848af92b51be6507cac192fb1d824f7c2ea8a83208a4ac4ad394c92b2248449ec8e17266221a44d985e51742407c61e8a1f1792268c9b6873f1d7651d47938e79106a14846fe8249255e1c34923973b20da46d4147950d1d5a16f47fd82bd05760ebc705948f2462212a73cca1f203e2e84afd9131151639e2a3ac3b328ea53a47008a8aa8eb0eccbee94e91dc253d4a3a8ba89cf33d0cbee94b31cf14ad639f918b1bd559fe75a90012a16514c419883709a2206cb3f8107041600fc41e873f1d46560c8c592b51bd65c5c6fa940d1b1b0ec46c6567f906e4004a858833106a20f4947873f1d46560c8c58dea9d6b4004419883d0e7e) (ReplayFast.packedGroup 6 0x29b4ae994b3246b48d4927539d820e081406a83b1273a4e6a8f3c55723cd5ca62229728a737081406a841102da4f7c9cd93a72e3b5c7406990251fd55ca61929728a5fb1dac3b696309bab0e7c13c824f05720a5a6e9ccf31bd93b2e2a88eca9b8b2ab4a70553fa7b254fa6e4cdc91b8a374abb2c325106a5d946ea8d3107420354208816d0222081497e50d18f023fd26e9c83f0cda374c8684db79c3236dab62cb5129913c3e7878840ae631774b98568b863e05b420880d5040a5a2a80bce19287d3d5e5198f569ce75dac14652d98eaa4b648518e7320f146ae20f91aaa9df53bc89a568ba74e5a2a7cad6171f2a405a7abc835143e40f47ab510fa21e2e52951c7c70aa24fc293bc7cb24ed49766048ef724b9515616b82d925e95a6670697249cbb303c72e560dac1a5a64a2a92a325995a66bbb960caa7f539ca9f560d95022a2c41b94b32c1a574aa32d14328c95296a528840a8032104408905c99d3594c9795453a8a6210441e8ce928021d8441994872e85500641e945319d2500410f96990416041cb7c8eb12d8a384439f8832ae875d0cb174ce999d220f4b4c9453108220ecbd1869910664dbc3b0876329e14dbe674936f10665a6441d97a3107a1a64a00821f2d32082ca2996cd2202528c9c2883f252e50ac82680e919d94dbe41e8ce92d3220ecbd1869928a621049b787610ec653c4419536f99d25a6441d97a326de41349c28832a6df33a4b4c936f2802087c105810728a6210495d8f2d03fa05d40bb96cd043e041c41f80e907a245947be92552e1e425419082592d2554fe61a8c0d183e54fa674d36f2d32041ca00821f107254f487e5401a8a620dca009453108233a43b1876122825a6441d97a3107a1a64a78883299d3514c8808836aa7f4ddca9f5141907220f441b945310821a8c88087630ec220f4a788832ad335a64a2996ccad33514cb4c91bd228233a4b7c883c99d3514cb4c91bd22822104674957f106e087c41f80e91066227c1e887f7245242549868eb32b3a416c0b78fc31e4620f4a4390f9203a597ca69557fa8a650048a0c83f2d3245040749453237a528ca15910126de0c8c1908f7b2afd4506b4c91bd28a6440441b4ce9ad3220d48de883f107a20e4351831d0f8e5182abfc21f21fa4664abf8ce925f5434e15f90d2a4bb303461a925d22823f5c89f8e06a203210440894a2ad33514c41e88412d321d843b19101187a1e4ca788832a2035a6441e9453108244044198e332c5d44068808b3b28a62104b4c8c090ec61d8475c9023200620f4b66883f19f603a41e88ef718362f245d08a1f1cda4dbc556883b171a0c3412988332c5e52bca7892910e7e13345a895852c424564957836b26163c848ff915f22d245b48ba8e07227e44ec61a94e727b24844ac894c92b4e411468d93fea203514c42096990ec61d8441e869929e220cab4cceb920464dbcb7f94531082400c41e96cd107e33ec074821f07a23bdc60d8bc917425a6450f8e6d106a2ab4a51942b102244049dd924904b648bc9c3959320ee3f0ca368e7d1e4600ec02285510286345c836803b107a09e41cf8443087e56ec8d697c6a0db30f481c8b3b20da0c341299713236941b641d8b8b203e56747598ff916a238ac6048f2122be45a48b691751c0e44fc89d8c3529ce4f6490895912992569c9859044ae275c4c1464cfba8a620dc420883d1022528c3b1876127fe33ec3c5906d20f13ae6b4c936f107254f475c821f21f93ae6a298841106e204441e88390e761a8c83a94a30ec61d8494888329c67133471951039016440a836c837099e20442e588350aa2438c2f585e920da161c2c58eb89d4f38549b48ea6ad33514cb4c88412f9e20f4759974d293a1d84b2e938b2312579c419538b80760afc8da958529e220cab2ed45310825004a4e88372d9a20fc1e881190fee597443c94532d9a20fc1e88841106e51b499685d52c5e20caa4ed453280220dcb66883f07a2046442087f72cba03a475988792df25674a51922922023f0c9868f23203a20cc85a8703290e5272ba6d4532d32210475988392e9a1d84a578832ae9b514c759811d023656747fc5699a8a620f4b668c1b107e21045c6883b17425f3c8018b3b26de046c61e8a1f1cda2ab4b4c90231dee2f24ba687610ec630249c5906b27ce2d448ac8f211e9a108c16d93ff176a457c8b4916d22ea381c89f913b186a539c9ec92112b225324ad3930b20893d36a2988410ec61d84b66883f07a220ec129830d106658bca43873f09ce53c46f985d5099a4154ac292fb1e9a42bc957825b06d649e48808700a0d7514c42097cf107a5b34b4c974d0ec61d8441d830d023a20dc9ff8cfb20f21e2c267820700d217cc2f88d1b20d6413471d538b9076514c420938b25f637ccb178832a7cf52bc4194cfba9e220caba6c83f07a220ec129830d023221e4a298841294650ac4089101106e096c074922f25f649247e1946d00be33a49c783432e995b3642087552d995a6641d825328a6210441e830d10f2047408d883510725a64a9e883f040e107c0348e9925b6337471d8cfb1efa4f9c7f585f10bca061c0c292f920b95f3e41e9453108220d43d5811d0d32046c81c87631e9e20cca78d29128794ffe9ff8840ade744fc703565d908205bc917965d20b941069d69090ac57192c90d57ed8812)) (q (ReplayFast.packedGroup 6 0x581c7ee571b906e05e4b8d9387209a20cc7f396032436133435193f4a8ef21042229477106e5d34787883eae9b20f4aef8832a8ef20e4a2992a30f8e154441e96070e7620ec420844528ee05b4420547788223aac9d48fe728ed480641e86992401347e41a85211a3d48064208445240220d4088974d250620fc9538339067641b4adb52a7a54e4804ba6883510824a0c41f827910765264088803f061a1114be781791f923c647fe9770a0db5c14419574da40220d4953883b108220f486b974d21e241b2900d2a710764804aa39341107d435eaa3883f10721f2c4208179088a0e7c19282531e3250ac33b90d6a403480413c92a710760e7c93f8f14a4032104953883b240220fc878832f23c1480641b883d10725e7c90091e51e924f843589114a54f20f439490f9106549fe4208325088a49fc9534d919b2218c4907538babea473ab2ed04d270a20ca80cd5252aee4062a4ed3bb2c95400641f8ef718365e34be59169203a4f645d09210a03339dc75c51cd907a43e49c284e7239a58bca8e86b31e3541b6222906c9d2b3a54a674da59b4a4e84ae24da59466396cb5d8da5203237fc0329000a68320f49a087570eb2423c419574dabae20cabe7d5d71065423e41e873f211d515641e873b0d221ca485a51e19082111410391e102da5152b89d3690fd95f1eabe91312d7248acae2554790820cbcaa351ad80823872b42c83d23821a64a819684a3ef5eec915956aac0720cc3a196029adb20dc4198fe12e624a426b8cd751ae235b432591f6a7d34fa46f5506d82da444aaa9c8370a4e554c0b696e89a2f20446ce4dcd8e523732a36c8071df141de3259272ae7f15443df8fb2a98f21040bc8325298e3c6416c82d703565cfa917d583287e3d22bebcc092fad388671088349df718ec77d53ffa6065132936c40f1cfe49b2a2ad45503e93c5641f95d7106549fe4208121023e39fc93f8f149faf4e945198835143e40f4afa956aad2b20f482696951065374680f904eaec344ccbd357bb93663984bdd8832af4f26cc419957b2f4e5d82b76c6b90d5e42d2853c36b06da429cb7650d7864a103c6c490d71ba15f5e8c190cb1c0e354cbeb8fd6aa674bd47964d73af6235cc7e695329cab55bc72a50459c4639529ded6531ca955be9599652a95352a4b2951cfaf1e5ddc8e7956e9f9b5ec4bd78fcca02f1efc80b510fa21e2ea27e1d2111cee407c7e14fd19fa245e4b5d93bd2d5a4f32a69d3d929a5555e39e9556af6b5854bda93dea2772a0c41b8f43225d5f669088eb8a9a7385ca6951e590721cec8f257d3a6ee5f4cbec5621ab0a3f0267dca1f1ce95bce8b693d92de55526aa48dc91bdd3ae68b48e33a7b24072a2dd3772de7539cbecd5a32c1a354c70353c7a78e5f4c60c97d91dee5bca6c4c31f1b115f86bcd960f2fc245a45c6916d203e516a800c0d52ad14f1eae0917122ea381c89f93c7200136be7e98daea9a7302471b565fa7b238da8c0d01f20295f5e61897d723014076a7393772de538debe997d92b4638dc70356f3a2ea5834b7954178daa505a92ac79f0f361aac7a451b38a3a59e271bcd532c1a400477b8c1924813ece7d988af1c6d530632294c123654ebea4290f0aa3b1574a8e8e189db73b6c9d7553ba9924944bcd960f2a7645a45c6916d203e4952abfcc312afd54eeabb95251cee54eaabfd171200255fabf0d79b2aee549473b97e09f872e34abb557f9e26409c70351419aee4faa8fbd1f71bde149c302569398623f5aa92cba12a494256bc78f94aa7745a48b6953aafc345a49ec97e0ae1f539cb06545ba422568c9ec945b1c0d4a06536928125995f86a7393772c8e5834bf05255a42254eead193d91ce2516ea73960d1aa558d66b78d752c694ace8a192b328c952a69d295a92951432e61b90caa00330dc8004fd7986e3f5ab23cc3521953cbe61a8f2eac1b30d48005163981e307a8c1cc0d23053c4e61e8f12ab4730f4ad15175987a45d2813cc3d204d583eb079162aa4b54948b14f219e42458a8afd60f22bd4586b079160a02b54948b05131a2624052abed57d202954aea958b96ab3f567c5cb5083a10620c2940d2812c195a66b4c88409bab3754b2352e9a5d2516aa78d4f1107938be9918e2ea743333c9d0537d9baa4df2941c44525053cd64068f34a5b34b64420562bac5620ca8c5d18b107951aea358832aec35d84a9d5623ac4620c2ad0c1752b41440e3a49102a0d31ea483452819c3e4a0290ed5a72c5a4872831c7c520c54fbe9f793d8a5070cbc94b4e89873e3a249414f91865e3e42ac0c24d2b014fa69b493e8a2cb4bd492b52bba2363b32a00c8410fee172ca00545ba8b64312676d3f1214e37ba70fce1f28c94a5e13c8f90a6df287caa652a987420c74954502589f640da9f7d6ad242136866d0852d27dd497641f8c1b1dee45b492e520f90763fd4907523fa6d21fb2907d20f217945ce8bd91729cef39dc8a65721ae4248fab8ec8370c963bb291ad2e1246956f612795bca74f035420893a72e3a341aadec3792b794e6e9869096a16303340b490b0afa31d1cbe850e1a1c220da927ccc5198e5912affc8371bd64c8c29695fe9a1b20e46868decaba7204473d5731ae6220dab36cf7d2cda37b2731d14b28114b365368a1f261629d441a92cd1cc6574a7b5c5330c963daaae9d4b325c2) (ReplayFast.packedGroup 6 0x42dc41b9477155a20f4a298a33229a20d4510820b076239b4aad95272f065de4b5d972d20924c4406a84110aca4ecc02e9569049e56f498a8d07107e46f43df8f0d0a5e5ed2bc1cc09179220ec80f8b8b155a45345108e6d216e514c51994772ab6549c91d965325e6569ca17978316a25decbe591691072408c419883d0e7e57ac59d92512aee413c9ec8e371dc22e845d457839082453441a8833107a1a8c1d8803f2ba25a5487c91892e5a4c44bc1514d9076407c60490b7106e2e2ca3b8aad10822f2441e9453146640f45d0914d10661cfc4d1914328ca55bc91d92f32ef2569caad8a1f076254b441c8b512e3e408cb2d91692c9e110421e95eb16765324ac8921127b226cc89989c7138a5af4ad9850d01723cac9bb95a31c0e354c06a84112c1a5c248bf564fa8a61cfc2a88841146626cc89989c7138a5af4b2797530a1a1044787883f0f7e3ecca209703100a20548de8e4eaa5b514ca3b914d155a42dca968832a29b2e8441d90b7171651dca29901f155a2f2441e8a33229a154441e901f18122ab45e48a330d461f1c39d945528ca1e5c59d965325e64b3cad3942f2f1a596c908916927b220cc8c5972f1e92516a8a6c83916a2408c419873f2bd6450ca32956f167648ec979925122b2569cabb977b17523b848a64dcd8f5638846e657ab876653a2a96d03d107a28cc351874328ca38444d197792ab6287ca9684f713665eaa8a6cba918123c848a691692cbd5a5641e86a32d29516e41f8c1b1dee516a917ca83106e3f5cbbb56bfa6525afa85bd0b7144239b441a820b20422e2c41d9477155a210441e9453146630241d88833245e291452396bb245648f487d85b30b723d9c831873f2ab63a2c4d192a32a4e55bc72a9023174234ec73d8f33107e306c403831f1dee3a3489887c7292219bcaf3513196a226cc89895a71c265bcca59816d23ee2a0420880d523aa4044af256f397924564bbd96f2af4f268cbd3522f906642dc41a83b12ba22884736803f0416408441d8aad108220f4a298a332342556c951922f296605b4ab58a8120921044b9680d527663dec842805d214206546718d3b1eda20fc1b4825929dd48be5569453146642dc5108e6d23424ef4b2994771076556cabe95a71c2620cc41e873f203e30245c58bc9285e2e84b2d91691a7620fc60d8ef722da568c7038d532c1a539c9ec92112f1a57ac59d4d3b8e7e560c32587bf1a763a8c9638e19202e37ac91791b327d94a8e268883d0e7e192c41c92ef0f8e524424b866f2522414ab79cf2124225bca6e6cdcd107542dea2989b3274a20f441d88332b0642dc811947720d240f45c58aad10822f245198c09203e1cfc95189a316a251b477b93e1183657ac59d92cf22b2376cad394c92b225f2c8b4916d2b46381c6a9960d29ce4f645d092109bb70c7ca54957d2ab644cc6ed8a1ea7c31cfc32585510f7e206cb1a93e12e0240daa36c83f288a4f82a96c5512a59376e4e389c527b60ec405b91d4a54720cc268873f1aee418c325855125461f1ca48849720ee54448288e8b1bd619bcbe487071bb651b2900ce131da32f24a178ed0a7c31efc2a89583287e4f82768d65b22d245b4ad18e071aa65834a7393d924225e34768977aaa5b54b4b734ed19da22cea85bd47728a6154441e88390d461f1c419864b29224bbc6e38743092e41dc85b8fdb25223704a3056f3a2d25bcaa3bc841064a51dc90094c7106e435c13c8841088a05e478c8427061a0e7c12995ef206a5374b2b90e90576047c7629386a1af51dc41e88390d46435aa63d477298e43c48f0527d873e40d4780827d24f9531e4209477088a531caeb8832a8ef2104222883b28ee09e47948835074a04441cb947f1f9220d4088820b26ae035c941883f107a51144198d772b063d246f58e192cf13f2641b8179106a574412495b69e5321047948837088a3f247948837256221042228f0e9f933c3c41f52b1a4022ceca29903d1e522ab441e8841107651dc41b8179088a4ac47e48a1f1cda5844519955b2ef22e2cb2992f3150655aca24978d04f22e841cf94e92046407c9678bc9183245c442094530f7e20ec41e9069088a19dc39d85511e6a3e2491388330e1a1c24385903b2e7e125ca65941723d145c65a891592cb64944abb904f17524f6470b8ee12b8245c4a298a33107640f480f8b8b240221042228aad17923024beb9241279a432c8bc8e711f96354cb498c2b185a1e1c1bd94f5243253844d989a31cdd3f261cf855102f209e4222803f02223f248ed9575270e20cc1e48fe70e7e4b1cb9f93c91d0e0a44a2082bb24b25c0a94bc9b31ce93ca641d945324022cec967947720463ca45a89159204240f480f8b8b108211145568bc914664a5c41d883d28a615443df8e5f10654a5e41f8c1b252e3bdc50f8ba11cda556cb2d96112ca655f4ad394c92b2248449ec8e1722da3c3c540956b29664944abb8ba91dc25704b238e711aa65a4c60492409cbf206c325873f2c6a397a794d4532546154441e96070e7651dc41d8841088a3ca42088eab27523f9c939920a9e53514c95187c7107a41a48318551088a0604794883d0e76514c40d97d50a663becb4191ed1f1243446764f29907e459488383e51e5220cc70a864b272d51de4208445107a514c41c873b28ee20d4088971b28ee20d441c8841088a))) (q (q (ReplayFast.packedGroup 6 0x20d401f8d650b9a53dca1394852c82478cb6b83b1200a561434c901b23125692802c83d09da1cfc7085711907651b4419883d09da5c4435586a920095c4641e873f1c215906b20945328da158441e883b0f7e5c44a429557106613b4b3195a50e7e3eeca12862b1192189c31691891c2249549b98f49106a3e1cac283b30a5e52dc01f935d1ea617bcafc92e8a84b50943b795e8ae235904a36883d108220ec22288332e22577cb318f912d4157fe41e95ff21655906b208835007e082ca29883f0f7e51b42b0883d107642dca42883309da1914b3195a50e7e3eecb1d88c9231238448c592552b0a1aa483c878b07660a3c7548db32392095474585ef2db139ce01f83b129d2093c73950b7ac8220d401f820b28da20f441d83a5022220cc68584ed2d2e56bc41c94852b4a57fe8c493291ee9578e41e95e326b15906a36862b107620ccb31c83d09da4bac39f8fbb0b9a462c9db57ed86260ebc21e97eca3c751b48f18835106e20f4b318832a3c751b441d8833290a20dc2e2883d09da4bacac1803f041619041d891e32c8235dc39f95a51d164edc70891891ad2561475f95ff0bd24ba2a8ec83d10725474351972ea8db2104a36883702f22a0c85b9477155a2f2441e9453146630242079499106a287c81e85511cda468491d965325e6569c75a883f183643c4b6d8ef7063e36245d0902910665e1c41e873f1466287c7368835207a46842a887ab2dda57ac7108d1f171a556c825956b2eee3b42bc3cb3b260e5e1c81197bf1b4e019421e831f106e10b4207825302f20c34b7383b306aa4eb48c2940f03ae39fc07395929b4f2d44a6497e1229a4942bdfc841106e5b5c8118a331cda4684b2992f32b4e48ec59d9307107e0c7c77b8c1b081e094c604830d179220f4a6783b32dce2d44a6497bf2fc15e1e41f8ef7183628cc736903d234215444208bc9107a20e45a792ef0d461f1c9eb94c9261a19bca3097872522556c6d3956b2eee3d4c92885a31f6a5f82bdfd7bf24a1533e9c796869d6b3ad4811947728a62ab4a368a33216e20dca4c8a1f1cda20d481e91a12ca64bccad3923b04a63024541830d179220f4a938b3b260e20cca678b5129923c2c9ee93db1742457c8b489b3245e4944bcd8fc327b238dc7708ba92b3e59dc7e54f0b955a51b4a298a3328ee42dc41b9499143e39b441a903d2342594c97995a7107a549c59d830d04a63ad441994cf16a2532439f85510f7e588491d9307204621042078c0917923c2c8d69585136648bc9288ba12fc2306418f8f8f0766594497e9254a69f103c9a7938927bd46b63df94610eae1d649489074a99f20f4a9385510d46533cb97968f1f820b047a491ad051958869579621271d3ad641e95df10655266420840f04a605e401f9499076252b475a94a7107a210475a88330e7e1efcbd18699081e094c1d894ad007e082c18691f52bd65b8c845904d20e9529e41f90f12db60c7ca539405271a0b641b38ec11faa394c762508b8762094c7408ec12ee20ae473e908b2efe46e275ac3b11082526401f820b081e094c75a883d2bbe20ca75ac83f21e20c7ca5390291d6951b685b830d108251b4a4888352ba2082c01f92a3271a3cfc7bd883507624efc087908aa54720cc41e8841216e4a8ca3694910e7e13445d09477106a5e8c34c820b2ba2288481194530c962e34207825318120c345568a33107e3064a2287bf0a66206caeb9705136635dc9d294a92bea3b4c9de926f1ae2182c74a8b5113465f1c6d295a71c265b8c9a996f32096122c6c191f91b0e362c85d56e380ca5b8c67b5491a8da408ca2988330c964a8c5c690b71082103c1298c09204251dc556883d146640f42a884d10e7e2e84a488b511e4a287c73696112ca64ef4a978ef7063e50fc60d90f1136657d4abe95a71c265c7c9d5844124022ed45db95052f22429c38b871529be0d3c1d983a72832035c90292252c6601048c380b32d5948064209453155a51dc85b8a1f1cda584477b831f146657d481e96532afa569c9de8e132756222441e873f0aa22f24900965b296645a47eb916d1502081c9d095a31c0e354cb0694e727b24844ac894c916761eacb768d1f1346571472d53ab8aa240f44208bc927562a04aa9956b296654ecb798b3b240e412a8aec5a722b950fe2a8864b0f7e14cc40d8ea3287d54be2a8864b107e51143df8533103650feb9f8e87287e3b4c6ce952e9e4b20f485b946d1082094c1d897a30d323c94a8f5491a8a651dc41985510c961f1ca4884972a2249a424b87c7107a1a8c26890630aa25b9cb9787a90ade35e474797c921f2201c6ef546da8a620cc325883d10724bbc3e387432922125c268866f2522414a951cc09204242dc1869477155a21045e4883d28a628cc9518835143e40f473691a12ca64ef4aad957d2b4e384c419873f28da4f8477b831f183643c45d091c510722d44b8f90232dd2110421e95eb16765324bf09251296655ac54092e71d325ccc73f93ad26e95ba65d0883d106a40f4810884117924eac54095532ad652cca9d8b3b0f5638847458e7b02da5ba28e2c64b20c641a42a887c7092e54449f8968320ee49a48e2926b218e1424bfa52a3907a42dca2988330e7e4a8caf597a2aa4f1a648fa514d946620d450f903d2ab65de2b5fc83d20f2579c6f9918927665afc6f450b79082) (ReplayFast.packedGroup 6 0x4abc9b491f326d220cc39f96d7106e35b4b98864b09a2122c9488e4b1dd547ce8ff91f31742596c9088089209a022c8b493d91e2e45b4a7384cd2c1a409c7038f13186249047708ba92aee4944917864b102235c476f51f3a8da20cca4393692a3a408c5c694531dce5d7459d855129ba2d44556903d13664e9451994a9143e57d4abe95a72992564441d830d2006456441e873f18362f248ff8ba12cb648448b493d922da539cb0690271c0e3c4c61892411dc22ea4abb9251245e134440891f31a2e35c427395db28e63a62a01c83b04a6103c186831f2fda0ecca01938f29be46e4a5a83672f2e01941fa83e7215e541c93c8cf105f2574c83e8ec5106d5476a368ee7106620e4a8e94dc9dcf2ab4a29883f239a3b9c9418835207a28cc50f8e6d2342594c7ee955b2afa569c80f844528da09e493d91651be6495c08f8121073e3bdc41e9023065e306c8018bc9106626cc8a0948b2f9220dc541914d167653a44d1842d277649b4a1795d5174239d48819487107a41a42a887c70d46360424b8f1b24d21e9476e8ff5247e3ce273ad21917165644b2d8b511cea48448918daf27b245ec8bc911d1dc24f348b695c122c65a4c6188f2f1c0e3024726527ba8f6092493d4fdd907e4734773979390764e34222916505b25e4a773cee7239a20e4b4a84451fb93b9ea3688391dce1d843b194af10653b9e41a9453107a20e4351946d1dce1e94a0090690aa236043e3883325de1d0c24b918b24d248fe3fb8edd0cde48faa00c83f280200fc41d830d239a51b441c87c7107a20ccbb8827f232d500641c946d106a5004b428832a80351b441d839f239a40d4bb8c83d10721a8c222883325de125c33794f12ee235b2ba0d65b2f1a5d0e8b4921127b255ae41f8c1b1dee40728e6c833239a20eca36883d290e55ac3b09742aad751b48e6956b041600fc60494532e825d7459d9003155a20f441d94011466268ca328ce92b4e4c1c881873f278a408cb66883f1dee3acc80f8b8b1836528cace96f91f3a200cb3e975f28ae3794393909d2652562c91489b31466519467495a7220615443d28e3329aa5e92914cce92b4e5d74811901f14425c2caad85652ef238caba0d3c52ad60ec401f820b28da20f48e6883b280220dc3fb96cd2e8220cc41f831d04f220f439f97c92b0e5d7ca2b92292776406a9e2d46d28a64f14419556ba8da400ca298a33143e39b441a903d234220f48e6883b280233a4aad8a832ad651245569779285e41a42a88eb3203e1fdc5c596cd183620fc5e48ef7294a408c8278833239a2e2ca36900328a628cc50f8e6d106a40f48d0883d10765004674955b150655aca248aad2ef250bc80f96cd107e529441b8ba12cb65d0418e97570fee306c5e497c92b0e48a459d89a327765e3490c921127b2447460494e724ba3b845d492971b5d413e604904f0ec2400459d86991b9a57ac39495af0f56341471a8d1f0e661cf43db8d90a0032f24800504fab3a3fe48dd904e9c672f24bae94dd209f2cec5a8978d24a25f2cabb9169209e38caa52d46d28a64f1441951cda8da473441b85cb250e529441988370b9620f4b17864b265e17b487051cda39a5b348d5883eaebb20f434c873f260220f434c90f92c5e5d728e6d6cd107e3bdc8e6902328da2ab480194531d0a440280cd59120315496bcd95251f863ae2880c83d106a15446048a33143e39b481e91a12ca65b3460d8bc9106626ccafa957d2b4e440441a903d1466287c73691a12ca626ccafa957d2b4e20cc881883d0e7e521c2a88c092d9a306c5e485cb0ba61754541922f20f258bca1789a31f625bd48dd94a31ff21e9459d880316a25354a6492511cea5e6ca928fcb22d254ac73b8e32a20353745a8971f22021d843b1962f211e4a44a0f84cd16762e34a649591203249449178d1b250d440641a903d1466287c73691a12ca657d4abe95a718125b3460d91bb22023ac459d922f171a5324928977b2031537641e87c70d46540cb1787969d0b473413c8253073e434cb66883f063a57bc186946d10663a14a369003155a514c41a903d1466287c73691a12ca626ccafa957d2b4e0c348e6883329ba5c7c5a8883d0e7e3024b668ba104f2094c1cf90d3107e0c74bab902318362f242e585d511962a0c917962f245258044d193bb243247fc73a915f2af245a4bcd8fc327b2539c92e8ee11752567cabb8fcb2bd62e32742d7c929463ac47428fbf06aa01949da8365215e541c17c8cf11d8a05847cf57c98ec21d8c3c994f0a9bb521c41e96cd107e0c7413c87c70d46125ca8196852c5e5374a5182c1054650acbe492a11d4e52ba8e6d45328da20cc9e2c839250a20f435187c7290e440c977951d092e540c9e291cd0cde38346ec956126d23c6c82d8de51bc63ffc87592691de93cc640587cf1e6156e641c8743092e56e4971866b1d35396672c900a9d374a4474d57719bea49b28cbc839232e5dc434886d127894a5e50f8aad14664a5a9fbc39f04f20924b8a829f200d3b8e7f384971dc6517470a926b27ee4a8274dc8391d3649dc7ed53f7a61a4fda85dc4f721755c56a3d82492e29576641c8f112bb25b3c6f5546da8da5c4498d8835290a4afa98dd46d107a20cc276931b0b9a173c83c873f20e95a7641a8a1f2d395c46419946d107a5c446b084ed1ad25304b4b88391082)) (q (ReplayFast.packedGroup 6 0x204483b524b8bb6204482e50779dd241727aac8370a4e3d5486f55b99c4a15340fa4d7394da35ca7a0cf412b714f0665c8cc127814e0682684ed03e9368e41b84d11b454f6e7f38643270d4b5e82684ed25ad449641e873b21693f36bc68fcd2b215d864d997609f9b3f346e750ff9cfa4b92728c7090e723a7a860d703107d33be68a819919de430472890feabeb10445198a1f2bea29b441a938b207a36bcadf9125138e27149ed850d016e4e04a70969d15025d447d38a332bea4e2c81e95771b5e4944adf912516a241dcae257038f7e5c0c7d98e87249535ceabb8d732af15ad6a3696752765470681c91c12d6a34fa8d2c03f234a4ecab77d6ef091645742d38e871072167ca16883f1c2a09647be9762a5bf3a7c96f87029e7720dc8e98fdf1e764c8a9f8cfe70c8a3aaab90c1c32e4220da91ad78f2469343e68780d31fd549ce3e3927327e2352a6b5cd6b1ed5553e42088112a9d411e41b8f43150629b4ad4916b1e8a411a689d04d09da4f2a90ed0ad24395a26a36820700d25a2440880d3083e52240c48d1302de05840e790e320c2133c20f91bd1c1a5a7caa250e1a8da081c03480d3083e52240c4816f02c243829aad46d106143860e790e0a2b32cec81192cf22b148b691693551bd14e2e7308a33207a4e2a680c207106a4ecc82450479cc2411a9a4d46d245a4d229a8d46d2472092c916551180ba337277ccef92a215a4e9738cdd245a383c6f652b982c24ae2818c9b3106629b48e794b3226659c6bd99670a04305a4a84523594da585c91a8f94a12b29b4ad4916b274a42b45198835143e40f4afa9094a25f44bc8a7902114da45aaac4c4112b11343e6879030ac9720fcb258f7d283a0d52920c0891d81591ea739646a7a35dec9e89590ad3b28ccb4e5647ac8e4904b4993509fdf3fbc6808e7e9f0320e47c08d7aafb3596cbec53519aa6381a8eece49250955e6abc90232aed399e73391dc9e43532441f8ef71836494479093512a493c86a648b8d107e3bdc60d977b1e415d0eb2d95912e853c869288f21203245a4bd793ef2ad53bae41984ed2cc159561d396549b47368c77551eb906647ac82897d10a964a42828c811106641448f597d10c96574c83b8d9d1b424a42bb7c54d0c8a5dba887cee12af6443aa4dd42b1f4941c60209070a8db5474419946d2936522ca2994852a2a00fc10583b12f4620cc322883d09da1fdcad28fbb2876521c8c4962f2b0a1aa490a8ebf26b652e4974549b90765474a299515107a5e8c34c943b1065514e41e951d10721a8ca2985610f8e526a8b2c44522c95456a36883d2a3a20d4a8a8832aa3b51b441e951d2bb24744ac286990d561aa478097e7107547468e895d1239a51b4a8e883d295a4a5441b81790fee57641d8803f04161efc3aa9119222617543cb93b10aca37dc3398d0b2b6e0f8c1f5883320364bba8e8d1cd28da5474a569295106e05e4aec87bf0eaa444ca3054ad907a51b48e6951d2bb220ec1d88253081e52b48e8927d2bae05e4889975d1065575eaeb8832a4fb581441951d18f7e1d5499e9461061a474493e55d9aa3a51b4406883d2bb21efc3aa88350aa25944788933d239a5e4cac286ab0d5241e4bf397131be620ec211830d04a64d3c9c492af199620cc03297850e7e1334ba35793a8da514ca8e88350eaa3c44bc987f722321754419880d107a15443df87550e7e521ca1e94f121f23e34339925f0db21c1c2639024af274734a36951d0eaa20f441a94530f7e518419295d904f220342a89651267a20ecbc9830d04a6537c89096b7223e37246fd8833058249ac81b9549287a22bc85d55d9907a547441a946d10721a8caec873b1c86364c7795113888a444c419904d28795c9e41f842d063e4eecb93949caa3b20cca8e8ee728da20f4a6e975d2b06473441f831f085a54749dd94dd106a51b441e94531dce20ccbae948b2f462e2c59d8a3313662884afa83b1007e082cae88ef729524e948118c1b155a400c5e4873f290e407c73c89a32f8e569c9838ba12cb6406cac286a30d5249ecb5f8b511aca53249f592152b222a0cbdd921125a64f64928911d2aee45b45d48ee12b8258348138e071e2630c46049240ab0720dcac19140a03751b441e948b0e7e39e4a4388352f461fdc1d8803f04165d7c980901b1d7e4274994962f112a5c2ca80856504aa093c3cb90c51bda50b46fc8ce31d16421490a834926715d7641a883b2eba5e8aa6ed45328da3b9c419975d16761544a6e8b51155a28cc8e6903d13664e94abe883f107a268c6ed95a72992407c3fb8c092a3a408c8019159290e3bdc18f8c1b17925b043549369283e41e49f58e0d27d25cc4541948327765714899977924a25e6c80a916922da33eab60d45328da3b9c419975d16761544a6e8b51155a28cc8e6903d13664e94abe883f107a268c6ed95a72992407c604951d2046400c8ac94870e7e3bdc18f8c1b17924c049f58e0d106e2a0cb60842d2776596490c91332ef24944bcd901522d245b467dcba124224f64a73960d204e381c7898c3124823b845d495772b3e2e2c7e597a319f555f6604951d204651b480194530aa220cc77394dd16a24564bae8b3b290e20f439f903d107e3bdc51989b329524e9460d91cd155a2f2441d8b8d061a094cbd18a1f2bea55f4ad394c92b22500cb7a95850d52) (q (ReplayFast.packedGroup 6 0x3ee4a4b9673088a32fc08f9318ace759cc65c8121263159ce20a816d1bd239fcb3981a508054c6698c9532a92f081c41e9379225620fc0458089292e1054034873f235248b2a4bd485107a05b4a4b9507209a44ac41f8445107633e49fb8df7270e389439f94d72e2a46346f54cf9840e05b4222949719f146a61868069082a330ca3d909904fa46a4123930d05ea1c44b535715901a58c49869714a9af20f441f880d258e14bc3af94d724d61efc7a9512b888a059c771883b22560b64a3d883125ea4ffc98cc445290a4c64a195379a8da20c2771c83d1dc64de43518838a42f485c7c24cf9a7ee33e29bccee32b0a20f40b6832f088a20c42089379040e51b492b8ee30d3220f292bd27b24ae1e4c3c7879522ca047c0908df3011201749b290792056035caa888371baa4d7c93690b926665054a10548d8e7e368a771cee310654e0641e872b21f13b8ea1e8ee3107a20c4103816d088a4e047128d132a0e41349f892d7291a0cbc7988dab221a5814a158811100648dc41b90f91f3651ec11091891c7e517497a8eaf1c2a50b4820510da21a490c41e883102da111482693f125ae139c6d593f49dc720f4418820702da11149c0904d28da20e413c958721f24624208927b1c1e4bd49be80d326c936ae0b6883128da413410384111c1e0cbca45975f2f724df26bad46d2e8a5c9a850ce0f26f951e6a3697451ef9443639f883cab731cfc93854158822541c419883b27ee05b41038445263207d4090832500ba37cca0a82792b723f9c8ae946d107a4f8c990910d07ce1cfc9c98837044251e40cb90a11aea3ecc6d585a3107e3b8ca238f531c723434291883d19ba4624b3e50a1907a1cfc41d948d24e220fc950924904b237b401d93ad21414e4e8ae93931ed544360b6946d00ba4f8c660910d0806353c677541582da081c222931927ee07d41c88833088a081c0b6950727ee56e47f38839282a385424b8599263207d441d8839092e20f43a1811f024251b41038385071a0e549778dc729161a8ca4f918b261a49aca8197151bf610447d68de91f1e5d8c1a49364a7ef20cc82693f72b3202248b28279088a022c0448f7903c205b498c9599289a51b41cf8411019a4ab4aba90b12a6e34546848d5121854fde9eb8838ab330e7c13c808b01123de40f08445072e022c0448f79107656649fb5507a8da5d9298cc831263220e49b5883b082a07640b6946d00d23ee4a6fc83b061a09e4192839f04a6537c8699507215d4c6641e883309da4f5a9b5d36b10724c64419536b9066078c22295a52f9250ec3c7936b2f8a3f9c41e873f106207640f181e5088a52ec192925708224304824536b906e20449b586db24ae5c6479d883e99f34f2c9c3811f1ef556b6a3d95acad73035c83756619cf620ca6d6c837106636b4b304e9790823a5c6ae57359de22102a99c2072a65349e0b18d26a89f4a44419528d86d24eb4b3f5237882250ac91b928d106d45ee8bd944ea46720d481e8a1f1cda5844519955b239d35ce9288d72a80f501c4204ccb9996331c919905c9a4303540c44ff780ba53aa662ccc51996333467556cb9fce1904b655099907639fc84c4cf5906240f441a80d528da33d41028ff71c9234847fb8cf50e5220f2690c03f20923484b9a96b919f2545ab5cd03d106a0ec4b5c8a45264e40b412795852a02225487a88390f8e5dfa690c3b1007e0354b5c8a4500c60174993902d049e348487a9500ae6b40ac0c484232e693fde7fb94f3108233d491e922b1d1640f441a80d51eba51b41028a47148a16cc2dc8e792dfa5cd485e8f3726ba0954815975b1b2e19943318def2ae65c8425c8e19298a417c401883d2bd639a43d38e90aeb740f441a8205076200fca798cf51cf25cd4a36923d24563a2c7fb90bd26ba40ac79b825501aa5ae494288392eb620f4420946d258233e441b928722964a4c992575ba64e39f4bad828d2b0a5d7c41954c5907e0da452391bd0ec60d44a6283b31b963b3ca1685850b1220e4b2c8ee49cf353cc4208cf5207a20d406a946d040a291c52285b30b72108c3f787f31cf253cc4208cf5148e29142d985b92d9139e601f83b1107a4a147488839216a39e4ac2975b264e4c4c99256c98fe61fbc41e8e912bd53fdea79903d106a51b491c8d4b237a3fdaa79d46d207a20d494fd589253d5aeeb0b95a723e220cc556918f15054a7e41a972d1a0148ce21192329ebb40f441a8111040a412267ac83119ea3d7441d549380d251b441a82052d46107c8109493253d3d76034946d207a20d410294ff02de05b47cb4cf5907620c4186883b19ea3d74418806928da20fc81e8835040a48f4b5c96bb29fe0354a37841f02de062441b881129e65b2483090e32b961d8c3b084cf19fa37ac9a892da9ebb20c4a36903d106a05b491c4cf599ea20c4a36883b00d240f441a8841261239fc952830d107533d641d883100d251b441f903d106a081491e96b92d7653fc06a946f083e05bc0b68189106e210440894f320c25b2487187630ec24bfc2678deb19ea4d466f893509a5f34bc8b357a7af364944bd38dce9d3f3a7c3818701107e4c34a158f7d063e3d72a66c699299a20cab4fd04d09da3a827b5ce8b2ba5352e420816f02c23e8440888369fe70ecc7f94d3f907e0f44b2c57e384a25f8c17a5579840e087c6899074a0ef) (ReplayFast.packedGroup 6 0x4f927d4cfa9061a0c2442f975f2b0a441c7508207082232ec1968d27216248b40cb809721f93a869c1944d1ef637a422083e307d63a8402182192cde53a412783b3074e5064b7b948f1a82592c9f1937f0fb649327d4d1d31062081c94293751f5256149818cd1107d3ea67609374aa0720e43a186a30f8e540c8c5929f1c1a5182668c75519a13e0e4188207011252c475081991f054dd69bc8831040e4a14ba284112ea239f4883816d236a4dd401d87550f7e59bcb2894e89ee71d8c418935d1ee63ea43ee9774a3073b8472ed3771cba460cb068c31204e3c4c70353c9a7923b142208eaaa20f474c418947b220e092441f95b5200d4a1641885650aa24122a88c831233a1544a8894870d465cbc94293d72fa2383440895d31dd25202a88c8391f8e522c39f93792a221044418933707d65a34791958524823b04708805d1f065a7c0d393e49e473f1c9bc948b0e7e4cdc1f5968d088220c4ba284112ea239f4b7f95111e4600ec84691b500ba42e48cf974b2d3e20341248d7f2e713c8e7e3937929161cfc99b83eb2d1a0f8c418974508225d4473e96ff2a22081c0b6966f2f3253a412795950eaa50746f48f7b26ca3e0c1a28f2325be3a74388939aa66f4de4418974508225d4473e96ff2a22087c103816d266207ec96b8089022e42e497d8ec127be46d4aca9336aa23087c41883ef28f60fc4998968d1ef55a7ea45883126f21044ba8974527ae20e473e873f043e081c0b692d72d3e11041f183ef07d65444ac29429007601148da908d00ba026c97d9087049242fc821813324cd50a69bc91d310621044ba2820702da59bcbcc94e907665bdaa88d1d326f220c4ba293d7043e4134a4384e71c1a081cb4f811702da4b5c1f583ef10721cfcbaf96f50f2e0ecca8887bf107d4236ba284112ea239f401d91b506125fb4103816d27ca062c0dd81c1291e50641e0908d2ca95446103910723aa5444ba553d7a3a6521c10f9379082220c4ba897ed040e05b49eb86a3293e5b4cb4a972f25ae20fc706844107c60fac074942925ee47bc9ca95312cfd3f1e7e393db2d2e20e47e287550ec620fcbe1943a9f8b474c41893db233a155c20884ed1f8a176c40887ed0fde3c1c41f831f27fa379c3a28f710db6574a6f3d37927b6474c418919d0aae13b47e288110bb61fb43f78f07107e4c14b4b88392dfe1044103816d290a383c3148de720fe3c149048de10f3250d4ac2927b2c8a5d2c9a4911b00ba4d9485c90832d713f1e9bc8411106220dcba8816727b65824276969710721cfc83a90b92b0a081c7e38e7d236a00ecb379727237a1d54b485727a3a620c4b4b883909da41d4ac2960926f2059c99f8207082242e4ba88fc71cfa46d401d966f29d20ecc01f804127b646742ab941d2ca25c9c3dd87b322321fbc7838ffb1b7638f2be1d3051062561483c927b2f85379e6f3961c9e0f18a42ab84ed1e0e40bca898ffaa7b74f6cac2943aa7b74f6c40885db0ac25b0c9bc9609082205b4b4b88390c8a521441882071c1e5c7472495a4ae3b5c74208831f27fa39f4418919b236a20d401d8ded2dde523294fd29f10695b0e2b093db2d2e20e432288312d861d543b1883f287641e4ac2878d1be649ec9c98d00ad87474cb04969710724de420888312ea215849ed97451cfa05b427696c30c8a081c89585611062428cab185330f7e5bdcac294e90b3a33ac2b693fb1f4544aea1d958522563924ad253dba3a65824b4b883926f220c41038411106e059cba897451cfa4f6c3aa90a32ac65614a748ceb007646d472495a4a7b75824b4b883926f2104441888372ea25d1473e8561287656149ed883728761aac3549609107e5a5c41c958524f64de420888312ea25d1473e87631c1a37cc9ba8e492bcd4f6e8958e492b4944ae41f831f2e4e46d4a0e803b23a94dd641f831f25ca46d46f4803b28f24dd28e9c83d10661cfc8e9811b02da44ac41b8811088a20c49ed92d728d641d48a58da29a5f34bc85551d3a3a65974852816d088a20c410381f50242474c192912b106e0e7c419973119de177c7ac883b1fde46628e9d0a5088a20c4895883723a648840b6820703ea395c2ee85df2a3a0c942088d0f073e20f4bb2883309a21cfcb1592911bee383c97a805d29ca20c485284112a3a20cc0b683251a1e20f49be91892cf9539641c94e5107220cc41e90f9231233748ea8f41107d58ae41e962b2172428441c5221907a4134419914b2879474e41e912b106e20448e9904d1066192c26892210e7e3b7a8e9c83319df20c48958837088a395c6778839107a0c9440891d31fda134439f883f1c2a1bf4771930d08524a82677d0a510625474bb2883d225647ac41b4ee3a14a05b42228831040e07d408f81211d565474771883b19de3ee2852c831225651b441e9765214a44ac41b85db106251b42088561040e05b43208eed1dc620ec03494df1f7136b641984ed1b59429641b91eb107133be41d8e7f00d20c34ad68de919de4292a5dd2911ee1525e1249006a2331d5488c512ba25620caad8ca1f1466268cad8512b90620c94103912b107e1114a4b94bb2ce620ec9f8880d107a4b1c0b6844526d6158471488352ede1efc7d953f1907a11149f8820702da07d4a838e251d0e56e43df8fb2ace720f4895883f0e7e59cc65e91a8ace71114103816d26f2))))) (q (q (q (ReplayFast.packedGroup 6 0x39ca870d6e521c22102744d305063a3a2265eccbd1986426280bcd631abe405a9a6d34d106132fe65f93c09a9705b46a556e5840e51b4b7251bba376568c8ba55039c921ca41468895051d5496a9295032fc15a4ea369692ab7f354cadf56bba6165aea9c1c03f27055336a66883ca0634acc8185275a4ea20c2b1bd63710615d86bb08830a34b4694418522da8da48b28f0d50323c14f1e71b93c6a73b51b49ce55c3a3a6570ab91d72310613ef68e98fbc9a1f343c4184e63a3a6398a6b7cd6f1ad5561eac3883cad1751b4b454d8f9b1e4fe2a05c42d2815524ea498830ad1320c4b448840a04351b481053e3a8da4f8a9f2d46d27c9506e0b6950328354ab6a3692aca22f51b488b5745a8da5d12960d46d2581510ea369442aabb51b4aae512fa25e44ea7efd46d14da450c8b5523594da48d2af4d62d2e3d49d641f947924e953461d894d0a4df49bc29987bf2bd24c8a937c64324de14cc3df85611fbe167490f8deb1b6a4442703d4c922da5644ad192111c0e4f64b87913ea50328cc8999280a89b45b4ad1960d237744fc703546da8da20c26a9d46d106144fe89f95031aa544f689e884099a33344420524ba4962102938d2711081591ea819646a38347044205077a0ee2102731ce631081474e4088840a6934d244204e679cce2102be4d7c910815bcea8196f2a9a7540ca6955a3aa06568a71bd5031c6d5f4ea8197d2a75f540c9d7500da01a2102ae9d5d310815cc6b988840a207440c4204f0faa063c3aae1d5c310815b1eb6388409ddb3bb44205733aa065cca99ed33d10815b4eb698840a053540c81456a7ad4e2102819d033108145168a28840abc3540caf051dfaa06477a8a5d14b10814cfe99f8840a7334e644204f3d9e7a21027a7cf4f10813ba67748840a1db540c876547b90062102ad6c761108156e63f78840aeab1fcc42056198bba2102778c5e310814166a8190589d87540c76153678ec62102723c5e110813a1e8a18f4522d64d54536513daa0644f496c883ca27b20cc89e8e87107144f641e883309da540c3a1913d1c8e4d9c3528ef12c321b6cbaa4e878c8a1534b328e872b7259942a687bf1f6556e6adc883caa2320c4a36816b2ce94bfe20f92fea4b7084c01f925b257a0ec40a49686aa07540c41e5637a62658dab36c0e907a259bcb0d8ccd2cd9414e419873f099a3e648298fe721f9443e73691a123e22f245d0901f2ab6443a9a6c20700ba022484f4f5f843e3d7aadfc83920462d4459d88371e8652cc928957714da56fc7e5901f269955c65d0901f2ae1584e9909612a7073b049d99382aa074de44189503107601a4a8882072dca4084ad6947b23a61d843b192911065474e9bc95032a22474c418820710765b9403490212b5a05b491c91bb106956b6418820702da20ec0349199061a094cad683ef1cfe4b6c7bd944d006a336467280aaa8f7540c41d9379106201a4a88820720425b940b684110d324d84a3d8f7b213e33748648cf31bda34bca588cd31cfd51ee41d883128f6092c8b35511aa2250ec4195511a6f220c4a81883b00d21044ac286990d4620e48cc830d04a605b4a3d82d925b6081cb7293cf21fe48b2a81d50310655776103816d0822343caee9320aa07540c41b95d323a6544487c86d90e7e4c04a43962f10221b6c3f685dd1f1a20fc18f93810e121c347e396f50f2e37748549379082220c4103816d287a413470783b309a247546fc8f6b23fa3d52a88d503106e574cb988fa98d5241e4af386dd22893f1e4188207250946de94291b6aa07474c41893792a06474c9bc88311f8e081ca4592852e8a1044ba897ed02da39f47d491d310624de4a45929f040e4a14ba2816d08225444ac2975f2cf649048e9883126f24a7cac2967b040e4a14ba284112ea237d468196a5285a1efc696883f1bda10b439f948729e25bd43b093450766436412a938ead4b56148e994610ec253c2920cec1248237cc02e96a519ba427c12782852c5e3af496e8796aa23522ca888df5197e4dd4724975f0d52579aa88d1d31f8e522c59d8831259e2ab49bc8a6d2a2228cc711929f02da104410392852e8a5d4473e91072d6a287c7369611215a569c9838fa7179233d48ee8df119aa4b94186949f17162d44a6495911ee60eccb7b883f18363bdc766911b217248cc273955b24a23834abb91812216374471393d9261a407c5d08e1724ca2ea4adf8ee11f9657048bc93cd22c655fa7b9d48b293e2d44418975f0d520c347249379253e5d1420897511cfa53a480393791f8e474c418974508225d446f68df904aa48645c58fa7155a29b4a888a331c4639b4b0890ad2b4e522c59d94c92b224b3c9838207250a3d0c5e4816d19ea407caad95e72f96268c8e7876324a255dc6e893d91c2e3dcc0c580d70692554461589b31506555489b917d1e3a302472e51dd9f8e474c418948b2a224de410392852e8a1044ba88e7d220e3dec59d92cf155a29b45198e23253e287c7369611215a569c9838fa71e862f240b68cf51bd237cc02e936527ca035c5d081bb0382407caad962f1346473caea915f23ba474c4188207250a5fb41d983a7283a5bdc6ba830927914776a74900718124864b528253069245a472491dd13662e2c615967d16a25534afa977b2aa23f2c6e88ba9150645ec7e891829f533ea4418805d1f06) (ReplayFast.packedGroup 6 0xb5c839900d10720c340348415049a42bc69b8d331a5e0b6416b8cd72b0a1a6414a931f1de200d41d98de90ac25aac8de8ec699af41d439f8832a0e741cc833958519ae37a49a59463106a1efc2ab95ab07065e12763c0cd1fd556ae3cd96152b553bc61be838b263d391e351873b20e93ede8069379040e5df2b99c16708223c3cb99961b1f6d5df60b3977c9f6f3edc6f6500da01a391c7789079287620ca806d00d106a51b476388371e862a0c6b58b512a9e5c9481e8a1f1cda5844536916b215a28ccaad92352c02453c8a8971f179220e47cb883f18364b147cb883f10623b1c41b978f1ad620e420f97452e454b1641d8b8b258a407c9e88b3b18125f2c81192511dee45a4abb910f1ba254fa763d78f23a63b1c83097c91065553ebc7954f0f2641d439f8832aa9f403441a8a1f1cda5c94b08946d14da553c41b8a831e8647c47ab8dceaf1f403441a946d14da287c736916b2e4a58448568557179235ac5a8883910625e3c41d8c09083e4d8481c954f1676456441b8a8320460c347a191f11742585c96c8f211e96331c66495b0a6c3403441a946d106256b49b09735040e4fe441f8ef718363024bc7883b00d22e345368a1f1cda45acb929611215a40f4519914f0aae2f246b58b5110725214975861d2ab620cc91a908322a25c7c34c878d16764574811830d2992564466e8ba12d5a5f62841d43b106556c641a903d243226ccad852eba5d620ca9b0c831040e5e3c41d86ab26c201a4a4290831c3a20cabc7d78f267e1cfc419578fa58a2cec6b58b51201a20d4a369725207a287c736961114da45ac8568a332ab648d4a64978f203e302441c9023227a20c48ac85571792589cbf0976b250e553c831975526ce375c3c687b71ec9375e6eb95cf0dda2e2c5d097429baf375c904879aaed7302441c902310622d448ac8b3b14da20dc5418f432af6373c928979b230245a4ab593d917424842b92d00d28da287c5e48d6b16a220e4b9288312ed6511c0228833136658ec39f94872b4a2cec8ac933f21725f048118f97208e5324a5e901f17423024ba18b8b273e1bac733905aa97b20dc7cb90231076107c7a5c831107601a45c694c918123d2c5d0974302c252f2bb5d76b270a20cabb5d76b1ad620e48728837265620fc1e8954f26ce46f476392870846474c41893fd2cd2463439f8832a31b41d48c693b72b0a573c26786e71076094c38092af25b60c146865669ab4a20cabb5cd6b1072439441b932b107e0f44aa793671d8e4a1c8e9883123125dac7b890b32cd2398cae784cf061a1bfc370883aa1cb058410f883128da35ac41c90e522365db481f9075267e3dc41038f97231220fc1e880e928123594877902b26ba3554ae78e82a81320e41e88e63281250ac7b79593235d4396872933f0e7e20ca872cd6b10723e5c41f83d128da20c410390e52b86493cac2943b106543be41c81bf037a46be73e8ed91a19439641c8259057241caae1d5c321ca59bab92c8312e4a56ec99f5725ae4a35ac41c96651076107c7cb9723107d5c966b588392cca20eca36883328765f2439f94870d525c9499f8837040e46bc0b090eea01b40347238ef120f250ec4195511a60a5444ba5500da01a0814418924b106e20c48068d6b10724d5406a919d28e220ec962913d1ce620fc806935521e60354a38883b258a35ac41c94852e8a559c6f6524b807e4d54995954f24965214083883f237a108c92d80d52c6d40368068d6b107220c4bd1913b295620ec89d900d1dda20c46a98213007e15846b58839258205bc7238ef120f2334490690b3269a39cc1d895a12a063b0412491b52d624e0c15082a52cde0d0493a52c1a01a354c06a88311ad620e47398eed0426521496081612ace37b4b3784232c7e548c99691bd277552ae96c883eaacf56841d88213007e559c12494ab197237cc02e93491ac241e4906909ea9575684a55804327053bb64188d53042600fc2b08d6b107220dc8e98ec70c8252147768fa120ba46f421194d11ce60ec406a83531ec2544412493b3257a58dc73e8ded1a22336c84e976b257642e2806d13b10621a64962900d107620fc10596c726c251bc41b96892a9e52148de806901aa337497f546f841601a4a3756c7a58a20ec41880652d8e082c34c936128de20dc8e991b101aa51b498994851d3151bea36946ea27744ecaae8699258a20ec859883123120194109841f254a5a8ca88922caabb557489d88312bfe354c41882132276018c9fc932b106e06fc69084231ab957fe41f95ff2e8a20daaaec83b106235acbd18838a27744ec41d88311aa6084caae8f9727f2357489e816f084641247bf9675238d557689d883b258a20fcaff955d267e1cfc419555d907e35ac41c883104f239cc41b811102c2557495492bd0886079c21f8f752936332a7bac03f074a3dd49bd8decabff20c49628213007e0e946b5883923a63b1caa78ccb290a1e4caff513b9ad620e441897a3270a20ca6b5c6a31c855f86adc947b20b945d681a8e7eab474f64b2351a194da39b48b58f45203e2e845e488371e862a0caad910f234248d4abd94d323e253247e69210a7832f2441b8f431506407c5d08a6d1cda45ac7a295a72992564490894d32ae255dc92894b3261647c284cce492b49330e41a811120913f3e7e7883aa99f533c4184e738572)) (q (ReplayFast.packedGroup 6 0x449a9fed3fd25c205bc83091d302c220da970c8331c8e20f46a988312a4e20ec129830d25c24abc8ff965527fa2e8496d8b3b259e408c50f8e6d14da45ac20f806918122e3410393e329124f3cb098bc91a86035c73e9089263e3f3c17f83af2ba620dc5418f451e86523c7628d292f1254f404895a713662d4471589a3138a5324894965b259a5644a70916924223f2c6d793d922e64f1a694d527107620c4186931f0766391c41a883d04a64b6c6948551283a3ebc8338d2f1a924cc2970d3fd1c8e20d4ac2946125c2391c41e8d531062549c5e482772b0a2e8441d830d04a64b6c59d92cf143e39b4536916b083e01a46048b8d29e220cc39f943b28ae2ab4103930b19ba5a4c85691ff05fe569cae98f3d260e20dc54193a32e8153c64198e47106a20f46a988312a4e2f249fe958528c22e8441d830d04a64b6c59d92cf143e39b4536916b083e30245c694f10e7e521c980943b1bea5a645568ec1269a20dc5418f45040e569c985803b1e8633ac8f8930723fe52cc17f96a72e814b863df883ea7fb354c418952710760c3412992db083e01a48de93f9107e4ff4103973b25c24f3ca6793711d820a149a65371907a354c41d841f2a4e20c4186825325b6081c970937100d24abcb0982ff2ba620ca9b8c831107a4dc48de8e47106a354c41d841f2a4e4fe441f93fd155a56b49b38ba1061a094c59d92cf143e39b4536916b181220dc5418f451e865d14ad394cf260e0eccb08974504a60c3469f8ded255e513cac2943d10655846b08855123e25b9ca598b5117923c82970c83d26e246f47238d531076107ca9393f9107e4ff45e4883100d25cec55695ad26ce2e8459d92cf2046094c1868a1f1cda29b48b58c09171a05ac0b08ec115024abc8ff92e119fe569c98397432d8a52bc41952e1952e4b840c192feaa4f391c41a883d1076549c7ce93af107620c49738fbc9f3b20f44198e47106a1a643d58f9d26ce15447a794f0ae77081c81056a78ee25a9a6afc6a91abe398a697c83b10620c3441c8e47106a155c8448d2f0c425cea7dec83b00d2081c8108e7f23314dc6ad6936726e1357e6af8fbc9c8f391c95f883aa6e34dc48064e479c8e20cc82693849c8f20ec72388392a7a4afa76dc8390d461f1c24b8eda9c8f20ecbd188309f6f3edc7238d31907234c434c92c91ce620d2964d2c9216634c434c8839208e3b0c41d8b8b16a25ec48599047107234c434c94e90f7e0eccb7d8ec3107639cc127855725920ae46ff900d26f2446c70d870f24d620cc84c8207099a0a540208f93199a34acab14ccd849e33342088839199e059cab683450316187c82a511ba2364fcc41957b1907e0964806842d207a446c80f91591742596c15c8b3b2f624de40b3841129d239cc1279655075e0c7c78783690766287c7b8969121263524924909723121c9c3958a33285a385469c829523423bf4716804120c641bc2d497f51065558eab1926b237a41bc208972aa59342cc41c8d310d320ae435590471d862e2c41d8b51199a333c9648ec3107642cc41c8d310d320ae4823900d285a3b244498d251a56095c41f9007228e0ecc2ab96ab24aa37cc2088ec71bd24b9484c88329d9350b441c8d310572411c6ff8ec92d52511ca5097aaa593419c9648f471a4a20fc8038d990572401ca23901f22b22e84b2d8b3b2f6240349bc92030572401ca23901f22b22e84b2d8b3b2f6256ecb1288332132548450f9447201a4de49e09789027e558c8298f48a40728cc9019563207a363c50f91a09b3320d46c79562a94320cc32294a10e7e366493557ab8d3239cc41a52038ac2480a859cd3110721a6415c904721665eac69888390d323334667911b1ee246249be57aba0ce34941cf9006a16720e434c837d29d134c669890b31d8656bc41d50b39072333466790b323124df2698d0471d8620ec69895af285a20e42b097aa9a633b0c41d9047107234c469a900d2ab258a48f3856129f9479e8f388349a6b1584bd5d7ab0f3534c641c8d3104b21efc41f4d319a62446c7084d3190720ae48335047ab0a384439f88329d8720e48069379082a01a41868d2f1d86411c6958d371a6234d417a82d92b5e158498488351eee561413c8ec12cf63f049ca4f77a01a56bc41c90891eee389c01a8e111066511c73f8df520f213347cc50479a5e333c41c830d199a56bc9be900d26f220e4667830d1a5e3b0cad782b9049a15849848a1f17422d448ac8b3b18565ec46668f4314da411cac28e110e7e20ca823d089263e00d41d99047201a0c3420a8069049a0964694883f05ea39fc76397cca08f55b47bb8e271366511c73096251506411c82c91f129925d8c8de83b32f995d8e41f976301d25a74a6c950ea0b309349bc965520b13f067e09346a72b20fc21680e72729543e5e4831f18323024a925309849a0ae40348415261200fca90828d2b0a09ec1d5950f1cfe416417a4ec39d8634bc8068839061a4de403484152b0a1a64844931f006a00fc1438d3d106a155ca0e91bd20b20bd473f806902ce081c9224ec3a0ea1cfc4194ec7a37a3b1a82cc069082a059c17b82fd05be41647618d471a8a590a697d00d061a4de4034841502ce34bc16b82d9049a42bc699907322365db481f8295006a37a41039508a0e74034186937900d2105412690af1a5234dc6998d2f05b2) (ReplayFast.packedGroup 6 0x4a146db8839202e5bfc41e8f5b0f7e4b5c0a0813f022e4bec7609125290a4f7c208816d088257848768d1d1a9a4192a42d639292e0ecc92a52d7907a20cc75187bf106251b494f883d1eb64b5cb7d94850c82081c9428db71072405c2998ecb2a16470c2eb95cca5af36dc41c8831202e5bfc9ef946d082220f4956929f02da3d6c2998d531066192c6b78ea31d964b5c9c390ed258e087ca158d7709a21cfc7f094411e9236e46ab4ecb9062081c942883d0f7e110476596fb2c720ecca858df5292f3b04a4b974aaa1737aca858d78ab1351b4ac4939ca02f20f47ad92ad202e20ca7adcd53203e359c6b28db716a220e429987bf106230247ad8a33106626cc32593a5295220f49bc9063255a05b4273873f2c6a29b460c8cf5040e508c7b8926f215a2f2459d91590e561c9c4d18aad2b4e408c94f928529923becb6a91392bf64a04928979b202a45a4a2694e727b23744abb959f17163f2c91c936e9eb73d6c0b6883d20c64d5420884cf1aa6206c6b38df31aca36dc41c8533106220cc32584e70e7e58d4af3970721be3f849448f0923121cac39397211b3636c42c7858d233a5bfc7b1911727ca37bcaee80cd00c63d547608e7d0f4a41c48da4f5ba55a306441e906326aa10445368c09099e354c40d901f1ace37cc6b28db716a220e44188f4302ce586c41989b32bce5c1cad489a323121cac59d916b20464b3cba297ed2dfe39f49ce93df143e4b54b469029215a3b04ba591b5174258c479392c7049200ec98687110e1a1b747ad93531bda425c8c796bb06ea2ab4b798e05259936de41e8db70aa21a8c29987bf1aa65a3c3cd87572f3e5a0c40d97d52b8e3e24bde944b0e1a550a6dbc83126f24a7a80bd0171e921efc3258d531d464b1c6db57b99aa620f434c872921f1510e5c5883101aa510a956c16d063e4de420892ad10625fb410397b928aa3324af58831040e20f49bc831f19924e9cb578aad1aa620cc39f89b3253e5ee46049455204610448c4830d1ee22e2c8268e0f23aa3df46f6888f0516096459d956d0e222f245d08d53203e20f49bc8a6d2b5245ac4d18a1f261642b4ad3962d260e596c8b4873f1ee2139c41890b52cfa1a8c2aa8b512992564490893d91c6e55c4abb95f524a2486474f55ebabd62e2c034938d2e763ee47328e0f25ce3a64b4991d51cfe34641d397e2abd75abc556883d26f229b44d995a922d6354c4198831040e0c7c66493a7143e4c2c85695a72c5a1cfcaf58b3b260e33d4604901f174251542088bc92cb645a4b368c0917922e849bc8a6d2b5245ac6a989a3143e4c2c85695a72c5a4c1c80f965b22d220c494f9455063e3bdc6ce942b1036306ca2694e727b24844bc692cd2fb64e2a6cec4d118122f245d0883d26f229b4ad4916b1aa6268c50f930b215a569cb169307203e596c8b4831f08224ab441897ed28aa408c77b97391b3a39ec9bb930d0e224b344e29597275a44d2b36c83715064e8c216966f2cda51e48f8978d1fe628cc90892852dce556c9ec95bf1c6d4dde6a9901f107a2e845e4978d24224f649bb97d3237655c4b06957729ce494460d936d16a1486626893a299935abc556883d26f229b44d995a922d6354c4d1883128aa0c7c20892ad2c725ee46049023203e2e845e48cc90076486470f90ad2b4e566cac286990d4646d459d8b512bd20c34a648b8b2c1e56448b4921127b238dcab8957724a24a04966972d2a21566e41e88332b36462487c559b907a354c4198831063e5ee4acd904d00761cfca2a8411255a58e4bf68207269a4a347f580cd1d8257ac8da559b907a354c4198831063e00ec39f945508224ab4b1c94231ee246248da95851c215abe41e88330e7e521427696af20e94ab60b68441085243b2b1cd7ed082258e4956959b27c95abe41e86992b0a51546a9883110664264b57883d1aa620ccad287270e5620c42b086a30d561aa4a2a8411063e5ccc41b82072646415c32197a11b5a18940b68dbd1efa50ac403881910364ea4a7c97f52f3207bc82487b72e195abe01d96aeae674de44188d312e654c16982974aa24b53346a954559aa620e4a2a88392d2a20c441e820710721a8c8929189264a287c01f972d01aa0ec4b4591a52586338c0985325907a4c944189379253e20e43518d530e7638447c08c1b063e5ee40b682070822383c7d38fdf203e2e846048aad16762d3c5368bc91dee456c973930b171642b490e965b2b4e45a4703515ba64a05b47ef883d10721cec6a9901f174220c49bc929f063e5ee46048207155a2cec3518b4f082229b45e48ef71c224494707930b1f4e42b490e95a72992583c8b48f8118365134a7393d9242256448ad8b8b00d249127c0c8390e765a3c33b87590ed63e046c986fca2b74c2c9bc841114da5644bcd8b8b1eb6494473f93a322b65982992c8392d2e20cabd0d7a126494176374905caa4b4944a924e41a33a20c2a49c83b2926354a9e1c839107a5a3c35193c31c815e7641c96971065583e8af960f203e5e729d1c83715064e8a6a9cd531c8e20e441a87c7197a20f435194611c8620cc9b395ad252132f641d8831288603348cc8cbd1cfe3dec9734d53906220ec6a98069083e549c186825325b64ff465e91a72dca05b4103973b279e48b476090feadcb4ff441896e510754ff66a9883110764ff4b44883702c2))) (q (q (ReplayFast.packedGroup 6 0x330a822c831107a4b64556946d14da41147098cf5285e268c8184d639ac620cc2488d6ca55b494c73b52d9a5b220ca9a1d3431061382620e8e089ba75d246f65321a642374aba4c83b00ce5d227adcf351eb54b6679a92d8a0bb3cd482e4e939e6a3a4a9b3cf3526cd4fe679a93f8ab5b3cd4ad64d5f9e6a357a99ecf35267949c679a92709d2f3cd474b51c19e6a470283bcf3520ed501e79a94069cc73cd473151d39e6a474abeccf352fb15f2679a97c8aad73cd4ab54d6d9e6a35b442051eb9e6a47ac420501d9e6a407292ecf3524b9574e79a95d2ae633cd4b9856999e6a5a62881cf3522055bf679a96fc9ddf3cd47774d5d9e6a35728a2cf3522893e5e79a8f96ac933cd4b244f8b9e6a3e2aa18cf352861452e79a914aa7333cd49cc4ee99e6a3ba2a3dcf3528f55b8679a96e0ab733cd4adc56199e6a586282fcf3520bd4a7e41c8b512be54de6724872926f957ce59d95f29e6b3cd49bc929f10613cd679a92ad107a20ccb9495de9e6b33449565729ae5220f49bc92ad088a3cd40b68279073e0c94b9d883b2ce21044418873f258e5cfcb81954b1fce192c6fc8d13106e508ca74977ca55b5cec41d883f255a3c3c65f966510723c3c41f9697197f4ab44188445023632fc7444f0f907e4ab42228f0ead2f5a5c4194f0f907a4de441f8f0f106e35cc320854d2e7a2cec5408a6d1466388c81e92ad1dee0cbc60d973b1076407c5d08b8b082220c46048bc902da4ea4939883916a2408c9419159143e5494b2d955b215a47c48b48f952af645b4a648fcd261e4f64b23910f2f663baa6b9c83d107e3c3c41b92ad065e10440b693a92e7620ec41885511ae6581c72b92729ae72ab4b9e8b3b26f220fc7878a8114da28cc711903d1dee4ab460d973b1076407c5d08b8b106230245e4883916a24a0c8ac8a1f2a4a596caad90ad23e245a48e78f951ae645b4bbd95711cee568ab9ec83d0d325cec41d973d10655c0e2a89702ae7720f4b9d900d064a5424418937900d259c4208839f262e0c3412994ed019a5e7413c90d31cfe20c441e900d073e40d4b0488329cff39fcae48d3702da584abced79d2e775cec9568cd1107d5cee41880692e761044192941b23c20b5c7bd5509906201a46a983252a124784222816d2e76022c8ef550982da20c49bc80692ce254248ba963b106545d66a98831073e45d48cc5671840e20c267fd5a922d642b467f96711c3d5d461cf94e89ae729b48e78d72a01b40349568cd1107d403680684ed10653d6e6a98ba1203e5f62a92ca1f26155806b009524a61f407c98757cbaf1a5f2a8c0d79b230133469bc883d1066577c66888311eb6154494f4f5b90623d6c41b8cd108225d4441994cd0f7e5ee494f8fb32b8a33d40b38207198a39f47a18a3313664e946748a8314da47c4b0b915322a22cec98390231792354c80f873f2316268cbb091331b9e57548b08dcf106620c4bd3979b16a23f4cb4b8dc4a2c3458484c8aad29c23f4c7e586a32da25cbc7a44fcb955a408c59d8a6d1aa62d447e5952b1ba2534ca288ee12886287c8be50998e7e354c41884ed213241d47db95851db15ee6bdc88329f6f3edc4185695a7464942a66d4cd2d2a20c49e1919cad2b533441c8f5b106e33443df88312d2a20f47af86a3106a51843ac8757295e20caa66cd53299a4d54af18cd1107a3d6c41b88312e8a10441038aad02ce1efc59d92852dfe5fb4ac48a1f27be37cc044805d2a324a2c92a93e308820ecc0dd81c11f4e2e2c18682531fde44b4b0a4fef99a220c418682531fde5724b10931c9f4f3d6c41b8cd1082220c46a9901f17424b3c5368e6d22d63d14ad39307040e4a14ba897451f4e20f4b2d93c116a25b449ac87590eae4a4441953df9aa620c441b901f17422cec967935514da39b48b58f452b4e4c1cba284112ea239f4b7f8207250a3e9c41e816727be5a348148ec1292e5d2c1d996e716a253248af93c1171601a41868e7f2b924234aca9612abc71584af1883319a23d6ca718f5b106e20c4668935508225d443ab875928ce059c6a9883d040e3314ad78e7d0e7e42647089585236a00ec69854e3a9c6428cbe69585076620dc9aa81671aa620c420894e92ea2081c662966f1cfa00ec84c82909a6334c4bbe4cd1a7f23344819816f1d263e82668c20710614b66276900ca06740cc96c883ca06720cc6a9901f174220c48198b3b259e3d6c41b974518124a14a368a6d155a4fe43df8cd12ca23574ac2842323b23e9c41e8bc92da61cfcaef8b511c5653a473e8e872abe37b480395a7171600ec12494c92cb646d4ac891692172484482693d9278e55c4abb925127464b54a3296b51d49557e034825321a653aa670d4e919c2401cb2a966f0576557a819d28520653d6e7ad8831040e4fe43df883d2aca4a143cb4f5b9eb620c4103946d202e4b5c044841126ca035cb1c8833253e35bc6db88392dfe3304b65883d0f7e5bec3d487a528b2354c41892c71d46206c268873f1aee51047288e2f25163d52b1cd46d082220c410392d726ca035c0449285107a4ab494f901702da3d6c29987bf027a5becb1c844103f2395ca228e2f1ac2542c41956398f7e20c4a36929f107a3d6c10390172df604fc0a092851b6e20e429996391c4e56143cb87590eae20cc325950a9c4f389c986881b2e7220ca96bc831040e) (ReplayFast.packedGroup 6 0x33747bec83129b620fc0b0820728da5d148158f7d063a065c0cd8e5921213c7ea6d883128da01a40b082071e3e53fc41a543d9062536ca1e946d00d205841039745083e53fc41a8551267a20fcb918d53238220caa1ed4db10620c345d0943d2b0a4b640b0946d2e8a449c9be8cd11cfa20c45e4820700d240847608089259e0a1474052cf9062536c59d92cf155a51b4536820700d20584a7f8a1f1cda45ac7a295a7260e449c186974526fa334441f8ef71836094c20f8c092046533c8de91b716a2580472293a29cfb20c4a6d883f28da05840348207205606ec89397451cfa094ca44830d2caa4c7c957833f068a0ebca7595812cb150f641894db02c251b4034820720560674a1e95851066354cae986df21f150f6a6d883125b2081cac28161279620cc826943cab0b561470495850d321a8c41c9343171620ec6b283d11dee28cc66894652296398c4188c0918364b64a368a6d1c4620e48118b5122b22cec67a8aad17924acc85695a729925e6c92891cf106620c4a6d91d302c2081c955935d2ab63e2c50f546590624b649a18b8b2b0a1a64351883916a2359477b83d11812408c8ac8b3b155a51b45368a331c463d14ad394c919a2306c5e494652d293826668883ead2b5a54bcd5585a9b620c496c97451aca1a8c41c83c907765614a368161040e0e7c1c48699071a0e1c70492171e5a40ac04b809526fa51a4a8d8f7aa6874d0c41894db28da01a46b2942d2b0a05841038d530d461a6441c830d083e5224a7f91272056094ca7d883503765954957900729d60ebc1d983452b0220fcb7d93f91aba3e5c4198d950dc63c9aac0c893079e56029a1d5850d461a6441c883100d24d0cba84d658d463592ba8c83129b60584103946d2ea253aa98fd4db10620c3498f933a9acb20c4a6d86ab1aca5b8483c86a92d321a6441c958528da0584103966f2f4620ec5c58e97106626cc39f92e51062536c5a8883925b22ab4a368a6d2b5245ac7a295a72be64c3c8ac8ba1203e596c85c8bc9209a4f6488e95c12ae2494c9d193a51cc2087c50f810721f9570660d95c124b94b9697291b500ba53a4b2c833d067e062a8dac83129b651b40b08207236a4b9401d8ff69d2f536c418946d02c23a5cb2484231b52586c41c883319a220c4a6d873f25b25d140b082072ea2330c9bc8ded1ee237e48268d1324e24ae47f396d4af4720c4a6d88392dc25a64b37946d02c2081c18697a3083e094ca449127106a4abc14b8ceb1fd20cfcb2887bf2cb135966b284e7106535966b286a91d464624af388329d473a8c6af88391be659be41894db05760ae415e82bf28da058410397452cde39f4211841d0832417c6ae8ec528563e9441f4df3a9b620c4751869910725614a368161040e37cc7498f972dfa3654211960b198a586c9be8d5310661b6c39f8f709be737cc41c92e59062536c41f8161040e51b4ba292e5236a46fc01d96592cde5274211940a9d4720c4a6d8839237a4fe4751946d2b0a1a64b2c935f00d22e2c3c98d53181235943548a6d228645ac8a492751c92579c41952759062536c96c97451aa620e441f8df30d322e84ac2946d155a46d401d803f24ea5274986825b285658c498289b5212a384a751d4db10625d1415f9275293a4c34a15963110654d7ea6d883128da058410394eb26be00ec15f90b92369536e41b8833107a536c7518d531dde4d9cae9943d1e6a3ea44204eef9066536c41e88371abe50f2751d4db106650f441e88370f26357aa6dc83d106613ac273883729b620fc7518eeea9b720cca6d948b107a20cc275883723a636fc211943120ee3704b9c4dbf906220f44198dbf25b241341038dd321ee139c74c90f92312536c9c08aad28da29b454089b3134633fcad395a9225e454459d93071b862e2c2758e4118122f2441b91d3280e5b84b0c8ee9286256e436d86e5176e4e64a30883128da081c707831d073e0e4c68790cd2d0d5186a3087712f1a20c441e883309d620dc2738dbf25b2474ca038ee91bee5b844d18aad136651b48fe8edb0f6e5444a6a92ccaf1b5e34be591692ad65bc495693d89d3320f473188369b87536c41e883309d620dc6e195d2a9b720c441e904d040e374c41984e728da20dc41d8069083e398ca6d8e9919ba4c84b6e95d29ba720f441984eb09ce20dc8e9816f280d36fe6df8dd3292620f441988372e62358c6f588311ace20f46b188330e7e5cc496c8aad28da29b44d995a922d64e946be95a71ba62cec67a8a8123e228cca498dbf134640c4aea9291171630248228bc9040e20dc35495ad288a515ca188d4b1dee108c3728e0f2de23e3441c8b511836408c928979b073e4de418e96229bd741dc6f586e7228936fe41e8833106e474c87c97391b7e20f441997310e7e52ea948cdd3292620f4419883723a61344b98873f1ac6370c3839291106620dc6df8dc121f21ba4a1852919dd24a4482e8f709b8720cc41b86e30dbe50c46e19076a92720c441b88330c9620f441d8d5329260c34129841f2ba647ac870974926fa20e26e9c831106e20cc325883d040e374ca4588329ba720ec034830d04a6107cae990e12cba5b7466e8dd2af37354cbcd91812aee45a473b93d92039384e5e4883f1dee306c80f8e132e3e5f6494f948b106535a66b48d672b5a3fe2704c83106263822661c831040e)) (q (ReplayFast.packedGroup 3 0x3bdc50f8f5b2616599caf952859062081c9424cc3a9b620c4b2e883b25b220cc39f904d02c2081cac28cc30aa255e488193cb044208647f39587270243e4be4930123121c9c9fa883129b60e7cba28161040e51b413c937d19c2586c1a0842320be5bf4bb953f590724fd477c947b2485597641894db2cba334441f943d10721f1c39d904d2b0a5e04034820704a64a14ad58cdd28f15976a6d8831287a20e439d904d2cba5614bc092d928da01a40b082071066581424b93cb044240acaf78f7d04a6563c718504dab0a413483a565da9b620c4ac2943d10721cecbc092d900d20584103965d1e3e4f2c4198ed7092e) (q (ReplayFast.packedGroup 2 0x52bc41954dba9b6597441d948b1065536e4188cc329b6334441f8ef725b22ab4a368a6d1466388c95990ad2b4e306c5a88839179259745c59159253e30247ad54db9986334441894db25b2087c5a888391792330cb2e883b171651b45368aad107e306c826873f1065413682695ed1fbe43f48ac8c09020e) (ReplayFast.packedGroup 0 0x83d10625614a6d8cc3040e4a146b491b726ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000840000000080001000000000000020044020000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000840000000080001000000000000020044020000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000840000000080001000000000000020044020000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 77, 86, 90, 101, 156, 175, 210, 215, 228, 235, 250] 0x400081000840000000080001000000000000020044020000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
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

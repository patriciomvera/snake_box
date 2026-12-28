import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea394718c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10f1fb)) (.fork (leaf 0x1ae2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf55e3258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd260)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c678c7)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x117e2826c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61d439833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x4e01c)) (.fork (leaf 0x1722844c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfc5f13e0)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe05b9370)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be33c4f88f)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c436)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c244)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x132834)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16228448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xed5d3254)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11f637270)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c437851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11d88a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf95eb25a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdcdb2362)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a453889) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10fe18268)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x131832)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10d18f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe95cb252)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11b62f26e)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc658523e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x72064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xff5f73ec)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe35bf37c)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x114e22442)) (leaf 0x10f1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd5da4246)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c629c51883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc758db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12363f272)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 6 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbcd722e2)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf75e725a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x143856))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb035e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x10d1a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615266)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f63bc768eb)) (.fork (leaf 0xfa1d439855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x13e25c4781f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1035ff260)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac678cb)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13783e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61ec39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x5a034)) (.fork (leaf 0x1b627c4d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfe5f525e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe25bd24e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c5b897)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x113e2043e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43b859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x123896)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x13625c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b826)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12163b272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1d439833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfb5ef25c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdf5b724c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023c440871)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x110e1a432)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xfe1dc39867) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x122814)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105e04406)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x112a23)) (.fork (leaf 0x16224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeb5cf252)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2402803004003004)) (.fork (leaf 0x10d19b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15626c45883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1368bc)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd7da8248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1338b6)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12c8a8)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x125643274)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbbd702de)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1161fb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12d82a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdb5af24a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10de14266)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xf21d439855) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4781f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10115f) (leaf 0x102dfe260)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f18d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe6dc638a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11862926c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5602c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f82e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12781e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x17e2dc4f897)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11361f26a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x106a0b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10614b) (leaf 0xd2d9e33a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x340580a012223846010) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee5d53a8)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x139842)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12689c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xd219c32863)) (.fork (leaf 0x1722a452889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619430)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xced96242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x105603262)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea5cd252)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11c63126e)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2102202402803004)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xffdf83ee)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c124e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1722dc5a8b3)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124818)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x102159) (leaf 0xf25dd256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13a8c4)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3b472865)) (.fork (leaf 0x108a0f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbdd742e6)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf85e925a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdc5b1360)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xba16c2a853)) (.fork (leaf 0x1111a7) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x134838)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121892)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x103e00260)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x129822)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1b235c6a8d3)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11a62d26e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 30 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x105147) (leaf 0x11f80e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x6604c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf63ea)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe37a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f636c5d89b)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x114621440)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e434859) (leaf 0x141852))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd4da2246)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c1b827)) (.fork (leaf 0x15629451883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf05d9256)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12263d272)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11e80c)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7)) (.fork (leaf 0x1722644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfbdf025c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb824c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f44087d)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11161b434)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x420740c815)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106e06262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a8a4)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb0d5a2b2)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x120810)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11519b) (leaf 0x150870))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1308b0)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3945a875)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11762726c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd8daa248)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d452825) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10ce12266)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10d1fb)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf45e1258)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x125e44274)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea39471865)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba56d236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf5de4258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12581a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10d613424)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0xf21d439865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xca58d240)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12620c09803)) (.fork (leaf 0x1be27c4d897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1025fd3f8)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe6dc6250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c678c7)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x117e2844e)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc29833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc357f23c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x4f01e)) (.fork (leaf 0x1b22844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfcdf225c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe0dba24c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3545a895)) (leaf 0x1121ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1358ba)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xd259d338)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeddd4254)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb255d2b8)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11fe38270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021c434851) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbf57723a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12e82c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdd5b324a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x20238440861)) (.fork (leaf 0x1d22a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619268)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xce595242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152874))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1318b2)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11018f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe9dcc252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11be3026e)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf825e)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15623445883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe3dc037e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac5d8ab)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd65a5348)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x185703604))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10ae0e264)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16a25449815) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a844)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbd5732e4)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf7de825a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdc5b124a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1101a7) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615428)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3b47586b)) (.fork (leaf 0xea1cc32855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0x121812)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe7dc838e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac6d8cb)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1378be)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61ec39853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x101147) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5b036)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfedf625e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe24e)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x17e2ec4f89b)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xd45a1246)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c17827)) (.fork (leaf 0x14e29451883) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1a626c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x121e3c272)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 10 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc157b2f4)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x85)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdf5b736c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023e440879)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11161b268)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122894)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f899) (leaf 0x153876))) (.fork (.fork (leaf 0xce19431823) (leaf 0x106605262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1a224447889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a824)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc758e3)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34270)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc8589310)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x640a813024043084)) (.fork (leaf 0x10f19b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19626c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1288a0)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x116e2626c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd85a9248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10c611266)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x10f195) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf3de0258)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb8569236)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125643484)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca38c52865)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12d8aa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1f61ec3985b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdbdb024a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe16c2784b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x10de14426)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1101e9)) (.fork (leaf 0xfa1d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4d81f) (leaf 0x151872))) (.fork (.fork (leaf 0x10815f) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac668cb)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x118e2a26c)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc3d802fe)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x5702e)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12f8ae)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12789e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c4f897)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x113e2026a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43b875) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x123816)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13625449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeedd63aa)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1398c2)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc05792f0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfadee25c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdedb624c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xee1cc33863)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x110e1a268)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac718cb)) (.fork (leaf 0xf21dc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcf597242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105e04262)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeadce252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac738e3)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x138840)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x610a212422843084)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1005f925e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15623c45883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13683c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124898)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19431845) (leaf 0x133836)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12c828)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11b806)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x124e42274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea39462865)) (.fork (leaf 0x1021c43786d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11d80a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf8dea25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x102a03) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdcdb224a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1cc2a853)) (.fork (leaf 0x15229c52889) (leaf 0x2bb))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1348b8)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcd593242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x103e003fe)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1298a2)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11ae2e26e)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11f88e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x6b056)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xff5f725e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11e23445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf24e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a8a5)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x114e2226a)) (leaf 0x3b83f0700dd1b43504e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e42c839) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd55a3246)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf0dda256)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x122e3e272)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 6 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61d439863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e88c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x87)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfbdf03de)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023fc4087f)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x111e1c268)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd159b244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619431843) (leaf 0x107607262)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224446889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xecdd2254)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x120890)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x101dfc260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762744c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd95ab248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10ce12422)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x10ea1b)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf4de2258)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb956b236)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125e44486)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bc4264838302be1c0449f43838dfe0e0a1c2c8691392218a1c1c70502bd044649589230a06153c08885ea86fb0acc30582c485671834308827a855b0acc156815c86f724cc46487e9112d0dd645e892886e71aa43578158809301244934371871a023e1d883b302b90216042808f074d0876229821d101e0e321b7c3f310f224b21b5c0e705810da649883b301ce0e421b3c3ab12d60e92177c2ef089e087416b43658ef21dd40af436392d2059a1aec2cb112d0d5e3af892e86a72d045ab43518f821e6a1a7c5030bd50d364d0855686971d944d3875e817302e44914349924e05ac4b58292868f248c0f980ba868b34f40cf8d3e868725cc0e4433d8176248a05ac92312c202d20edc30d131a0c2203fc07f03b6248a197cc771909064666a819119ad0ca66af83288657248c0f980b4834b06946b44329834a359a192c7cb125d0c5610e866912610c4e16e897f05bd0bf668683b51a1d0be66a984531aa906966b181a51ac90b4e39881de85971cc416542d191d22452167c5c10b7e0562165c72f02b105ae0b58926858b1bdc37c893e858722fc463893e85830e3c4bf8390857f03f4200816c857b1ba44e286e6856f1a64432407f80fe24ac288892e8563057c13d86710ddd022e498838b0726022c1d8815c855f249c07e840103d1049e3ad81270ec10aae49588cd0bc90a9e07e83a0854b24cc2da82a3915a2262148c2910ca10a4e0b289268523182c145c60904f50a1e37589c30ddd0a0e45688af05b109fe3f887f302b109ee37d86f502bd09ce35888870dcd09c605e80bf02b909b603e892b119a24ba135c2b9056a0552134c921065a099e037809a84170934105426592420cb403a809a84c70a74151815c84bb36146ca420384062fc212bc20317dd094e1018bec8497080c5f541b7836e2c0a123c1b71601090e0db8afe848306dc57e423f836e2bea0e0c1c115e908f60e08af284770704578423983822bba11bc1c115d9073e0e78ad8846b073c56b4233839e2b52118c1cf15a508be0e78ad08403080453f422d840229f2114c20114f5089e1008a7883bb077453041eb83d6294210fc1eb149d07ee0fd8a4283af07ec52041cd946607340eb8a2484270734510420d923a08a2105c31b0615082629788f70c65081605a892284072f940008be683fb17cc2fa85f70bf2057c3878711127d07a60b0892683bf1fd43fb8158806724b413b803304fd076e287892e839f2b340c58ace83832ba457580ff81fe249a098cb05160e04c449341b795ee063c57c400b9506002c0ff8201156a06dc5388a7f151e002c55b8a95153d06de5538aa514ce258c534400b840608141008a8103fe29cc0fe8a6503d6295c0f481c1039e076c0ef81b70016364c6c889e68017002c4fa41b7836e280a0efc1df1419076e0ed8a1a839f073c51541c1838228ea0f4c1e9149108165418a9284072a5455141cd839a283c0c28a10839b0734509420194ea063453b41ff83ba07f453141dd83fe08040ee81d7039a28d451b8a2f1446289450f8a13020a2842100c1fb148907fe0f58a5283fb07f40fd81e9148d07f60f58a5483f728f40018a3e83d7292c0c48a4c83d307040ee8a388383073c0e08a28839f076c0e78a1883b7077c0ed8a0a83bf077c0f48d911b1e27920f4c00b13e5077e0db8a0083bb07040eb8a268383073c0e08a16839f076c0e78a0883b7076c0ee8d8f1b1a278a0eec00b13e1076e0db89fe83af07040e68a148383073c0e08a06839f073c0eb8d8d1b1627820ebc00b13dd073e0db89fc839b070450281cd039e36246c389dc839f002c4f541cd836e27e20e0c1c1039a362c6c489de839b002c4f641c193f606de48e89f6801724644f440098012267c00541b58012267400541a58012266c005419f8012266400541918012264c0054007801225ec0054005800a253c003418f800a2534003418d800a252c0034003800a252400340018002251c001418b8002251400141898002250c001418580022504001415f923e246c49d415d923a246449c41599236247c49b41559232247449a4143911a002a09cc7cf001504de346800682671a2400341278d0a001a090c591000d04462908006821f1464003410d89be001a085c4dd000d042626a8006820f12c40014105895e000a081c007094a0012080c0070946001207ac00309420002077c00309360002076c00309320002075c003092e0002070c4930011037e237800881bb11a400440db88ce002206cc3510011035e120800481ab08fc00240d3847a0012058c23b000902b611c8004815708dc00240a9846a001204cc2330009025e1188004812b08bc0024093840a0002048c2010011023e0888004811b043c002408b82160012044c1090009021e0838004810b0414002408382060012040c101000901c6070800080d7036c0004067812e0012032c0950009018e049800480c30244002405d811e001202dc08d00090166045800480af02240024055810e0012029c085000901460338000809f0194000404d80ba0012025c05b000900e602c80048067015c002402580aa0012011c053000900860288004803f013c002401d809a001200dc023000100660028021000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e0028017000d003600080150005) (q (ReplayFast.packedGroup 6 0x8bc0988b1a80d30624037818300d1075e24782f4839b073455581d7068a2b02117c1cd045e097455642f986820be21dec34107790e7e1cf83bc8907342c68d44819a12346a23dcd0b1a3111d66848d1888e733ac67e447199d633ea237ccb904ad11b664c8caa88d7325c6554469993232a2233cc971951119662a8c6888bf315c634445d98ae31aa22dc2431881080e5d9820288b32ed4101445597162e7a226cb89173d112e5c58ba08017002c5a743f980162d320e6c3f9039a2a221fcca85153508066b68200848f35ac100423d9ada35c211acd6b1ae107ae0f58b34842707ac599400b83d6002c59c41fb84262c720f5c3f9046a091c11e81fb03d62b921fcc21316410fb61098b1e840335bc10041a59ac2069217ccd5105f10ef66a782f88773352c1fc43419a4e0d021cfcd2506810a466918290864b34841484257998e095a129ccc504a506466618191064a333a0c8c19119b5090e601824284833004120423b97fa08ea11ccbf90471080e5e3820284632f1411842279782089a10fcbbd043d0e765bd839b96ca0e665aa8393967e08fe594823782622c5a117cabf03ad04c61a28131047e08dc56f8abd045d04c60988b08868b2aa412eca85152d058650f8160845b28740b0420184ba08041168d7a840308046c1425d84ba0d141168d78868b08046c04341868234ec1ce8d3086830d146a24291852234e41ce8d2e85230d146a1425784ae0c9466942578322337a129c253064a3342129c19119b9092e12583251999092e0c88cd88487090c12583991821092e1cf8c1e84870d0461642418482090c1cc8c0e84870e7c60e4241868230aa11dc23b04820e646064241873e306a11dc341185108e611c823b0732302a11dc39f183108e61a08c268407080c11c83ed17a908e61dc8be28463095c11883ed17a508c61dc8be0844f094c11383ed17a1089e1dc8bde843f092c10f83ed179d087e1dc8bdc8427084c12181fb15c608ea109c1311619075e0eb8241047208c457041d782622c2a0b0c22702c20e6c10f81d704260ef213ac57d125102763e3892e813724b44908035013a026c13a895d0559001e0038635052107be4558931115e08641c940e383160d6c07280e2826b06040f78489026a074a1b5c93107660daa168c7b90f8e0c42004c00905a10a9e46488cd119e0a9c49540bb924600e400f80ba8227063c1d980f302de039c08940b5816a02e2093c127125d0b061608930889317b449544478bd224aa222c5d91251110e2ee8928888317ac495443f8bce24aa000c0010cb110f60cf888e8877001434941b5836a124204fc09f124110e63ae892e886f1d9449742078002081a21ac6c712590e2e1c589308867062c0714431831201a2051c0a3124110be04d8920885b027449040a18142248213bc2771259009e0c2802682cf059c493442b84ea24b2214c39312610e261c48930871f0e3c498438d871a24c220ac19f0829058e0b1892682a30544492414b8296249202fc00300bd051e0a38924829b0534492414f829e2492213c18b0ae506be0d7892a836306c4495427d84fa24b213cc2791259109635f892c88471b0c49644218ec224ba20fc75b125d107644d89328837227c4994419912e24ca20bc8a11265104e44e89328823226449940b38166248a207c553124510360c484ec8817153449143bb8aaa248a1dbc54f124508ce004849484530edc1dd893c806f00dc49241fb846608a45618ac515762ae454a8921018a2a945558a99150607ea114c229152a2a6454181fa880707bc0e943fd99360d9464e4149829224921b0c92701e205bc0b542bf86c20552010c04d00420afa05bc0b71245012e025815c877b0ef451842f985f235621fcc2f91aad08a61148ab087370e6c52e416182c229aa1facb8d0bf62e3a055c92d04ee02ac13c43f384d60c7c18843ed979607745e443eb97362e745c68b8f170225e45bc43e798b21bf462d43e58bca24aa1f1c09b12410f8607e83a887b724ac0d881ad0752015c04740498092133449143bf8dde0a1c1d38681125d05a60b4892683ff229c452893e83ef13cc490831f013507c6495850d055507760f881f71256193449141c983b207220e7c50d0a9907062ce859f02b106de0c284bc80170efc1ed81b7038207ac57381cf00162a0c0ee8a8b152a2a72005ca9503fe2a7c559800b15950f6e0988b10877f2c54591423582622c3a0f5c235077e08a455981eb03fe2a821dfcac904522abc5528aa7158e2aec4b28ab8845307ac54a8a9c83f7073454341eb839a077454641cd84520efc1ed81eb03f60ef40e643db8736297a1dfc16114d90ef61de8923145a133451743bd945a012451743b997ae001c5ec439f9826001460a434198420d04610825118450d06496869d18450c96192892319920d04665432599920c94665439d873e0e744988d2b10fa34a21cfc92d124a34a41fb8d2a873b34a41b78d2a85f30be46aa83751aa50be617c8930845b35d40da8d76840335f40048d7e83ff0774548820102c207fc53841dd845a0e741cd81dc873b0584537439b94b2296c03a8920873324bc6028681180d06b60d6892a872f24c41aa808a872b03cc0b7816882cb249c0b9803b05250586533807f14d1020e4938161010605921c8c933115616ac44f43878bee17d413d43838dce) (ReplayFast.packedGroup 6 0x55204fc09f1241033e128869d125903261d680c9019e023a069c0d302b916464958b7707ea2e045cb422f92422a5411744d3864a15c42694395872a249a054c3a101520ea22c7c7270e560562114c0c1018608a413843eb973a0fac5bb8b808a37009c0aa44fb8a3613ec0af458d924a07640a540e981d224922c5c8ad045916266528d15196a341412985878ae233da18ac5330a62056216dc21705b5086e10d831512590b6e170895f05b508b62c38219045a24c22c3c32d05c102d632283e4807b00f405a407580ea248213ac92702ce255c0b44205840a015405940e981d209d44984583988a318463183e71862122a09bc31f05761302086c435021a04dc0af45298a5212e21fcc93308c624bc3948412830f0fe40c3892a8b03232c20c405b885e016c2164537891214da2bec8ab050608644984553829202240a545518182030c49e44db99fe11d41cf81a507da341468a832507720ca447a8550845f073411780c51549131e13584d4898b249c079816f02cd11be0c7815e83f7136c5938927124a2c5428981fb165e2d121f6c4c709890cce199846e8497154c199824a83230ccc0c8434189b60fb210fc437043d08ee21b823a82c3136c0b083411759090621b824088b710dc22d421389b6084a2bdc4db03f504c60b084db026107ae26d81ea85eb136c0b082f48727058426d8392847f136c0b0823e846f136c0b08236845f136c0b0822e839b136c0b081cc84bb136c0b0825d17050e7e263839e85f3131c17c43bd898e0ef2148c4c705210c96263832488e7154c23944718aa611c2129c33304a5095e1998cbb04ad15ce2a98ce68ae3154c6744025829200940a74129825204b40aa456f87d62d845b540a187ae347204fc0a112a2027a2b6c40101f207a2056c0ad02b915ae124824f02a915a649985bd119a10622b1c31f06251586244820a8543058426d8b27047d0a7e14f82a1127915763dc879a8ab7249c0f680fd02d115662d585b31256061c0f681d08aaf06941dc83290aa110fe21f89b507c9153e0e0886087f316b4494400b89b60fe42ab8b250aaa153c00545578426002a2aac5131625154e670827d19c5136e56d84db15b62b74074892489b724c413a8adc898f131c493416182c2248221bc4db086e24b2199c333124115466b982008a9f07ec0f5454d83e613aa0abc12d124a07640ab84ea8087048c02143ff824a0ffc1ec454b92420764014842e8a93232c3f488a288131024200886a818b2aec0628ab88a8f248c294852d02b1055e49281070052055c25a44bb897624aa021c043020d151647887df11450b3616682d5013d150e49987290a05041e0148026820b041c082840a8a0724cc46684e0897f24ac28184be8a8310041ec453f90fa0dbc498453d924e03f437786f1009210240f4453b842208941034539805a009a29bc1d9024a072a29ac4c9124e07cc49140d19256232c068452580fa01a226cc1ed09b1002646380088a4724bc466841f8a1a107a290c2fd1a29147e127824909e914766818d1082fb2cec0be8b3c8a372e343018b8e8a332c9c1a241b588a206d21a7c92b04f60e1c1a741cd952a0732116c8ab12510586116803702c1145e49281170a21145668688431a1d008e04f8023085d144e59d817716791446492815d094e00bc25a434b869624ba287c46309c1142e1d289810751141e5b18b6a8a0300a425a44fb971a181c5c74121888204841f240099112002227cc409124d13de12d825502a913d60c0818302a913ce37589c10dd913b626486ea89d7076408b81ca898b33fc17e84751a0a3454262443797e60c545fa43af84220552199ccbd066632fa1d6c3af0759043e21b810f083d13a6466850d03e2048422044e18826276c20e44498be61382068c92b0bea1122065cabb1572032c068815c89cf109c0ac44e389c6248a272c3fb1279138e0f980b289c317e449f44df9926329226ecca51969136e5f9821b17e9136609781c6808b0114254410b821604241db44d784f6057c33886f089ab0c7c18544d399ee341468a44d183e6143449144cf8cfe221c37844cd85d60572263cd33081234d2262c39f064a06941dc82350652091a1d6c3ad1279130e2fb815e89830c3c4c3830a897f17dc22044bd875a0fec1d444bb8bee14142204425863e0c3a086c425021a10d225cc509081911262c18448896f2204438886a896b24940a5896702a112ce1ad835902a909f63fc893284f309e44be827c8963057c13d86730de112be1ba8412895b20c4419815e86db0db41aa8931115610421b1c92706c60a4a1afc37508210afe1af82be895701cc18944a98052046401340f781ee10ca0a3c14712de0522253c16f02e60572252c92d04320fc413b445383da076408b81d286eb0dd422989308947149c20644a184be09840aa449f8fca1f9c0ac449d8b5624a2051c9210146257c216449b9242032c24cc073013d125e6788d0084973394660824a892b327c657449398f63242248cc7b1919123e62e8c70891730d46244239986a313a10fc21f0471121e5c98ba6890b2e4c5d6439d96ce2df21cdcb67170508fe11f8b56826304c4598439996322cc21c9c13116550d1658c8b2a86830bd41ce8b9485eb09741cd8b7e84bb09741cc8b6884bb08fc1c98b58847f08dc11f8b42846f04c411b8b2c8263))) (q (q (ReplayFast.packedGroup 6 0xf22c2c5850169032e55d8ab90c5a032a05ac92b0a1a02d2016c24f0059198608c811502a900b608c802c83c3078468641b18b4a18ca02bc1ad00ae06c232acb970909174e32a85d283cb3224647416182c2079232fc58503e1184633f86108cbb0c7c13584c089471ef4251435386a60e6a32dc4c3088d05360a78951029907ee0fd86228c9f24cc0ef864e8cb3161c1f6465784fa193a08fc92503b2047c01c46558c9a2e5a18dc31b0621034e492892d07e2076406980390ad519262338c930c91194e498842912ce0e320e9c1f303a503de08a80f68ca300d41f883210ad60a02327c93311e616e2326c3f516f118b600282de8c4f07e405944e3813a138a0a5c171029517561218d0483cf316462d85d503cd160e58a8925124e2c9c289862c892b189c24a85828c97313431c40cd819a0322021c25b0085192665283330b6a161c26d463d975e08c2069c92d006a09da026c04d01a518ee5a286228c7331843134637806a1632316c34506a507860f08d0e8c570d4c5b6454986a60e72222c39d043d0f166818c7d19e6323c2b943c3975607920f0c3c3078a05720a5c1e1029506de2938159099606da159c63508890a2e159828a8a1322b42a444a38f421a8c3cd448f8a12128a245c48b091d0426084815e84ef24b419082768b7324cc45685b88c230dcc30f460f88ce0cca304c5ab1251169e2d588cb0b4d0ee637689a10de1079e381815e83ab07540f381ca86530ee419444db8c22136a150c60915060a821f6c61107d9123e307848e82c32a0c3048160865f183c1974131950604c217aca830c120bd21c9ca83072508fe5418609047d08de5418236839b2a0c0e643538c120d4a12ec60915060972005c60900162d7c5ba41a58c220692194c6110651189e3078c728c4b18245ae46238c122d6a207c60f18e90d361a6840e8c3f1f1430ec4cb0dcd0df602484f285170df414582c486130cec18444c38bea130a219c0e5086500b601680268aaf18441de85568c3313d422946178c122a0c1c983530aaa08fa242c48503c900e649280350071185649988ab0b71052602481e88073249407283f10291007600e8039069110ae49683f10855184e24a8c448c23356c2a38d5c8c1f31b415d8c6e87d72e1c1f5460d926623cc3f4841a8c17047449340f781ca03da304cb51030e2d4a2b7c92b16f22e142b7460786420c2a302c03902b9134e65284d28c07161c68244878d4e1ab40ac421f890e087a0d9cb8d03662e3a2acc11703b21562300c92100e60cb404f45ff8622262418744d9891213622fec33b061917be19d83108bdb2a0c4918aa7018a08da000c1590b1e00022f5c4550e520c6c188422f950608ba2e9cb6d1702174a2f4c56d18a1134e2da84d28bcf1a8435281588bcb16742134335866a0c6418645e39262057410b808a8bc3248405f85da855b31641568c5a8b6f07945cb8baa88df31642378c5a81371ae44908925125a0cb401a82190aa6026a20bc4170831089e072838a80c30b6403082e081f703ec07141e583ca089a10fc1e5043d08c60f2823088b3079422c420383ca080a20bc9b7082d14fe498815501ca16da1fbc53f07ee24b22dbc9310966023c160440d80ea10342db89288bbf1fa4443886a8bbb07b40e340278082009a2edc921005e028a20ec933115a1c5c20e42a392661c7c15145d99246011c27145d7926623dc39484188b5b1f8c2d6450797360fac1fa85068bab31643848c5a8ba72e645b0839c886f10dc1a245a180f616822e6c585084d15262d585488b9324cc22a84188acb0dd420d43f787ee24922afc92703da04bc15741e5977207945db41eb83d62c9c59744e7893e139a16fc55f0aca057a04cc09501320b7a2e3c0d701620b7a133c92104ce0552103c221040d14ae493811b03d1149e293852b02b105d60ba817112791716244812f03a500ce496831b043200ca2d8cd151926341465285b50b0d16a60ec83438686072a191c323125915c60ee81ed088111ce340892e88ab1ccc497444b88aa112c5c68b8f170a2de44bc8b7688e3149c29581de886f2a9454181cc84af095c21b423b84ae11c2113c2270475084e1098b4883d707ac5a544378ae211ca121c57119f1090612084370486310a2c5c241187d15b61208c3c84a732dc1294547925e235c231892a83cb24940f289208a770c540e581f30a8d0ad60ec892484ab095415a853a8887110c494422d86ea08b2294c3750b1504ae095856c89d313a449544f187e22492251c5b109e2128a083c041020d13fe395852888df1c0c156870908dd13be2d484ef09fe1032004c7c30011035604b80d5074513f62d884fd09de128a13cc27912590e661a083988933126449044e189c224ca05bc92300f602da21fc43f1255170e46484168b8302743dc830e8b7f22b420945bb919a104a2dcc5b3082116d665a8252854b24cc3fb82a48b5f24cc38b88ad0b56140a2d6c579084d169e27089328b47061427a44438aea17d422140b9924602dc4ab80b886670ccc23841078232041a2d0c923016e256419e4573994206462b98cb1032105fe59d817f16790cae49180470655166e32286328b33326c1788c9c8b2f005c00a80cb1241137664984dd04a516561f3892c892b31644c58c5a8497125412545938d3214fc43542518cfe09ca091c11f0246) (ReplayFast.packedGroup 6 0x30ec11c831918fa124c2488ca10496064467a82431a0e120c1de8887099e094441786fb04f6012441c84ad02560d22027c925125a347424484a3030e071c68e812f080224941ca892d091203a42ba857912620b041d8804f10a6212c2b2838b0436036c492892d0c8a248c0b2815d031a01dc036827b086210d40dc817d0cf6053a06dc68301b6111a027c04f0c8a248c0b2815d031a01dc13d811109e5071e15586191241061e68e812f091217942138855009d04ae09f82c0821324b468e88f3038217942d680e90aea24c4160827b0aca0ed437886ef0716212c10d842308760422027c1c70d06013c223838709e60ee4088c6f10092138a06dc5cf083502ee22a87291a3a122426a892081071ca468e848908aa02ec041892081771354490408388aa1ca468e8489022227440c383cf07920f5c1e5892703e609cc024812b01060d2425082910e2e01bc68e872903e624a42d5848908aa109419f830f063e27440278347017602f413880990b8e036c47982b50395036e15887e90fbe0d9c49885e301b611440ba89248523074c49242738e2e31e468e84550e5204442b0892d04b20f9c6228c2f13a2061c55381cd068207ac005851916e2112c4938b610a0e116c232832f16d624a42d58b2709120c7c64485c1018a1a9465686ef057a09cc37a86f70df61be44298851111233fc27d8291124e097c0c284890c322492148c59116ee187c118874d0ada3274628846718ca103c6498ca50b6a095c6a38391126233bc17e858708ea341468a85570522147467981911942323c63e8639189a30e4242839d152a185a30fc9270986110430f863f03fe106a30fc1f30a6e24922afcd1d079e0f2442988510563106c1c883750bc5061e68e825907ae0f2c2b0892d0d4a122428684cb0f8a249c37781f30dea1bec4908425015e157c0f480ff125216ac32d4111830a03b468e84890e62274439789230a1a0ac4067825904be0f5c126861f125a132c3e28881111221544298851124e1bbc08286f50dee1bec0c38111038e24a427a84c30836110432181fe85631ca468e848908aa1354490411192461f140ee81ed022204841584611910e1842251c1dd03da0aaa1c6c211071905a638984a2803f05a400f81e8853b0a740b1c96f02c517be18f85ee88db11b449942e180c20134170446d8b7627542b441e5992a11b41998475073e069419483251a2a34142c385b503ca329a2d0c7730eee24fa173c2e712790226044815c8063248401880bf085909d60fc85a081e7249c253815d01e609d2346c0490dcd19ee490816f094e09c41f7c073013d03c60b780f102d1089e1138930866301bc04f408b92620f7c04541fd86620fba046c08d0e1607f2313c921065a016a28cc341124e2c9c59785188a0f2dac2b78b870a0d174e06786a303b50c8e3d6832286df0dbc0a741b786e606da12ec22f06822cbc31d8b6d04ba174c494414b82962492193c325064d0bd6495864509d1058617a81608c0b248c03e8626829b05344924337867e0cdc0ba439392462a9c06283928bbb30bc18c43278aae19ea0bec327124105e659d8b3d124e05f40bc4581926616f42c04553896a154c30245d7926623c4394837a893b24cc46485d6830f061c2ee849d12551a0e27a85dc892f0fc424b892c8bbf12cc1b343ef87de06d22aec47908fe24f224bc69906de0f7c2ef43ff87be0ffa1deccff19ea340c68b83bd046a0ca4148851d092e344a046c4490e1a07f2044c08f04460eaa043c6970ab90206043838d011202040b64087811a021c0b64127824e130a14ec1dd0d0509b607e892a836319140d841ad84da06b214dc223053a0a6a345c4a702d91a26286892a854724cc2d988f7054516fe49985b3115a19aa1ddc3bb13560eda2ddc9330b7a16ea1ecc12f09120f620bcc17902b902c649985b30b7d025605880950d0f03f41d3468588e60e9a28eccff05fa1472341c0ff03d1146628c86818aaa18ea33ec0f302d914661cc85190c45073e32281ce8b43248c05e85a08a1703cc1d9850a848f2d845b58247125119ee47989328cd7104c4ec8410816f248c05e80b68c9b2e5c118463782260572312cc8f0c49161649588d50b09179e47987f50fee179a2bbc56d0cd5139e2bf857709cd04164918645020917b601a8321085912c64908a950bd9122e008800f00261442222c3e71861108631b8924863331141f3848a861f0c6419b830e84032ddc222892a834b06941004357884227041ab44a391f214bc2514161890a19340b043518a5e0d42143c27b0962132414342539942094a33cc1250b5119d62c58c508ce7328c12942478736174a11ac235048d19be2c883c2820b248c28687c5020a06da0e9c1d9022e074a336c1cd068919ae628866998ca103a333c92305be130c26483b6888b24a45b083f50889125e67684968c4b32846828191048515162a8809e847308e41f3863888b323342a2424188b20902101c2030481116e22c845a847b080c22d41a5834a08f211ac1a50469103e2078c808427084c31241eb83d61892118cbb10461188e5a3862281370dbc04d46658ca624922d3c5a71265198e1aa811b07be15021afc27d06bd09561ac8254825704ac493420d88e60832316c02f017e05cc01d805e89a7324c269455d8f4215722f3c1c10bce219201ec923017e)) (q (ReplayFast.packedGroup 6 0x8629785330a6224a449980c712462484010893307be0d540ef892f03521ca41ba88ab06d2022a063c931093e22ac0d4892e80bf122402f408b9242248c200808b063e025202fc453124100860b9803b017e00bc010805e809f24cc3f4892f04fe013c49986290c6223242e480c71241013e31086291266122413f86311256160446585c9050e013c49140d182aa0afc219404f809e1584496892b1196248426a8425019e027449789290976034413d84ce850f09fc2b0892d126624ac46584890c521884490813709aa1094067809d125212fc0688887050d09fe3148531126614cc13f849d125d054e0b780e702a509d61ba841a84e71bec276425d924607740f686890815096e3f4888710c109463f488870a9d03d646480f5136e1062125c9330fbe0e4206ec93102ba023c06e423f81fe03f41f2423383f2011c0b6410d92620f7c1b54095924209c41f7815c8117005c07e809501520fe40868375011508a6496824d0065084e49280e702de0532105c11b0a8108160f58b150af508063a1821b05ae0bbc17340ad815a2482086c10d126505860b08928836f07040db41fd847e09720f1c72908b103863dc80e0839f03ac30841cb84ea248a078c0f1124d021e3898086838f17b449041b5839e248a0d4c93308362744208418d83c607f20c5c3bb1245011612d8044830f1c6424740a7814e326a07ac5c3126503be07780f5126623241ae417d8026003c0bc4171803200540bc4165924e045c2ad414f80b6129a0a4c93119de19620a3c4a7029904fe0a38924826724bc46a841e825f063c1fe410d88c60fe44ea8418820b19ac49940cd875625b41d340c783da02840ec85c504be098427a40bb891219e2033c0c70281014e12c85ee804b0844133401f9a3a1154394801f04b20284490401f924e007c495872908aa3474012805301422482029cd1d04be098427a84d8804b009438b84550e52274400f8929124a16cc479892b124e03f449680cd02e605c40f6805312563474493811b055e012420088f301fa019c1ba87df0835019e498856506aa114442887e912420c7c07082bd08e60e843438461075a023c17284aa80a7014c3ef88ab0835014e4958d1d124e046c15780490d32014c443867f0dce248418f80e080a7249c0b98d1d12620f7c0b783550bc624ac0b8805308c2115c05d892080a70d5420083a900ce014c189810508fa198c17b823280bb0c7418b817480a7017402981ae80cf019c02c81ae820b0c7418b83ac81770f7c18f807306260b940ba81e30175038604e85fe81bb085c32940cd9a3a249c08d84010ab5029e64e85990999028624484d4804b1ca468e824d08aa12243038920803f347424487291a3a007c49684550415007e492801f03b2248200fcd1d124a00944e88489024a249c00f81f3025e24a200fc7310e5e02840e08925004a21d400f80ed0d4a041200fc9230c8a1cc439781c111e6347422a872909121f7c304801f0eae1d44165810d0316248418f84d5019e1284436806f0ce21b7c04f82df076d02864938d1d124a049424483430396077401281f31246274400f87571a3a1ca43048121088212243ef875108aa248426a8137019e19c4494834f09860e4426488530dd500964908d1d124a007c3ab87510e521c5c4e88455063e02842ff80cd1a3a24c423983cb079e0f4c33f867101c234741e7893107be0dac1e981fd07960c7c19f8929014e34741e981fd063e0f7c1d88229004a03941c0837f02650096012849902b9029e16083a70756039407f81a9094210fc03781dd0ac6249c06e83370692029c04f40e19252248c30481fd063e347409f81490c8a050406380e1074203fc06485f0819b122418540c98bea199a063c0c9019a031c04741418bb605020a4c31f0a6e0d0c0ee84410242130c333800302831264047413f874e0eac07f81a9087e02d40ee853682670424250412f8fbe072c4798390809f1224027412b92460cec0238204821b1cc439784e70595036e0a0813f085d02ee23b81b4814334741ea80a109a902b618f806f0212027c16e80650159020e05e8498803f007c493407786aa122412c83fe809f0964184401f9252347405d824d125a096404182cb019e04bc200872f059e12244e88455009e03fc2bf807701b60e1c13d8571031a07a400f804912420c7c2e086e7124a34740978401072a157a06dcd1d080204bc05d80cf0e520964126892d009e03fc04182cb0afe01dc39782cf0912274422a80db0bee15c40f480490dde0274212892081b71ca468e80bb04b2033c244845502563474200812f0176033c12c824d125a013c07f8083059615fc03b818b09421cc40ef872f059e274402481e903e615c429a892309861f141dc8853109610e438b89d108aa1dd4099810d02fa159406d412b8dde027421289208223171c04c83a682130c7c03782d881b70b74037892080ef14342828753124609ec0f981490ddd013e59387291a3a02ec126892d04b20f9c6178c4501060b2c0c584a1079e0f24130825f019e04bc39881df0e5e0b3c2448cad0e2e31e44e88455124a2c54289857b04262cbc005863b16e2112c027874d0a1a14143a98c9d12462a9c6448b6103e60734283858308b6091c2328231065e15b42338c5118ca103c6498ca50b6a095c0848ba303961a0c10083c31a8e) (ReplayFast.packedGroup 6 0xf6e5528122841316cc104410389f2164a080c1010206079a1b6c00f00220ab2054c93308260db42a380a887b319a4222838e879f24cc2d983ce868f1a0411741218a92087c1a340238242008a1ebc92d006a0cb410c8287130610aa0acc58f02b10f5602484f902c5015e02b868a87a324cc464841c82b313bc0ac420586a608121e5c93306f61a6439883ca879f23cc04543cb926623cc3f480ef04a10eee5bc83ba846318ac11843c98686055206bc0d70ca50f0e49882bb057209ac02784b3044d0cf6030805e84530194189403384520cf4019430b926623cc1bd87e901de115439881c10616093419e40898a160222118cb7917020f0c11841e39156078a1c7cc39071d0eee31583ba878f0f0c32a4399823a046c12d438f871e0e621e1cb610a910c9e23a8669064d0cf6067888710c101ee491807b017a0cf21dfc27d0c160f4443043bd84fa0f1c1fb8384856f0fc41fb82b712590d5e1ab88a28323064467943279926162419343bb970208120d5c2190501069e49283df042502ce0d381ab01650ee610d8664876f24bc3e281328537101c023833b0535081e0aa826b040d0a76220829d088d0ab6156859485cb24b4126828685bb24cc397856880bb05d402e82e505b90e6633483990c26313201ec923067600f21dac4f9124e07e407e803b02c508be1178623164e0c3a0b1c163124d08165b089290b6e08141fa8b790a910eae20284e4874f171c04c83a2832306440928ca087431ed43cf879a868315242aa834081d703ac243861c873b0e1c2b7439b970219320e6c1cd0c462c9c336412d86fe0e1c22582d7025904c61c081308733319c20741a18b1606821c7c58b18a50e362b681a0871715b46294231973208c2102cb990785002e102800a83d707ac5b7438783d62dc21bfc1eb00150a86150839a86830a841ce425f85422db2117c22f073107f61178340839b07341cc4161822e097a091c1fd02c103ee09180fa8003121c00043198e3e0c6217bc2f71245020e041892086e71ca409b425d83e60972071c11501c50d361a689228533105c499424789f20a620e7c0ed039d080e102822f0a320dcc2c1837f0482091c118412d8c7a080a015c8f10d46218a013c02b025a093c0134381839a0d021bfcb7116da0faa16bc92b16ee0fd416b437380162dc4225415387e2054a1b4c2cb0ad10d764918aa7018a04c21abc717125d0d16127834481c703e407143478bba24b219bcc45189a0cda1a2c31f049200d4133414999de11a419984dd02910d0e491833b06850a7649381dd01fe0a721a1c923008e181203cc38d126101b603680790572060c21843318662248215fc5a50c6a0afa19fc9250a26249a19bc4950c710c7617482e302e90c66478850881f713d407d8154862f033c3c68310816324cc38b80b082c7058c0f441ad8a8e23340d642d396c2141a15ec37504ea0b4c270429980920a6415e412f825e029a158c2b11935033611183b10199068622e845f0c2631420cec19d034202ca187c22f06890c2634c84d685ef011c19d80b285df2cbc31d42e789ee17ba055c06f0861012e21680ab0095016e216805b0aa50b6649989290b561fa414842b598fa1de415a42d7970a2e6a167cc4507ce192a15fc63f0c650ad62378638841318d4104416d807e05cc0b640f581ea24ca090c92b0c8a1434090416196c20582045c08b12650ac62d08c9c855f0dcc12d41ff83fe06a2155c7f703be0b2c25c429186ea06a2143c92d065a00d4252427f889e0bb416b42098c82082213cc92b01fa0f6a12fc15d094e00bc2c6425986d6017c0dac0170129018e49187c50369015602a8063035d08fe2de859a8097016c02582788003056433b800081cb24c4072835b071d022e3ef808a837b248405e86008283249408b8420826b0d5c497412587fa000c05340d18912100c09a81830942131a045c8ab0351008e25d84d680430084495892f00460344045835507be04943188021125624bc011846c824b0dac3188021125624bc011804f00be005c499856908e2248c057892081a318c4499856908e2248c49081d90bc102be18f809480bf0dac06e404f86ea16ea011c02304fe022c15d892103b20c7c039849900ca158a011c92f0116122433180cf07be04941aa8021125618a43108631009e14bc2868921049a096412f82610576076418f8425125a0a4449480e1047e11042fd811300be06f449980d108e201bc01182b080bf24ac2868121069e110411f835508020a1c02f8049015e19c41df80c90281013e55381cd124607cc644892f04fe31e4045804f0912198c06783df06aa008449586290c4218c43c9824d04b232b44968c2f052224a45b084bb1266351c1258cef06d60aac00f83e7188a2ddc1a081eb001624ac1fa844d16de2e145cd845b08ca0cbc3a68c9d08ce0ccc1f685870b6a3294649840f18ca31442b682310b2214645b542ab850e0484024803b04f60ac442884f2852327444994287880208fc295427f925e24a4010892b0b5d057e1308106818f09341ec408b92620084495892f1266233404588ab1251022e314863112661f7c20d405f8bee0e1c377804909920d240af8005094d008602786290c6204940f6805f038606040c189331252008425086631262022c3ef86148117060c0c084a11266070c22a84d51241)))) (q (q (q (ReplayFast.packedGroup 6 0x840048295126623cc2d98d47005a24ba055c27d09660a4415c8108805b31e468e8c450a262de407e893105fa33fc553838106fe248c0628cad19de2a54057835d068e0e1c1ce844b004624b461783e7005a116c23282310c560cbc1ec8b8103ca31f41678c39191201640d9865516c20d02016cb270725008e49880af011e08641f8802d01ca09ac011802d126202bc04783f104320394135831f037a0dac228844f012a01fc03783310222030406183aa80f702dc03d809d0d19020615c852480ff15ac1034059814e0ab2013c3a904f2023c0dc80828043248c00482951262249407b811703b20084491826b020e010418082fb033a074a010c02102be0342010c2951262002449280f71246149402c8009052a24c449985b311e624bc46685af004224941fa8d47162a248c29281d9022e24c407b81f9152a1784175807f03b2045c18f8219004e00d41f8856b0966081c02d407f98f20f9c6228aa707020dfc1ae8347070e112c49180c504be0fac617845b08ca0cbc68e893105fa32b46778b61054219341ec84690666136c2c385b5194a32246494059925a15ac143403383b2045c10b82110cf6140407d4021924600f41a181cb0676011c059808904fa0d6c2e482e6801324cc47985b3125e24ac46680090c8a143422080210c1a1fa41bd80ef0b0a172c39881c1053d0086497892b001224cc46685b30a1a191422080211266233447985b30576172401985bb08e2167c2e5823e804317ec05a80ff0b5e0c7c47982951262008426081bf038a070c492804384aa101c18f8933008a044c0b680e302aa01bc055856300b2057410b8111050609f40d440339266233447985b3057617242dd84710ba20aaa011c27d09660a440844021852a24c4019892f125624cc00487c5119a16cc2868645088223cc34c80230086214442a81a90b9606c40108924808724bc499800903fa24ac46685b30c8a2c9c5978347070e0b5c1fa8b7706fe113428684410bf60bd42d78c791a8e32b414a8931124a2c542898113061e0494644834a806724b4492811f03b20d141434009925e24ac18f8933119a23cc2d9892300661fa41bd80ef0b921cc40e080090676014c18b825a8067248c497892b1266233447985b3052a24c4021892d043200cc203833b008e095418d82450bd60ae42e4829b009e09f40f9832b04e204a40404033991201fa004c92f12661fa42d988f301de0dec39881c1119a172430688a5114e16bc18f8295001200cc1e580c7124a008415f40c7926623cc162869907960384267403392661fa447980ef06f61cc40e088cd0b9224c416c892d0616086427880610066023c2148389079a03a42e682ae80ff010c4968295126205245538295126224bc49585af008624b4491802716c2080c61880c51266351c656807f050e00d40ec8249018d01fe1c081eb05ae24ac1fa8b7711e624bc58981cd16d62e04193807f0caa2a5411b414986aa10041ee40c792620fc405782690bc214fa03fcd1d18f20e341978c4512620bf467f8cef04ee0f9461c81e5193632742cc8c4d0569010e67f892b07ea2ddc553838106fe113449180c5125e16bc63c8933119a23cc2d98d47195a0a5467789311912031c203833b008e17640f9832b00fe04ac05f89250a26010c03b829d029234742fd8c2f152a044c1ae8347014e0e1c16b845b162a12c412f8b81064e0e341978467066607841c58c390caa2d842a44149926208641f883c30635031e644892b07ea2ddc553838106fe1134491892f0b5e31e46a38933195a0a5449880c7091207140dd81bf124a144c58a848b039a0bac1c382d709620d2a063cc89162a12c4497892b0b5e248c0f98925022e076414a893109160bac5538381162a07341c382d30a2624cc1f38c4507ea2ddc1bf844d063e31e44798d47195a18ac5c0832704821194197830906aa10041ef80c707b2052400f804f04b10d2e49583f516ee18ac5c0832704820f9432a8b610a910bae34c8c9b193a1664053812f05d605bc37d80f3069213e41be43099a8e24cc1f2865516c21522178cd4712660f943378b6116d50a36415882d0695082e18f8255051902262038088828f0f7c250820a81af085c0a34085810a044a05ec0d705b502e649180bd00e602e402c8562826b01cc09a82f10ac509ce3e2869904e6037402f818f07ee164c18484fd0bcd0de623983a4804709cc0114295925e0f3a098c1310c75052e01a814a851b0cc40aa4263852a0a34188414b87e2084c0a5826283570fc40d5418b924614340c5429f8a4e06c2149c92d185e0de20a7c145029d0a0613984d684ff24cc46680b084c70cb410c828104c60a7c039827e82cf059c14980ff03ba10fa1f7c165069213e402488610dce19dc0e040f783020d6c07b439b99120ab20ffc699096e07fa004c64700110c6e122831a864f24ac5bb83f507350986244866304c21862156ccef08b60e342f4832f0c1e07866778931055a078419343dd87ba031a02ac05509310f66617892d188a0f9c2bb4227895e089a1bccc39059d051e1bc8377028d08de11b8340815f005c00a800f015e248200ec01d0bb5083e124820e837b24c41f881bd00bd09de622867507b1083e01a83f1041e09da1f6c0cf0d320a1a1f2c93105fa33bc6228d1d034219d41ec832f0c91054e0ec803502a5) (ReplayFast.packedGroup 6 0xbca012c1f902e600ec1da83bf02d5008e18e82da802b008c49180150676248c05f832a802b0c7c01189330b660014497872911ee248c4928295126200540448547095e00940194015802a06d2019c047080e037400c81f301fd0096498825912ce04ec09e808307c6023c03780790cc1008e49982951262249401183df021a013c007801300a5008e4918925020600144978933124623dc18f85b3124a0a54012896b004624bc14a8005124a16cc3dc8729063e23dc3558025080a0fec27c8931015e023c49680f3125a24940ec8117052a24c400288f7125e1aac057808f063e096406e865307ee259c01e8593031e05bc10d85e702a216742cf862f0fea062401b8033084603bc495404f800a248c47b892f0e52249414a831f0b66043449883df080224bc12c809506ea013c1368062820702fc0ec85da81e70dd4228844f052212bc2a887f50fee151c46388bf013e0c541b380750f3611cc3d286f1058a0a2c159402591ee1ca405780f30e5223dc08a8119126202bc0478103126202bc04782590ca604ec09e802481e724c4047810301ba00640794103809e12bc495854707c103fe253867d02b903be0ac827a81db0ee421140eb8cfe0eda06cc0d9034903a60e685550261031624080c48183137c06040e189a601a206cc2f905fa02d2056cc7d00d2323c19285731a2a33cc05640d1988a1194222838c80432a5401040cd985e24b42838b6b0c7a0f640488081066631f423a82cf00da30e40d2820500d205f40b88325014e16c2040c091191e0ccc04080c188ea16d40368603034a345406040c788ea180c062c06d1a2a08d4060c32500d102de1218d06816b161c23d40ad8b0e341a054cc95194d0246649846a8103324c653407f86fe1132005c00b089901ee1bf844a80db351c1cf40699a8e0ca2031c1050151018624682bc80b30d8c0b34057868a2482029c1611249013608b8152807f16ac0f1403d87be0ada017c0ed01d50086117825e803b018403683ae80132494122814a800b0014004892f126616cc479837b0e621fa40778295126224941f6800d04a1001614a8931000a008401f8407001203f418f825503da00740f4402d924a0114017802d03b2122a016c31f022a07641334021800a101c0108009126623cc14a8931125e07b4016827f01621c5c2dc8657030e151c15381df04f208942d1402d801207b44978005080e03f449988f30b660a54498831f04aa0074492804501ee03ec30c84f5041609ac034806d00de11fc23c80430ac6023c06f8091032e066406c81750aba0e8c1d3805707d20a1420a401d8252071415c84c0800b0a54498892503b2001400780110026145a002c00900420014499892f0e2e23cc15285b9052a24c432b80b10a8e1fd40c381b7006e07b449281d904fe03f408b84b502de005e18f805501ba0b542174005924a001400481ed022e076400e4005805a249414a8931063e31e44978021001224cc47985b31a8e07b408b81d9001a3474002827d08e22c540fe837f045e0e1c225892d07ce30bc2898c4512620bf467f8cad19de2c9c187862b07d6116c232832f002e144c49787c519fe32b449883f50c8a1434029808f007a03f40898361072a066c1bc8246807b2d8464483530c9a016200bcb7904622e041ec81e518fa0b3c61c803d002e144c0d983c6802f029c64482ac800b07f41bf8931126623cc4968b15045e0e1c225829103b2045c0f683e7185e0fb418f8c790a261f1462282fd19fe351c6568cef1a3a2c9c187862b07d6116c232832f002e01341f6893311e60a440ec811703da0c7c3e280fd119a15a416e85c90e6207041f78861077a05bc27c83d5015a058c2598185005201042a5836900b610b40c5806300ea001416f861b0885013611883d903ca31f41678c39007a013410981030729005e49683e7188a07f41bf822f070e112c617851312662c9c187862b07d6116c232832f1a3a045c0f6893105fa33fc4798d4719de005c499811703da03f4479856905ba1cc40e083ef070a21840b783f707aa037412c849b0315005e11883d903ca31f41678c3900f60fdc20480f102ca037400b814e80f72a541b582590bc62a942cb812280a702bc24d834c801b03dc1aa800c809b31e465680a7073500f654a8597015e0f6a006c48904c200340a3402d801200844928295126208641f88035063e03f449988f30b6624bc07b811703b2163402d862704ca084c1348345076219440268097005a09f423882ab030a01fa016c9330b660a54498892f035200b429483590b92146c2a3815b074500b649985b3035213c40f74021926623cc2d9892f1246008446487e906f603bc2e48731063e0704016833b00a60c5c4438860805b24bc49980210fd216cc47980ef06f61cc418f88c90b920a5449882910012248c0fc88870cfe249424b83ed04a201ec1cc82e501c2133c0d386fd0c5a057410b83968043002449181f9052a24c407e8925004200f41a181cb080e0bdc022808f09660ea406681970c6d008614a8931004224940098011001e009e0ec85168043248c492802102be046c00481d901a100864978295001224cc479802d01621c5c32b8547124a008449181d9126203f425e81f9063e02bc0408027011e00cc202865308a2113c2a882cc816724c40de8451089e0b542a2402d924a)) (q (ReplayFast.packedGroup 6 0x34463c832f126624ac2d5892f1912022c466850d09d224c425f844100a217ec089812509be014a012c001174624942a68aa507022c540e6838705ae18f4009824d0049006e00089250a9a248c49985ab03b2045c466850d0092150c00d85710fea1fdc2e8853b0555014e2338933125616ac0458cef0476233417885b510a200c400f82988067015c03380e4804b24cc1018925006a000427581dd0a9a248c49585ab03b22e8c4978c890b5e022c46684e918f224c402681250196012c1788cad0066006c01281de80972a9454a80e8802724cc49585ab00022494246854d124613ac0ee8013125624bc32f892f01d6073c165403199fe24c467782fd018d004e67f8001124a24cc24688f109d607742a68aa50702248c65688e111d2033c622892b0b56144c5d1892f191216bc466850d097613a463c857103ce17cc58a81cd070e04b416b84650c7a0cbc009892b125e16bc63c8001124a24cc246854d124616ac47884eb03ba13a446684bb03ce31145d18aa507022c540e6812d08ca0cbc1c382d70c7a14342b885f90be61f146448117039232b447088e9019e076401a824d16c22dac3378277012200c4137813f00d6015a018cc311872313431c8c7d191e02a42da8257006234741c081cd070e0b5c31e892b0b5e31e467f8881164e0ac433685730096175467682fd018900c61c186710192071a009c92d07b2014404888531102347459382b10cda0bc426f862b002616d43378ced04ae0a4c17e8c7d006101463e28280809f22b42d588cb06ad012e49583f516ee2dac337827709be16d4301848100da0cfc11a854900d2087c1928c3b066e0f1468b40058cde119c1c78004809324cc4668032808731f4647857319e602dc290832500d20362019c033126500b66228c89005a24ba00ac92b07ea2ddc5b5866f052631f464780a9047611d403681a500d20c9468a860304a619cc64d8491002a0482001c3fd0006010664d8599058e0dc201dc30d0bfa0cd404e83391246148c1d68684806723c4394829880631894062402f92661ca447887e901e900b661c8277189a0244040833318fa11d431c806d06da04040d2812f01c1004e644892f05ae18f41ec80910666137c2da860309020cfc036862b046a19bc0348293064a31f46478012802b2cec59e817f02f205ec00a402b863a12d2013c1270ae100960fb84fe80371f1429684cb04b9005617182e91279004e67f8d151a2e343468785151a060f040c8400586660302000c001000a24bc0098169125a0a544988925041e00d41f880150642061c38981d9009a193c0c2804b060e186200ac001125e24ac2d740139246004c057892480270004497800511f21c4c49182a312661fd415283150f721aac043879b125a0c8c492801303b200c2009c00511f2000449782a312661fd438982a5062a021c49689250b5e248c35587b90f360c8c14a893104fa02c42a385bf125603f425e808f07521014059400f81ae2492000c92f000a000449985b30bad003620384c4800f24c410b80bc800324940028295126224bc00a852f001a09f41aa899506b60d6449988f90e5216cc20882990066229c2a380fd0002101c1eb83a30d460e84111831f008a004c016815d094e02ac0738377029a04741df8209004e00aa000c92f002a0014297829512620034499835511f21ca4019827d053216cc1ad87bd124a0c7c3558351004a003c104811703b207b401e859d0b3e001c27c84090b26026c35d821300a614f400082170eb210342a580aa800f0a544988925000a00540068355063e0d6c49986ab0a5e24bc47c85b3004a09f4007803d0e5200cc0f6864103b2045c07e82990a8e26543de83a302ca07a42398177094e14f400382170ace02ac00d80a2804f050c1614025925a0a1c10c824f0155003e35589330e520a6446383a103fd0036492829512620034002892f11f224cc2d9831f04aa011400780fd005a045c0f680f701f613d401e826b00de10c402181970111004e1358024801f001447c8015125e24cc394852f006500360078295126224940068015000a24cc47b892f0e5214bc019400f924a0a54498802f001e00440098026805f24bc00a80050a5e24cc47b8729006603f435587bd063e16cc49282951262045c0ec81ed01ee00f4047803b06ea0a441fc83a906ce13e423986e7005e012415581df069201d40fb80db028a0b0201dc93100be0fc401d892c807b01cc012854b04d500ee497803b01fa24c406e808f02260e540ca83a8807713e413940338b6624ac46686450a1a15a42dd84410fea1fdc2e885cb053e167c155402580e608a404f4015924a001414a8931125e248c00a827d132a0d6c1ac893311e61ca42b482991256151c07e8025080e072c1d18223094e08cc08c83c8804b0014497801512661ca413e88f30ad224ac07e8923124a1aac012801504fa0a5449880050d5624bc499872911e615a449580fd124607e42d98925015e00cc27c840508120efc1fb821302ba085c499872906be02ac02084a902d60c1c181818d004500ce4928923052a24c400a893311e6001449787290f721aac057827d063e15a449580fd03f20a642a385b308220d644ca83a302c611cc02480410dde12cc037807d035a014404f857d013206bc18980c3125a057406f86fb031e08341b2822b03ae) (ReplayFast.packedGroup 6 0x144c5d1840705fa01dc68e8007001624940008003125e00bc49583d7008a0c7c49988cb0b56076408b848d11d223842a6837309d6075432e818d1246169c0ee81f506b614341ba88ab03e21104414828d105a208c2fd808d0266044c04e8139061a174c2248245033e21c421e8177096a122c01b80dd084601cc100400784960a642e4856519de0dcc23c847f162a00242bd8c2f00fe08f40038599001a01cc2868563164e07ec1768b61070e2dac02e82d70cde016431e81a118720e3c023832f0122137c55283330b6a19b405a854900da087c0d282390159001e08b81d909160114499892b0b56001c00280dc800724ac00185af125d003649181f30255001e203892b022e004400c81130bf6001c02389230a1a15c41ca40079256045c07f84d10539001600780aa800724cc4958005000624c401f892e800724bc4958933119a000c2d580050e5212bc024827d0f72150c045800b124a1aac0ec8117003611e423f830505fe001c2458009001a0f5c203818f02de039c1d98085096a0dbc10e8473006e108c087827a801b057409a850d017100160018933125616ac013800b124a000403b8d1d05fa24ac0018045002630bc18f8cad18f2101c67f89330b560fd45bb81d9022e2e8c4978c8901162334677801f162a122c2bd801500fe0b5c11e863d071a0cbc006827d004a001422a8263062217bc042829712462a94053850d08ce0a7419985f508ea032c03681a500d20c9468a86030b6a137c1c780210cdd001663c8001174624ac1fa8b77162a15ec03f823d002a0b5c31e838d065e045c0ec848b19de24cc46680771a3a0bf40228cad19fe16ac257802d04d6038c0358b6100822dac002402d863e101c13185ef000e021449185110a1a04d2006c01f125624cc49788cd063e000c00585ab0b92003414b8310804f24c4045892e803f002c147800d926624ac2d58003125e022c6778c890016249400080771a3a0bf40228013185e32b463c8cff03b2045c5d18b15091615ec0fd800d070e04b405382d70c7a0e341978467066611d403681a500d20c9468a86030b6a137c1c780530cdd004e18f89330b5600d4122892f0116233449883f1043206ac055828907e617ac113400398f2002c2038933125616ac1fa8b770002249408b8ba3091a23c42a68cad12462a9418f84eb039201141c0813703aa197426081dd00fe01c407c806b16c224bc64481eb119a140c28684e905ae0dd445585710c7a24c467785fb0482063403b8003022600ec68e80cb048a30bc1c6832f08ce0ccc01885b509be0e3c337804b16d5002e495800b0b5e24ba005c92b0016004c01389330fd2249400f802d005e24ba016c9331256232c1c88931092e33bc2d585c903b2045c65680a11a3a122c1098c89014e010a013c9330fd2009c4568319009e169c24684550c0d009e49280351266232c3f485ab065a007c20d83910b920dd4116857d12620b2424b804d03560b840a0401f924a24cc000848d11e2153426a892f1246115407540139256004c2d7892e802724ac499801f002624c401f892e802b15ec5b081ea802724ac00f8001124a045c0ec848b125e009c0058287004a322417e8c79162a33fc5d180130036347423c847f16c20f9c622857b025a1194197838705ae18f41ec8091126624ac2d588f1011633bc5b5866f052631f464780a9047611d403681a500d20c9468a860304a6166400a8b27061d009e49988f10e520c7c46685ab095e012413e808b124a0fc410c833d060a006a00fc00b126624ac2d5801f126222ac013808b125d009e499848d09aa24bc22a8502803f24cc49585ab003e24bc0458cef18f22494005828707ce31141fa8b77162a15ec03f80011746009c617823d08ca0cbc0098d1d05fa32b467f8025070e0b5c31e802d0cde2d845b5402780022e8c58a857b16c207ac16b863d18f22494005828707ce3114499820308ca0cbc49585ab003e015c6778117009a004c68e81d909160bf46568cff1912029c233833308ea01b40d28069064a345430185b509be09dc337822f16d5007e492800b050e0fb418f8001126624ac2d581d9022e12342a684eb031a13540ed8157125e248c0ee81f508aa0ae404e84c7119a143427484bf069e140c2598039004e01441ba88ab0216212403380ec80372494000801b09d5004e244866280172494499800b002624ac3f488cb072224c424b85ab083633bc02785c90532076408b80330916084c4978c89005e007c0538cad008731e449683e7188a30bc0008ba312560fd45bb8b150af601fc11e8465065e119c19981fb070e0b5c31e83d909be16d4029866f0526010a029c1fb16c22daa019c31f0afa01bc08f856a801724ac00585af125d002e0098933125616ac0058931011624ba012cb15045d002e019800b125624cc00985ab011624ba005ccef004a0c1c656800118f224b41f38c45185e2e8c49583f516ee0f4c593800b047a119419782fd1a3a33fc00989250a2607f4177838705ae18f4016866f16c22daa019c92503b2009423c847f1256004c029803280af022c497403384320fc4196803280a724cc2d5808b125d009649580250b5e24ba012c001124a13ac4958025003624ba012cc7900022e8c492854d154a0e0458a81cd070e0b5c31e812d09d607744918013019e32b4012892d07b2))) (q (q (ReplayFast.packedGroup 4 0x2d8458a857b03d601ec0ec848b12661564003892f011633bc6448c4505fa33fc05d8d1d0b5211fc23c81ed03a22e8c0058c2f047a1194197801304fa0094283863d07b202440068001124a045c0ec848b011e24cc2ac80070116000c07e81ed03a2060c2d481a3032623341d281130a220374110800900c1003634c8513164e003464d8c9d014e0bac3bc818f01e2003c491401398f20f9c6228003124a000408b8b61162a15ec0f5807b174607b40ec81d10b5211e423f800b185e08f4232832f0d320004492800303da076408b81d10b5211e423f800b18f22d8458a857b03d624cc2ac8007125e022c6778c8905fa33fc0c080bb1a3a2e8c59381fb000a0c141358301195a041c21b80cc802307642b1801d00ca00a4052400f89f20142006c4df047611d403681a500d20c9468a860304a6323c1878c7d07760a4a004c18501f50016148811703b2122c00483f70426017c288800505b600a4015400b822e0764245808f063e03f40c180350a3e013425a81ab0a22025c154817508ae03542ef815b0a71002608b84090522156c01184a6800f000400181ed124a123427540038006002c499892b0b5624bc00389311156022c2d3848d06e5001e0058925125624bc2d783d7000600bc0008cad18f2322449988cb0fd216ac1fa8b77022e) (ReplayFast.packedGroup 3 0x24942ac892f07a2000c0008117000e0fb404585a91192172423f847900090026000800303da24940ec811703a20024022825509e90026000800303da24940ec811703a2060c004892d01a600d419083f1042a016a004c92f000603f40f6892503b224cc2ac831f001222b42d787170a1e0154499892f00121c5c4928559115a001c0d4827d0006143c2d7831f0002045c0ec848b011603f40f681d10302023c1d483a5001600a427a822101260574006826b05a10036239824706c1002e492811703b2122c00180fd03da12d40b7801680130c7c00189250002045c0f681d903a2060401e8c7907ce000c4928001022e)) (q (ReplayFast.packedGroup 1 0x1c4928559035224ba000c93300121fa4000800303da24940ec811703a206042ac8007125e23241e885c904ea0c7c00280730021001649980090fd2) (ReplayFast.packedGroup 0 0x24a449089271266000449887df1156)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000000050001000000000040080086000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000000050001000000000040080086000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000000050001000000000040080086000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 86, 91, 103, 114, 156, 172, 174, 207, 235] 0x80000008000000050001000000000040080086000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1121cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x181efc2a8)) (leaf 0x1722d454839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x10d1e3)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba1542681d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2b44680d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1111a7) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631461883)) (.fork (leaf 0xee1a433863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x104177) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x5702e)) (.fork (leaf 0x1822c4578ad) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17a2b45588d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c48821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x103133) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1887092ac)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc29833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1101c7)) (.fork (leaf 0x1d21e434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10413f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4d88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x79072)) (.fork (leaf 0x1622bc48831) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ca19431845) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x15a29416825)) (.fork (leaf 0x1722d459895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21742d84d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a23346584d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1857032aa)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc29833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742681d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f18d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3746684d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c23827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x6704e)) (.fork (leaf 0x1622bc54831) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1b432863) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e1a1) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043c841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x18bf102ae)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619c31843) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1101ef)) (.fork (leaf 0x1c22844f899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762d459833) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e6f52a6)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f85d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a433865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda1a432825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10d1fb)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x17a2d452895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba344668cb)) (.fork (leaf 0x1da1b43284d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1558fa)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea394718c5)) (.fork (leaf 0x14224446889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111c5)) (.fork (leaf 0xf21a433829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x18620c21803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1171a7) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433827) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10a177) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b9)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1b432863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x16a25449815) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023045e8b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15787e)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc5588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1181c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021f43a86d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1538f6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea1b434865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623445883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x10716d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda19422825) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc778df)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15687c)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd619431843) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x112a23)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1528f4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10d19b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x6b056)) (.fork (leaf 0x1822c457831) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1101e9)) (.fork (leaf 0x114195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629c51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f636c6989b)) (.fork (leaf 0x20220438841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742a81d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18ff1862e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2cc51833) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1548f8)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842c821) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac71863)) (.fork (leaf 0x12223c46889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0xd219c32829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456831) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110a1f)) (.fork (leaf 0x1de2c45788f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219422825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15587a)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c32863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12781e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10f1c5)) (.fork (leaf 0x1d21c434867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456831) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846e8d9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1161a7) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x106a0b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5a034)) (.fork (leaf 0x1622bc56891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431845) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043f879) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x10a133) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x118a2f)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7c881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x188f0a2ac)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1151c7)) (.fork (leaf 0x1d61b435863) (leaf 0x120810))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xda1341680d)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x153876)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437831) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c457831) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10e1bd)) (.fork (leaf 0x1ca19431825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d459895) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ca1d436865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15e29c4782f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x185703604)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea39462865)) (.fork (leaf 0x16228448889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1101f7)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x152874)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11718d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x10716f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xced96242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4748b1)) (.fork (leaf 0x14e29451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b634c6585b)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x87)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18c7112ae)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c49883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1121ef)) (.fork (leaf 0x14227c4c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842f821) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x11018f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c434831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c32849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ea1b)) (.fork (leaf 0x17e2c45782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xc21742d855) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x184f022aa)) (leaf 0x1f22e45a839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61d439863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1181c5)) (.fork (leaf 0x1d21e434867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12222408809)) (.fork (leaf 0x1131b1) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1776e72a2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x10e18d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15229c52889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0xee1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b875) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x6604c)) (.fork (leaf 0x1622bc56831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2bb)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4768d1)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ba1742d84d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023045e8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d638c6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1578fe)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec578ab) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10e1d9)) (.fork (leaf 0x1021f43685d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x105159) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17def42a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1622bc5382f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2cc52895) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc778bf)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1568fc)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619431823) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x10d1c7)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10c16f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x72064)) (.fork (leaf 0x1e22c457891) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45683d)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1111e9)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f636c6985b)) (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xda19416825)) (.fork (leaf 0x1722d4598a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x5602c)) (.fork (leaf 0x1622bc568a9) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2b3)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469893)) (.fork (leaf 0xe618c29833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1816fb2a8)) (leaf 0x1822e45a839)) (.fork (leaf 0x10218428821) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1d439833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfa1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x127c03084bb057111b65cf861f0f461dba11bc9a3046e26a2235c7b50f7610ea233c2c10df61d24379427984f2301c1394465839e2e82231cb47174910ee4d8843a889f28044fd8bbc889b10541fd843f872a0e5c15a4417882e262c21dc9b5057510e62cb8828886f19a45ce80eb085b041408382b888472cd42b7441f929e254c15b403b807610545ce44179756261c11f898a88272e74210840f80fa038a204c71717490dd61c9839105690dbe1b783750571101e82e906c86870d0c74c43f386863a5a1f8c3431d290fa61a18e9287cf0d0c74842fb85f636921e8c2fb1b450f3e17d8da087970bec6cf43c985f63672181c3031b2d0f1e1818d94878b0c0c6c943b9860636421dac3031b1d0c261848d78875b0c246bb43ab861235d21d3c3091ae50e8e1848d70873f0cec68c439d8676345a1cdc33b1a290e0e19d8d1286ff0c3467b43338666339a1acc33319c90cd619a8cd8867b0cd466b430799920cf41838cba86af0cf465b435597361c7a1a8cb970e19020e5ca808280a32e64028403b8cd22e7401d80e2869b1e7c380876c868b1b7436f8bbc8097012c02380490d9222245d043439d1a000c74743419af61c246be433f906220cc41a88370576250c4a38bbc866f072c5d0433180fa01da18cc68117590c266b682c11add0c0e6c58d8d028f051c38c8ba4828f051c5d043019af62fc46be42ff9b4e36a40b9c17302fe2e7c3a28ba085f736641638d9a81df03bc6a142f985f2354c6a182ff05f20ce419d8d5305f6342468c8d2b05f235546998d3c85ff34745f48d1e85f7350c67f8bdf1a010be619f83010676346c19c8d0d066e33f41998ced06620bfc181830906320bec17c906b20d231f217cc2f919150bee17d8c9886330c646514309861232c2181c30319810bfe17f8cd086630cc466f430186760ce41868333066a34bc6988d1f1a3234246858d0119f2339c66c8341060e0c0465c8cbb196a32a40a58ca68683332435a8cc4867f34cc6a0433d867a329415e8ca6867b0c04654433b9a1e0b146884339861a0cdc67d430d86720cec18683070602332c6668cc5197232ec65a8ca9027e329a19dc33519b50ce61998ce8866f0cdc19a833119b90cde1998cea866b334c1618cd48667338415f8ce286630bfc1868cce85ff0c0c17f8cbe86070c241818cae86130c641848ca086330c64198906920ce31ea198c2f919110c6617d8c96861b0bfc1838cbc85ff0c0c17f8cac86070c241818c9e86130c24186906720ca31e2186c2f9190d0c2617d8c94860f0bfc1808caa85ff0c0c17f8c9c86070c0c183906520c631da183c2f919090c0e17d8c9286030bfc64d83010606418482f8c7286070be4640430185f6323a17fc2ff0602418c8308c7486030be464142ff99220bee5cc8c8c85f32e5463f400b801230cc00542e5801230c400542e3801230bc00542db801230b400542cd8012309400542c9801230340054007800a2f3400342c7800a2f2c00342c5800a2f2400342c3800a2f1c003400380022f1400142c180022f0c00142bf80022f0400142bd80022efc00142bb97362e5c5dc42b997322e545db42b7972e2e6c5da42b5972a2e645d942ab971a002a14bcb8b00150a565c4800a85072e04005427d96fe002a136cb5100150996576800a84c32bac005425f95d2002a12dcae300150966570800a84ab2894005424f9442002a125c8e9000d091e473800684872394003424191c6001a11fc8e1000d08f646f800684772374003423791b6001a11ac8d9000d08ce46b8006845f229c001422d914a000a115c8a30005088644e8002843f1ce4003421d8e6e001a10dc735000d08663998006842b1cbc00342138e5a001a108c72b000d083e394800683db1c9c00341e78de2000a0f1c6ef0005071e376800283871bac00141bd8d26001a0dcc691000d06de3478006836b1a3400341b38d16001a0d1c689000d06863438006833f1a0c003419d8cb6000a0cdc6590005065632b800283271954001418f8c9e001a0c5c64d000d05d6325800682db1924003415d8c8e001a0adc645000d0566321800682af190400341558c7e001a0a9c63d000d05463098002829f1844001414d8c1e000a0a5c60b000504fe30480028273001c3038004826b001c3028004825b001c3018004824f001c3008004824b001c2ff80048247001c2fe80048203000c2fd800081fb000c2fc800081f3000c2fb800081e7000c2fa800081db000c2f9800081af000c2f88000819300242f5800a815b00242f4800a815700242f3800a8153177c00440a78bba0022052c5db0011028e2eb8008814316bc004409f8b4e002204dc53b0011026629c8008812f14dc00440958a6a0022049c5330011023e21f8008811b10ec00440878872002203dc301000901d617d800480e70be4002406f858a0002036c2c3000101ae160800080cf0aec004406585720022030c1570009017e0a8800480bb0534002405b824e000202cc0a50009015e050800480ab01cc000404180d6000201ec05d000900d602d800480670164002402f80ae0012011c055000900860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xeee1dd8baa8d5f000c45446ad94a22eba355c00711d5176617285d881cf039c5ce4697858a1a5a34ac98d17551a4e4d58bac8d2326945d6468f935a2eb2346c98917550d560a383548d17000c165468993162eaa328c2c30ca11a1e1668a2a892f125c5d74685858204a21dec3bd17550efe1df8baa87870f0c5d54441859a1102341c2c70e751a0615f807681d703ac5ce40e381c62e72072c0e5173903a60748b9c804f0af401341d183a22e8224fc49f175d126e24d8bae893312645d7453d85b614f20e6c1cd174106be0d78b9e835306a45cf41a5834a2e7a0d5c1ab173d06b60d68b9e8cdf0b04379436386c62ea2336ca53175d19ae52a8bae8ccb1dac5cf46618eca2e7a32ec76d173d196e3b38b9e8cb3295c5d7465785ca2e121b5c36b17510d861b08ba88cab26a45d6465393462eb2005c00b172119064068ba28c4329345d745698ad22ec22f0c2bf0cb90d4600585e083872e7c5d7813303da070c1a845eb973e1d0c55e876a87570b043ee86f308110cd65d78acb0ab6152a01cc0390c422e7a05bc3ab016e35846b18d591aae34cc5ce810d1a86351c69b8335018734740618d1e816f17ac6a18641173a34cc69b83351a3a02dc68f464f9ea6149c7aa41a7834e2e7a326c32306560ad2063c0cb018e0ad2325c41b13fe0ff2324c7c10875191e6ef87a71bc119165538c61153d17a62f48cc68bd717ac6a5456d8ada40c2321c56d205d19062f58d4c8baf175c67941cb8396340a31fc1e10f662e8231ecbab117228344c3463b9746199c5d18835102118e68058523201918ae28e8511177518a65d5841b1172263a1bbcf0106ee3c0a313ce35107238da312cba310661c0440a46239ea626dc7aa4617927224dc5658b9f00722e7230acba1110a18c43cd46138f6207e415d8611800e0ae2307ce730bf639c2306c8231749182e1fc8be5080503865ce80e317c20382304c0cd0b8e09ea0e9c1d31741181e1ff8c1907f118164d989af1779180e28d816709c5180647a85ff8c3a24c22fec7490e9e0ada2fdc88f174917e614082708bef0a0413885f58416082415a4433886210cc2f9c67f0d9117be0ad818b125d0e761e689b717550d9e1b38ba887371d743af82b6870f2ebc22584ed092d0dfe15e861686771d643a982b686732e8c40a8c4710210c3637f880c8613256c4ab82b686072ad4519857e85f33c041c38f0281df17bc2f882fb0606034e1998d8906120e741bf82f9061a0ce419d8d691aae35ac68e8d3301de34746ab8cef01a62e72077ccf71a1603bc68f8d590d5e3402077cd191a0e345c6968d3d01de353a1bfc37f1a4e0e6a1cecd33073a34f46a882f91ad517c617f8db28bdf371c6e285ef060336d41808db68bdf0ccc6c283c70bdb0f441d6c2ff1b610cce1d685ed0bd63544199839d1a7d17b66b385eb1a96350c6b28d5917da355a2f5c333073734cc69d4335860e348a199c30706fe34a2183c39b0bd617b419983350bd20c1a2f6c5d719e917ae0e58d048bd32ea42f48cc50c6e330a2f4cba1198a013c66145e79cfe0b2474045e59d76001c75e45e397523b241948eca8bbf3e342688f8e8bbb400455f90028adb2ec4816856d2055176e82682e5209d0e7e82a800b20ad0e761bf8d2d073e072c19c8d0886ff0e742ed85d706fd176e0e58d068baf33bc5d18cf101022e722e6cba91d5e0bdc75641cf8e0e20320e5ccff0632340202ecba1039601740e745bd975e08ec1198a4c8b7724cc49c861f04660aea2d9ca0b14122ef22d8c56d0ae116be3318665173a2eac2be841105ae0eea2d6c247057516ae4098ba28b531c1c40945a7956e2a922d2cab5154916867f084c31fc5167e5d1821103da203a2c1cba10f2a160c0c782ba837b2ebc5298c5f14a9068e0d181bd0d95165e4c28baa8b27202c5d1458f83f62eea2c1cba10a86083c3ca45819742222438b85428aff2a846278aa88adb15fc2ad8bae8acb15b45d84563910a1b222b0ca2f14620ada2aec769173d156e5998ba28ab312ec25e82b88aab02e405e82b48aa713a42798bba8a9f25044a582ba8a9b261c5d5454b949e2eba2a3c7ab1779150e3c98ba08a832ebc25e8131093512765d784bd0262127229dc2a30a73058c13c4537896a2fd425745358f7e1eec5de45338f7a1f0c5de453191da0ada297c799186e1e5a293c9c713820aea292c9a717590d961b28ba88a3f37946fd4519915a2632289c8b3057514264d68c3d134d00a60148b9c8a0f263c5d544a9888a12a2282c9ad187e26aa0eacba103aa2fd4232419f833e06cc36744fda02a0b6c80b44f7889615c2278c2bb09c322cc4c744df888a2eba26ecf251e75136e7cd82cd1f39134e81b84d289b330842b744d7905a2e9226ac44b0ad10b8e171904089a70b8c81f4495892a2eaa268ca1b1759133e4788930895315f42b844a78d9e30dc368420d974a08342548ba285cf0b9c25344a9906620b2253c8bd175d08565cf8769042a1d9a252cb9f043a08643b244a19752146c1b34495877e304c1e044939742146c232448f8f421e945de448d9fc212fc7f142e3a0760b8c81e4487833a0ada242c717056d07560ea8ba0890706f415d4479973e1d9c6258764882f105c5d5436997520da460a836486d30da45d4447388622ea2238c315061e0ad2040c0810cd22eaa237cbaf092e) (ReplayFast.packedGroup 6 0x22445a385b10dd2144c1068715028e2e8402788930a42028425582f30bea05ec44781d101362eea289cbab0876144a449c521175a14dc25982f7028e1a4c106843a91232e945d6865510fa1b0a447c27f052209e2289c4170a0e067c2894887975e22e4383833490fb20cc21d48778e2a0832439cbab057610ec33386948ab72cd42ad8baa836b19040da85aa90d31c645ce8853004d216e5d58b310c79214e05d80bf05691d5605d80bf104d1d4615b875106fd06a65ce80310232039208ecb9f03522fbc0d7411b823a046c5dd47518eaa1d4415b474b8e961d1c15b48518c3a0dfa224c449088e0ad222ec45d1761213e0a0868490872eac3318b31107906860d081b90d9d20f65d588b9104520ee5d786590cd622d438282ba848319ac120854a905f1c14362482d90ca1d34430482b805602fc0b28026895312a45d8482990c222045d2482788b6116415a41a5834a2fe40d3482583b2077415c45858afa15ca2adc55b0b0a2eba213c6990bc10cbe2138a0d17550cb6196832f0569208e5d589ff0a991c9e5ce80eb17b603922f4c77b0f7a39043c287231ca617a440487c31c5a1c9c771880b0f9e390c3b48f0d101a137472b8f211e6a1c743948ee51df23c3c7918f370fbe3d343f48f610fd63dd43f785df0f1e3ed41718fc70f3a3f641cf8feb09a61cc43214821973a044c40fc07f01cd20767df8fd6902b3efc7e8472d9f5e3e0c39648139eb23db2408cf2f1e91203e7978f42901b3c1c78e43c5878a3bc2405cedd1de11da676e8ef68e4f1da439348098ed217923c2ce3b1c9d1df671d8e548ef7383c71247799c1e38aa39cc7391bf50ed61da8dd48eef36ec6ea4771876a373a3b7cdbb1b9d1d9e3b287851edd1d963b0877d1eb51d86307877b1e89183e30787791e61183e2f187771e3d178e2f187711e11178e1e2876f1de50f162f183c50e4a183c75145e38bc63b7a1e2c749078a1d9c73347498e8a1d9472847458e761d8471e473b8e761d24713473b8e761d14708473b8e721cec6fe47398e6e1ce46f34737876a1cdc6e84331857e004c1ba8330876b176c1da8dbc8c271ea40f8861285cb21b41728a0b15a22cbc5c24721969a1c82387cb7b10e5174e5bd870e8a5714b4295450d8a5a1432029c52d00a50ac62e982b086b30c1c6a383590e6b17746af45db860e1cd42b6c5db1a9113f627e856c8f1f1e3c2b648079fbe3fc2401cfdd1fe11fc67ef8fee8fdf3f747f747ed9f6e3f323f5cfb71f951fa67bc872e8fcf3d447b347e59e9e3d9a3efcf511ec91f767a78f648fb73c9479e47d79e4e3cea3e7cefd1e251f1e77f8f128f8b3bfc78a47c38e563ba2391ce5b0e451efe72e87228f7b38c472347bb9c6639223dace051c351e563ca8df28f671e546f840ef9be203bc6ed43078f660c1c69247b39a4234e21cfd045073d1eb6821839e8f3b4114824479ba08641221e3c3c71bb11e661e38dd68f2b0f1c0778ddc874f0e9c6df43c78f2a0eb41e883c70f2f02dc1998d868f2b0e9c6e14793874e37021cfd047073d0b8e81c82e28adb409c2b64643a046190a27ecfff09f91e3e7fe84fc8e673fec39947319ff21cca397cf8b0e61177e7c4872e89b73e1c26d85df1f29136e26d8fa28f0b3d5c3becf410ef73cb43bccf1b0eef3c143b8ceef0edf178c76d472b9d561caa394cea90e511c9e75387268edb3a9439345e59d421c922f1c60f0b9b178c2f28e9f0b9a3ac22f2c5e51d7d178e2f18ecc8e4739bc391471d9cda1c722f4ce6b0bd11dae73485e88ed339941e2460f8ece0f9c2f38e630c1e39d22f3c5e71d051d9e72687659c721d8671187499c1a1d166fc873b9bc61ce66e68737876a36e239acd5d06b10ed62ee82ff07920ed41d1cd7f1ab60e8a17fc2ff1b5517766a285db9a4234d20e5ccb50395101e65981ca873f101c1cf85db20a50e7e1cf905a880f101c2ee85db20a117761cf905889fb13f480985dd201113f627e901c8e671ccc80885dd200d1cce27e901a8e631cc42ef8f988e63136c7d3472f8e5e177c7cb472f89b63e92396c72d0bbe3e4a396c4db1f411cae395872d0b9a3ae2396c5e51d8d1cae2f18ed48e531ca439585cd1d6d1cae2f28ec48e53178c76947278e4e1ca42e68eb48e53179476147278bc63b42392c7250e4e173475947278bca3b02392c5e31d9d1c8e1a1871f0c1e39f238fc5e71d151c761f9871b0c1e39ea38dc5e71d1117a61f885d70c1e39e22ebc5e71d0d0f161f483b90c1e39da1dcc5e71d090e9e1c183cf016e360c1e2438385fe36ba1acc33d07960ee41abc3a71b010cf617f8dac83970e0c0e585d706b20cf41ab85e88e171c2c5d1471980722e722a3c9b3135e151c21d471191e223dc23983f88c5305c42fc45af882218a2094c2c1089204bc09444f7872a16ba16acbb10afa13da165c00305aa111c165470d858205dc0a08128869b0d345cf42af8bf60aba37bc7a903e235646ab86db0c26044c5ce46f384e22ff413a456f9746205461c881282bf0b1c25e813b03b204c40af456b976215bc611856a8ae32ec42b88c070ad508de11b8bac8de31e545d046ef8f362e82376c56f17611bae2b38bb08dd315c45d846e790562e9236fc82717491b1e4088ba28d8b203c5d146c390522e92360c82517491afe164889a8d731e5c5d046b58f322e82358c76f173d))) (q (q (ReplayFast.packedGroup 6 0x2e7c473865305ea1adc2fa4775974218c436581750d7729f453986f08d6f012441542f585ea1a2a359c15b02a61b2a334c0c1082a0fec18e83170be907b65d1866903da1bac2b48bad08c603045d488dd065e10442ad8417114d19a60f6856901822ea446e832f08222eac5d686f3050e0a045d1855b11c507b60608ba911ba10541978411175a2ec446f8ba30c1619a426881ed174117a621d865487b710441fd40878182021c20a88fc810f021c5d142ab8cb6057432e41878bfa2a82043cbad01823da404383db117a2ea446e832f0822102c20c890d09a20fe4192832706421adc37584630ad2156c5d5819b174222540c38abd15460aac5d288c50d85061e37584630ad2156c5d5889d175e066c31c809f173e0a042fc88cf02d6029415a85e9052618345dd814709f618ac25b84b105e20d2429e8189030e07bc21b890b093517a615f86eb173e0a0472f8ba1112a2eac7048f2908c6347478c8e4b1a861acc35d8a1914263bb444e8623206a37dc5d28e1f0c1a1b0c3138831106e23dc5d7848d1f9e2e8438b8d591b6e37247f98fbb1efe3b5c8108fa909e215fc55188ad117628fc3ba84851d3629046f08651039634cc2e980ef1296070c3da8f011afa17a2486c0c1175223742088bab0832102c19788bd0dd615a404f8bad08c60f6c45f8bad1149242e45d854c83371bcc143828112062e7c15f819b03260ad432081770e121a14484c1470c1917ae2f5890798861572242cba102ba186c24286ee92070a1c1408b9f0c3e2af446b84f1031e22b42fe855c917f22745d78bad0ca619544d989031742225445f8907014a0a4c3068bbb028e0bdc31584b70961241e13a88cf050e24165cf861f157a1e8c2ae48bf974218c445f86ca92071bcc1438281173e187c55e88d7031e23942ae82a302e609ba480cfc711ff3f647f548bd975a2e9433f80c111fe2ec41ed80c117522374197840b0832237c3058431085e22f247fcbab082223f646e8ba891d710c4305439d873a0ae2470c78f0e620b8c321879b09a61eb22f4c3a70f321cdc39c8dd31bda37ac7008dff1c2e384c71485e8917b13444728ba5175a22745d788d7173e239c32a8653136622f45d288e70c1a051c5d88163111e238417b85210b1623aa470cbb10dd215d447048bd974218c445e8ad5001523de5578ab9177923ae25888e9896e2eea473c8e517622d1c59d8b450dd222f42ba863111c22e82472c15903161b2a470c52102c6223c5dd81df096e13ec29b834f0a7922f6365815b12662abc45e453b850214ea1edc3db1751224e5d2889f187e21da448c835057521a60a384aa8b3f0a945dd43db8182237420880c111ba0cbc5d68bb117560f6c0f684d107f20c9c19085f50ad21bcc2ad82870502238a1edc0c111ba0cbc5d68bb1174219a4375856908c6156c20b889e83db2eac06088dd0832102c1978bad17620f6c140816304e22e944478279054a224433f8b470dd2224c2d880a1082e2eec10684c3096e07b45d788b9156a18821edcbab018223741978bad17622e7c55e88e511ba23845d2820917562eb41ed88910cfe2d1c2d88521082e167c106814709560bcc1ae82f70bea1a4c0bd886912ee24c2472c5690de6156c14388e39142105a470c3f911bf0c9c19085f491bb0ffc60e83fa8e7b1cf43a082b691b7384c71448d98f82198246bc61f157a23564998c5b1269138633185e0810f030404384e108220fec60e8ba88497092c3494483975a19fc32a823709061b3a469c5770dd1230e41a86c288db199c4c84087810e11b45d44669974a2eac46186691749230e44f8417087630e434a88b3057622a641a86770d8519a65a38c3f0b6221dc20b44e1818210441ff446d973a307406083ff17460cbc060832717620c842fa8bad09c222a423682a30de609bc1438281173e2af40b988cc88db0cbc5d885f51742225445485690ab61bac31888c11756118c2fa8ba50cfe18343618409118619a43ff87fb08da17e4140816b04ea0ad407f868091872eac28988c30a9923462a582190cb1233e1378bfb04e9233630f8933118f063c2ae48c5824e0b9430f833f1265230e45682b69183186c1bf48bf974218c40ad817503161bc44998ad315aa22f655c8344915315a42ad8bab0dd6118c20b88a70de60a1c14088a0914f2e8444fcba50e2a20cc37346dd843e084c37344e18ad2156c19780c117562eb427086f3050e0a045cf8abd1142105c30f893302b2062c45144e1865e03045d686eb08c62e8444a84e10c62229c50c8a13187a1b4c0ad81750dba062c378893315a62ae45de889f1749229e5d086310d92229633f8ba489c32e842b4855b065e2eb43758463114a30f427048a597562eb437584631121228e3698c3d0d9922865cf87010ade20cc5d2489f906e1b0a44ecab5113722e4278c93102da24e220bcbab082e10ec33384f089c32eac5d2860d0d861c5441a82bb08761382448cbad174a19fc448489988760aec45986948b3f167c20b487790ee2e922cfc59f0419225e277860290fb2eac45c8b310a99144e33d85e08a1f143c27140879752030430583fb010e0cbc20884191756144c5d186eb086213445d88bad174a19fc21986cf02aa2eb4231843910fa195244ac7430eb617e45cf4513975610c421784d101822ec45d68ba3174a19fc21986cf02aa) (ReplayFast.packedGroup 6 0x72c39d4761839616a41a087608bc7072c1a085a90bc63c723b8c1cb06821dc23a4c34103961d223a2c1cb06821d1472747398682072c39c47378682072c39b45db8682072c2ed43598682072c1ac4a538f2a1ed23c7c6390f1d13f631c84fc8e6718e439947318c721cc23f6c6f50fd9294637a87ea949f174c2ef472f8ba63dec3974a4d8dea3eca45dc6f51f690b9e45d82e71755292e5ce8107006203aa521c17702f60ad2520c183030a0ad251fc37108822eea51ec0e9179e039a344c68d18b61a22040c08117450c5e18b831d056928ee0b585f88187030c5ce4a399fda3f3c7ea4a379fc2273c7f14a3583960d0439b851f0e720dce3238dca86e30dc41b98bba923324645d646198c5a18641bf4a339dda2ea47878f11145b0ddc77a8ed71dc128ae7858f0d06ee3b5c4054a2185c6190c2698a2094531b04629860c8fa31f445d14187957a061a513c40311ba0c84429404b8096009a352c6a50e4d289655a8aa8943f21945d147b39162152a3cac3410f6628946e48a23143e1e52512c7990f29288e0f08db48deb3ea422e8faa868335ec37a8d7b1afa288c1a08ba2944704cc5cf46f5975e1c2c6be46398c722ea20e5c1cb173916a62d48bab0de9174e5ce85d29443412c1cf4a1f874e0f1a44cc899175519e634d86790bc1241614089050e862e7a50ec0b302de269a50dc171141f14542714a038d3e18cc42849fb8a9e0da24f3cb9d017a0a0401580e293bf191c6db49d98a2a12aa4ebc28703da19024eac0c107b50ea60b7899487430ea41d080e28d2708d41218692807f00fc014802693a708fc119869293a33bb477a49cf94d2299c15d441d883a10945dd49cd82fa05fc550453b816614ea4e5c2b706761a7c319837e939335640868d5693872ebc45a8939048e18821d5c2b70dfe0cec5d182b70ac20eaa4dfc411080926ee5d78705115e152a0c9c19302960ada4d6c69b0d3e0ada13ecbab04f926ae12182350d2126a65cf87a30bd71d0c2f548bf93fe22fa454c8a91749269e0238994934b2d1c374468f848608d434743af87620ebc07349a3973e0adc2fe86fb055526560158026931f055c0ba86ca931b1bec32d498b829604fc36449898d9e0554364424b8476092a4c3cbaf057620ec45a82471271230e5d286731185261649f8aaf1271260e28b84e2905f2e8c419882e93032e8c41987050b5525ce5cf8acb0e0e11e24b7cabf126525b616b8968847b24cc11e893092d72e7c3a1834c92d30bcc3454967956a2eba36bc6d90dae2ef24b1c21d0ddd086610c893892bf0df415c434d973e1e7c380834d186a1ac24aec4e5177525663cf82ba8937156424d49519faa3f9a0f4cddf03d237824a5c6471b961dba4a3cba3106a199c49649439e663d1c7ae492d97461b1462186c686b334cc1ac44078072038a0f6c28103da2e8a0e5c4070072072a492cee11de91ee66ef87b91bc11a1e7f08a691fc500f6073803d01c507866ef81e11bc1151e2a386871779248e21d85089243051c48f45098a122eb248fc4af182a12ca463c61f118e235a48ecb9f0e021ee432e4919936a19d432a49179f863f52483c9070cc924161438281120924566ef87b11bc1244e7058e12921b2e845d287150d6a086c26b490b97422e9438a86e704361ad2481c02b023923de1518272852b17f414a42118d86084430648e9957a2a82471c507036e1532153c293054e121245fc8bb09e1229e47288d6914b0a1c1408b9f157a0d32438c32706420ad23d7c28102c609ca08ccba3106604623d5cddf0f523782387cfcf091a1fbc7ec8feb11c11bd674d82e71d391aee2ac84b08ba73df41978f7e8b533a6c45d8e9c890b12e447444099172296217ac28504fe2eea14ac6f50cdd0a0e418890a84fb22cc49c82430a0d086661a893683db1c1c5cf41c385022e7c14385a91745066e33182b682db0204071411997460a1c14085ab0e022e7a089cd591aae044c08c82b881df08642d5409f857a17d2043c0c11e322eb479f808703da0bd4375856908c62ea446e841508222eac794832f013e13441fc8325064e0c847f9889d1746156c0778ba317561bcc0cd89030cc6238c27040ef974222540e18dc9113a2ebc7048ba31f7618e414a8f7f0c463b5c3758463206a049c8108fa91bee3da4725894b031e05640b68eed1e021aec2788fcf1176123474d8ba51c3e189c0778283067e30f436140ef9bc203bc3da87bd1cc2157439188a70f861e643e78ded09ba38043ee8e170fd238b43f58e430fde395c470871d1fd61ca47ec8ee51f8e3be47da8f0f11ee177a0e1c8d7173e17e40b582b5057e070c5d0815302ae18bc499893714e622b420486b48387070c53984f1126622b42428ba483872e7c1408ba117460a54378854302ba1ebc3d5893304fa2ddc5bc85d30e1e070c43885ab1426242c5d2409f975a07b417a8ba90182237420a832f08222eac20c840b0dd615a404f8463117e2292485c8371779102620482b691ef3c8c7ba8f3711cf3d2c7b048e3932a1a22462c18f02b21bba03cc0790d0122f67b08f74914f35f40998d7a8eeb049c09181590b050bd60f68087175a2ec40608ba50cd22ea446e88df0822102c20c832f0c162eac26884310cfe239435989330eea10c42688bad17622e9433f88e50d6624dc45d842f11be030444e88d7175e)) (q (ReplayFast.packedGroup 6 0x2d4e2bd85d892032e7401887268faf3b8477d8b510f8a3c8c3eb8f370fba3d2c52b8f610fde2bc44808a6a96a33bec5194b4f94622b9a4bbce4314f6244e313891292eb06dc4bb89750d99243626484cb0571242e5d2890d187e242a3f1cba510fe1f8c15b8b4d8e2e135a5a5cddf0f8237825a4ce411c121dea5a3cfb91f8529be2658a6e958f0aac563865c92f725ec4bb862092bf3c0478182f912bd1ac63588c350cb92d0e24b813382662e8a5a0c127026a226259fc007057529be2648a6e967b276428a805f80be12d259ccba906d62f5c1b34b379e02153c7814b35828e1c5c5d0852109552cce2908ba896530a045cf8b3113ad20de41b86de917739841468e5e878f22ec1e38b27964a374a1e3c3c71bd92c966ef8de11b9630046e44b238b862c861c583da86fb1b6c37082ba80670df45d440238066008c0d74b1f8cfe262258ec4050832102c5dd440f973a0ad4429840e85df0bbc3454b1b973e21943f44b1991e6230258bcb9d084200dc0704b15975e1ab462e866a96271a6434e82b696232ea4026843106c1077e0ef81db17752c3e5d6865318ca1a42586c9f306520fea585c5cb02fa09ea584cf371fd63d2c7ec8b079ec22bc453b4b059b6e2bf45cf8de91bd607846e4876e96072e8419d8542960317ec3614aff973e1e7c381865c8c6b18d41b24aeb8f7638b470f426d8a9609b433649499e023c0c4a4498d8316056436848a1932a2e7c15e8027056e00e44c647ed91422e8a397c72f0fd929463978a508ed71dac3b647998f3237b245dc3c71bdd1fb645d87ec95d322ec7e4476789b63d647b9472b8e5a16a40e583410ecd1ca639485a90e563baa527c7291dcd29363948ee489b7136c52640d19eee293a067c0cf01a121be5d684628a47148c5d4428d90de0a345ce486f973e21bc5d14ab3975627fc45688ed0d9a1462558c7d90e9a21944144a8d8ac22baa501c01515d103f607e8ab2934f03e454648938a1e224a1c4c321071225b23a0c74114050a1e140828703da19724b3c0b1134d2576140828703da196a16cc44712d90b4e16982d905ae259c49c4669980e19a244ac7571129109e3ea8663084d0cc6006833088af0c8c22b4689808a2ac22d0c45912b9144e4b2851283ef3f847f185a103ed19c63448baa875302f41d4465f8f9a197c33885e08e8f1f4c37d87470cdd020e040808295fb1e4c3bb4afb8bf6220413c481f903e2e7253ec7cd14f928a65148ba495f323ec47c82b695ef22e455a893095eb033446e43ab87562e8a27cc4ff09f22eea340c20b1761031606286808a0b14145d64af3857a0ada22bc45712d12bc67ba8a4e95df05ec576c049004d2bae15b833b0e2e1f2c5734ae9904e25a2068c0d105692b9e37f866e95cb2cbc32b445188a2114c15a4a8b97462a2c32049d7974621bc3838a8b13ad2a3e5cf8baf151e1fa43a7856095c72a3c5d74ae1968e15c42228bb094fb198c53e4adf8862101256ec71912612b662b0857e94af295c5284ab1816205944ca438187022ac45dd47398e6e1ce4561c51f03c2372231bcac3175a188c5d5404f809e18dc5d04ad19eba2b3e5268f7109b52b3602582b494bf297c7f14ac99bbe07ac6f049598f462562324cddf1bc21ee432447e38fc61f8415b4ac7843a0aea561cf5307a63d52560c01f003a044c5ce48bd9e9622f45274ab19e022ac47814ab38ac222c435743819e063c041c08ba8870b0e041c28bba95630e145d4481390261cb2298c8f30a6129d65d0817d14e92a6e3618c490dbd156e2ad8ba2952b05ac0b782b4947b28f45ce4a8f8e0e2adc2a54a8d883e1382545cc530b250ca61948ba8822f121408881170ab12a265d28e1f0c4e38a471f45db973a34cc2ed490191762402496cba3106624b2542cad315aa1812541cba5131208442414a7f92c2259415b4a7d92ca19f42f0495d87220b4c1878968863f0614006831f005a1c22275c4eb12b929ee7228e1f1c5129e613b8be304dd1c2615a8555004d07de2638bba83e707cc0fb8bba826704cc3848b9e94ef22ec7e34a758a360cda1dec867158e195a16fcbab05be0ef2385cbaf0e161882539c1470d090ef65d583c317b60ef2538c8810c1902060408b9c94df273c16182b8947313c44c34519975627fc28c41d3974207445ea81d29197232c2554a07956a261a4e4c8cb0969238650389ff0775121e52d86aa845f1cfc32e413382661c2c5d7415182a208bc24347eb88220e3c46e46cd927213c436647d191722ad449c889d0d9b090c15d45138d36144a287c7d11749015e071805701c91396272850e83e3377c6f081f103f20ae2257c6cd18761b42085c147095d0426084810b17751fa65cf8707156e196a26acbb10afa1352027c04f17510bde17b8ba88bb70d642ed870f9392350a37acbaf115e0cd231ccba1027607640e845df8c723f6c4038a3911c1174e31c85d30dea3bec3e284dd0fba1fa43f5870f1f8e3ed42ef8f751ec23d2c79b8f2313a23c421d3c3411b962e845cf8db703c20e9c6e98de894db18e43874a6b8c72238252bc5d30fd11cb637a85d30e59136e2e984da8f270d043c948098b5220223b6c5a90ed91ca62d487288f8716a43e1479986821e6252ac341074d0ed60e5834107690f1e1a083c68c1f072c2d483410c1e3d0a1e2c1cb068216a41e2473b8682) (ReplayFast.packedGroup 6 0x22e42a54c21926e31844974bcf942e3082525c5c70412237c21f860a91ff1fbc47f467b979a1de224dc80718e5064633d84a6831b020451e8105175e05b4525818d0322126a3b2c765153d06ae0d68bcf03550e9e1d38bc0960b2c145e04bc59e1a2f123b2cab50eba1d7c5bb8764992705b4417837c99232e7401b828101c9323e53b8bd0991312146444be98eae2fa2646cc811c7d0d1e20a834699172e846e581e10bc531c67ae8c7086df2ebc2818415006e0c442a0836f068d250e7b08ef515e23c2c39789430bbd06be5cf845d088a209c5d7802b156a22e459881ae991329b424c4c4b8c621b4a37bcbcd0dee378247ccd591aae312c089449f91f623e45464499975e127c5f7849883e707cc15c4c858ab615f42a645018a0215e46424c87854609ea642c41905161762641c2c712bd32063138e208def36dc37b8b9e98ff2e7c6228c7d823a06bc5988bae98f7001c1be41af823a06bc099854a98f329e413c80bd0be931de54a827098eb372c2f14943978a250c56740418082038a574cae91fb131ce7f58a6a98e3034453b4c6f9b6e2e7c5d08dcb03c23122328c98f0ca131ae06085f898d33bd46264c6788ba319a3b2c561155100a65268764804700a401180268393372c0e48dc8822b045408b4a1d864e287237bcbcd0e721bdc6ef4c67888a28945d74c639ec23ccc5788f470e5e2b442ef4c5f9cae2d6a158c2b1055d24367f0890d1fc531665998ba098af37a45e04a9f954631b454f4c558c263782629ca8d189f198c33c4c4d9e162f12625c2c706f91cae71f872a98931dbc5e64c45807200dc49846798f9a19e2395cef51ca61cac7704aa9954a31445544c43979a38524a4cbcd0ef525167808f03129225145de4c3d9dc63bd261dc77b0dc930de7858bc51e6528ae5158bc496e322e45b84bb39c2a387c5448e29176530d6729872a98672f34618ce151c5130be067827a8e931d244044c2d8fde29dc47fc8ff14d530a67f0870b1fc5309e28a8ba8981722e455a8c0a963318bc58c4c258ab61f5c2b4812f087d30864ff88f113f1307e5978b2b1779306e1fd83fd087e0d7c4ca4c19882a2ad4598885b0b5e198c5bb8974982f0adc213c67b084d304e5d78c0f91722ad4598854a878b0f142f1880d901a30361bb8ed698171c1452c4c01901620325fdc65b03262a2a32bc86d0cad2fd64568bf38f961f3415b4bf1936a19c25f6c8f11555073e5d18b31039d19be38b866e95ff2e7c3a18ab715fd2fae45c859697d32dcc43f886097cf17ec53c4be197462cc43838a8a8ee337243b88ba0861b2cc418647538ea61c5c5a74bdf8bea1baa3b8c77117bd06560ca82b697bf2f344ef873894573bb45d48ee31dea28aa5eeca19001505d63d487b1057505560aa81750de12f6616282ba97af0f144064bd588c6108a5e9c835106622625e3c55b0846128c24f4b93976215d42c586e8971b190c5e34a6d8aea15e45dd47d78ab62cc424b476597222e4c3eb45df97262ba42ef8a6d168d1ce65c680c30e71136e5c88b8d0186136a391cb9101862e34391472d9722030c5c688bb0e5a16a40e583410eca3db238ecb9117261c722e9cb911726174a51acb8d018628d25e8cb9314d929ae5c98a6a901b2e4440647db97221f6a26ecb9109b90ed606183b48c1f2e440618b8d1176183a1e2c0c3171a0f1239dc0c3171a1cea3b0cb91171a030c45d87608ee3030c3b8474981862e343a4474581862e343a2473781861cda1acc0c306b12f365c6851e94a72e345294795971a1e545e5ce051c392f265c982e2978f2e4c2694bc597223c825e1cb8d1c012f065c68dfe8d8f2e44791433986721b1a5dfc49f09461ba25dcc431019a0fe2448c83311212d0e09786848d8f1b1c2b7855b16852ede0998640976b031c1fc45e3971a2e440618eed0bc528865c984fd14411c2e48682c5139d032e5d086310f62032a356c1330d5a31b43854bb39c82382c3bd4ba78c5a23025cdc77b17331df43954b9791021f2441641378c3e0aea095c13702561a125c9d03310de40d25c8cf1717223c5c5d689551e312e465d5838f1e3129ee7178a7a971f051c437891e81df087c07745ef8bde062c63089368eb71d6c0b48ba0971b37d42878df697172ec42be838b0ad12e26060841507f52e1e5d885c3071613524a0cf0112823c0a5b7cbb116de1baa5c2c41508012e0e53b8fd8889f113c2834387975e0b841c346e58f0a2022371cd591aae1b943718bbc970310c405a83fc880310c405a840096ff2eb42928c690d212df615b8a7f0d5d2dee1cc83f88bb7030c2ed4b499c2a38a45a44b79949a3be25bbc8ef11ea0ada5b8cbaf156a19625b7cc290ac92db60d482b88fab1f4c3ea82b696d72eac2cb8c670d192d965d589ff0a0d1d064798740933710ec4c9899b13112a9e5538c6315491c36413870c96bb1d743374b0982f2060421f49018856102c1fe4107973a041c480476b8e560f0e71f8e5280b30eec02c83c289b722ec26d83410b52072c3b28f728e5722ec3b5472391761caa38ec8bb15d638bc3918e430f86395c3e7871d09ba29343ee8ef914ae3c3c3f78f23161229aa404c8bb10112d6e45d871c8f7f22ec3df4b5991761c8a1e2c8bb0789178e45d85e296af2ebc2be8445093d032e3ab88850de101160658045004d2d562bb857b03bd)))) (q (q (q (ReplayFast.packedGroup 6 0xd6a2c1cba510fe1f24049452b8ab62efa294c2911615143638286208a17054c49b44e18bea31aa257cb31086d11b65ad87be886f199c5f843dd91c61b3428343a19eba03421adc0b3190d0c5e05a8ade8567293c77c42b19ebe0342157cc83166d0a2e62b8e130e3909961458b5281272e9438a8833012507264da846c838b30fc26b41bb8dfe152a019cc27006506be3e488910add069e3bc8c8c81c32604417828d0102038207bc82f087503d63e48891102d03c63ed87ac814f3d847ae8af1195500ce0198ba48127135c61f889e81132a2461a40859ab20df46ab40838eaa0d6a029cba102aa312a019c64500662dcc6288ab50a462eb42e38b9f1096216442f8ba31662138462c8aa9145e28c42b0898117522e7414080c1166214845388ba1183218bc21d867102da00e4028c6330ea100ce5d28645175a148c2e38b9f173a014c1058209174601441048b9f01062e8c29d8ba10bde2cc4105850f0502030445c8ab513ee278c4f98b5f16ce31146538033156a22e46228ba314fa14ec5d08b310502030420a80f102da2a9c4c8882f13aa1582019c9390fa205b420883e507ba16bc60c89af13660b1c4498715086e17ec43c803304f22ef41b4875b04ca2c32041cb19173e14ec1048cb30416143c14080c101061d6c13985fb010e209c50e8ba881072e8455a8aa508ba2224043405180a219fc5d18b310a1e2e7c14080c111722ad44fb89e913c627cc53e8c45194e020c040816d144a1044498889d082e32d45d081630f5e06ec57d8cb718fd020e33f8ba3166222e44c8882f136210ec1be898d095e054c49d405180a203041948c590c7a2ea4331839511822a5460d405196662e7c0288ba30412082c287828101822e842f78889196a02241c58395087e306454a802b01c6015c07282730106029c03382b1010902265988b9f0502030455a8523010e117422c8445104e2a54630802b04e606bc0998ca7014e019c04981a7055e0acc286852b0a1614a420c88dc80a72e7c5ce828101822ad43228523175a171c6358a3b119e1bcc3ad80cf0bf62e845d18e090bde014c6db8a55078e1e5470b8aeb0c4e2e7c06088cf0392374c14086f30bf628ec0678c6b0eb6392c55a86230a463fcc3888e1f154a38b422e85db1c861bac3b78c5f1e7e118c2518b410f7e3f847098a89186a293c044845d166222e455a89f713d2278c5af8b6714fa31142b08ca7021a03d420a83a102da208a07ac931127204fc347833f0b0626d40c440899ed2022401b860701ea329a044ced71dc23bec5a887c50d8e1f742ef8bc50dca1dec5e680f71bbd014e33f80530cfe27dc4f48aa714fa29ac36440538c7a2a9422e86eb08c62ea45148a7111ba1c5460c4051974608241058281018200dc3348415144a0c5c2268ca70716015c041816f132a02241398c1b038a00bc0298050996f262c2b04cb5974622244494cb381821c4458ccba9143a10fa586c04f0d71275658c843a8c7b2cc40608329161a31644ea86630c7929ae31985608bbf40847e78bc31e963d84578872f0bbe1fbc5678a6b1eba3fac7a38fd91e6629dc7948b8b1f71062633386770d2d03de0c480f7194d316647a88ef151a3162658cc2b0ad132be1888ade8fa32e8c5988991105e26d43e8408f811e2eea643c28102c6321a63bc3590edd318e1be80e498a73be458bcf0f1781033e1ca8397019e31da1d0c3a1162e0edc2b447099df23c3c36387dd18c519165d48709175a148c2908ba10eae191454f8a3116ee109c5d14a25806e10540714709973e171c5d68b9d1752148c06082810e1209cc2fd8ba3174a17e4104852111be2e842f78893195e23c454f8a250eb228bc6294caf9642306460d47098eb6191454f845d14620ca45bb8ba9057e313c54a46098bea1822078c53b1742030420a8281006e1d6c44a8273041203c407a83170e120e5420246c591221b123e9cd590236355a186cba30fa60c3237cca310fc21be43898b5c995b03443974c639dea2f046268f4b18c532ae56785de98772e8c7048627187520567dc881499533b5c5e24ca781d60394393808110b532266448bae994b27446264bdd968a2f720facddf03ea37825e2c76910172f14776880a96cb27fc5b28ca398721a52650c80b1789315662a8dde993f2a5413c4b039742222435e869b135a1c5c5814a6f9fc229bc7f144138b42104c15a41759bbe05d46f04c4f872a25a2386c20900261c3218fc011001e0c7a3dfc7bf0e512d665ac87288f871efc3e14bc996b21f0a3cecbc90f391f6e5e4879a8d8f1b1c3ed4bc38d8e3ce25e0c6c71e6d1e663cc8bc2878f0f1c5e14b5b9cb22d6a5a0cdeb1781272e57c89ca9053143c4144a0382722d0207ec0f301f9269e06b89a68ea7004450146ad8886059c27789828b6f256c62745018b6e14022f7c7cb0ea5111e3568bae82b7056c2f74389888e0e22028c04f00a12306208885a8d1724f4141462f8c5e23021a9c34b06a6182a1adc0bb017e2f944298871087e1a2c1ad8a2698f735646ab8c7b022529c61c5841111b920265d2867f14e10bb6176868a861b0c345d144e18cfa13820b2c16502c20ad23a2c74510112e161888415170a308c5c04c9d8b8e0304525827a9937284c1414c998f92218264bce3f1731325612582ba991b32345a44c739e7e3d1a630cbaf156a) (ReplayFast.packedGroup 6 0x25dc62f8ed7149a008c5d883990f2a2bac3df8b9d0a462e845cf80c117523bb428a8ef91fe61f148108065088a2ebc7dc833b1ed20d4c3f58f011e522eb479f862303f1019628a8ff30a3a144406083991c962e7c24b8bad1e7e188c4a78953129a3da41a987eb11ba3c04794841908160dbc46f809f00c90dbe81086eb0e12162c7708bbb186a07d45e68b48813f027c1d5433b93d6255c4ad89ef06762a7a029ce131511008e5d283ef004600ce3e48ba280472e7c0298bb100662ebc2818ba507de2eb476b85c706de309c7f980231b6e29546e48dd31c3e0f1c3ca8ba31c12189c70b87bd1c5a176c721876f0f862d047098a8916b629345d88ba317422e9443f87570a46242c2958f291f762ebc8108f690c462ea477680ab1df23cfc3e38f0f09ba2f043ee80839e96295c04143ef973e014c5d88033175e140c76b85c7175a309c7f980230c46392c5d28b9f17622e8c3138e1f1b6e29541e38e091c2e38b47218c5f149a1e543de8bc90a563ca47dd8baf20423da46e48dd30bb61dbc5a08e13151230d47708f3f0ba50f964548bd5086d0e7e33f865486df00cc26f40539762014c5ce434b97523bb41bb8c6882eb2ddc2d24023974a309c1f28baf1762171c7f98523175a188c6db8a551b92374c5d08e1f078e1e545cf8b9d00a60e7c2ed8bef0a06392c3b78ed7168238647168aeb12ee2f2462f8a4d0a563ca45d18e091c262a2461a8ee116a23bec5e087c509ba1f7c0ba8b9f17462e740608281175e11142ad84990946108c2b8820b04120fbc1f08395087e2a54015802300ae15620bacb9f07ca2e8c2e3852b1e522ebc2818ed71c962afc47889ff1f76188c21b827d02ea2f341a58bc51e660dbc7b08a511e7e3d1c63886448a572ebc222838b0afa12a42518498893728545a2888b0015125e1908c4e87cb00cc5d8439f9742309c0298abf0eae02b21b7cf3f1e950d2e70f8c3b17490ce6622816c83f33be47878bc11e9613747e787dd14ae1c247708c3516923d845e68af11bbe378448a8a7703f23f64614849a85f319cc26b428b9a861bda0aac79d073d02b64788b73154502ae5d28f0305f2250459b877511220b1433b88a909ae15645c7405380a603045cf828100662ebc5d18ba1174a2eb42e380ad175202ac0608281175e11145d18ba1174a0c9c19088df07de0f942fb8c25112a09d42fd828b02aa1c545b7886f031b19fc51441558bf627fc1408baf088a2e8c291841702aa0632055c0ab175e111462780c105020e5c1f08a9518d613842a4802b007e015c23740ab80ca09d414585fb01561c5433f8a2908c62dba055c5110a3a27fc0608b9f050200cc5d7844517462e842918bad0b8e14ac20b806518d6225413a85fb02aa03041408baf0a022e84222867f142e18c40c686cb08160a4c6444065975e111462785110a3a03045cf8501041617d454a83a900ca0d7c64480ab16390a2e5d7844516ae128c2c2418d974219fc50b86310daa1b2c581818d051322b441140ad974a2e7c0198baf184e11145d186271c3e36dc52a83c71c12385c7168e430f2a1ef40298e4b18be1efc06085011b92374c5d686231fe63eec2e38f69175214742888a711e5202b44808f3f191207d462b8e13151230d45278eed1df21f1451984dd17821f74347406581822e7c140827309c2019448140ad818229c479485110a3a3da45cf82811c962ebc2808db714aa0f1c7048e171746189c24684451f761e541888c1d0696237c76b8eed1e0228ec0678a270816322481081f51e7e3f3c1454083960e2f42029cba1184e2eb45cf803317461d5c5d286271c3e36dc52a83c71c12385c7168e430f2a1ef46e48dd30a463fcc2e38053065223c447a88ef17523bb428e85111e7e2ebc2228c4f1ed22e842c18ba50a02188c7dd84270cfe0adc3f182c10b0220d4429804f166e29c448090211e5232240fa8c571c262a245ad87bf0f9e13743ee8a5717a229dc5788f611e962f047878ef9149a3b5c1d4844c80a72eb431e8b9f0b8e00cc6138bad06722ea45d087570a46014c79f8f690a2214745d08ba5173e2ebc2228ba30a02189c70f8db714aa0f1c7048e171c5a390c3ca87bd1b92374c3118ff31f760cbc6998b810bb6350c3b78b410dee1dec5d98b9916b6293c3df80c114e224047948c89015a07d43e987491dc6174c81040538a22305428e8ba1175e11145d18583174a21fc3e48501084e19fc1448baf088a2e8c04180b50d4604bc02984970fae15f420b428994e2240464482890d2e2ebc2228541006e105402b836e8d2f10ec20b8c390fae14ac5e38bd30d2a04bc2a884d7115a10fc59a8af286732eb431e8ba90e2221c405d8397057e0c4460e8ba1175a2e7c0198baf088a2e8c2c18ba50eae148c2e38a2714e2283419c8541974221fc3ba86310b021bc40ae8937115a2c4c3a8433988762e8c3e48541175e105c2ad8c390a56126444c8bd306720f7c25d82c50cee1a5c1468b6c8e23309c5d680330b8e2ea4188863d175e11145cf812f092e15f45d08ba30b061f5c21b8b371dae188c7f98fbb1ed215f47948eed174a2e8c3138e1f1b6e29541e38e091c2e38b472187950f7a1f0c3e784dd1b92374c2ed876f1682384c5448b5b149a3be47878bc10fbe1a3e52b8f3f1e963d845788a770c8b2f44810463d96e61a845e745df8bea)) (q (ReplayFast.packedGroup 6 0x84419f85ba8a5305f4294868b09c6040407988ad134a11d43ed48fd8f8e22b435784f11342084443c48cb82661c32115cba50f9219fc4408101115a1abc17b88c9162208ac448843909ae051c46548f3824a238e38081ae91830f7420b88ad1345227e5ce83ef07320c945c48a93174a2eb433f83ef064a1d344458897129e0e6430584d1157a10bc2158953174621941b38753172614a45d6867f17461f241f783250c16134443286a3162623743a386fb083615bc15581af103622cc4d58a9d043114a644083250a3617240be87750182228427284eb0bea0bd4294488b975e2e8c3838b31156e22e4549854a902f2b1c335414f8cfe2204361880903c6053a368c6d118821b2a400c48509611ebe21583688eeb05f43ba478785ee2c3a3bac5cb09c507960f282b88987131c2618bba8a6b26bc21d861f0a690d9e1b38bb08bff23cc2ff475b85ee248a345c4d108622a0a1b3c32506cd18f64a681c886cf2e8c17383670c1b11742258baf16622b8a1b3c5c306cd13de7e7848d12a10d9e5d683670913253431e43678eb6146c1b38c110ec90d9e3a68abd173a0d9c5ce875b175a000c03784f717460b9c306851b0faa1e740f1817d1012138c5d2848915c113de5ce806f00062eb45d182e709ee1bec3ce860d8c02283406088dc89ef000c3ad88971746219432d861d0faa183432084f7056e2d740a3806b0a361dd21b3c75b112e2eb45d1886505ce146c34581330e021bec1b38399074a2c2421384e316ee11dc5d288170f92220454980c1172e2c4c11688c7175a2e9433f843b0a0a14242688b8f0c96135c400841686cf2e8c34586fb0e021d6c5d682e70a361a3c30584d1174a0d9c3c38a970182253c11688dd0a0a106c4da86cc86cf2eb41738ba50f92220433f8787129e23bc357836705ee118c3d789a490f3105c21d8ca2902f2eb41cc87db057a1fae386843e8fb72e943e4842716ee1e7435782f7139212c423187d1828e20223d7c47d09691a2e3ad8897175a2e8c43282e70556196c30e868b07322c243e388ef0f5e08b45438a9305ca2e943e48881035e2f74060856f136214142688a130c961f423d7cba30d5e23240d78ba48d172e8c432875b112e0aac5d682e70f5e2a5c5438a9305ca2e945d187c9110206bc0608bdd0ade237420d8939130a1a2a3d7c75b1746219444b865b0c3a0aac5d682e7174a1f240d7856f0f5e2eb45d2867f0c16134428d8b5d028e206c58782f70ee91ebe3c3841f11de1eba3e8c98505051f1e1cc84270f3a0b0421f88530f6f012445047af91921aba3cec41f182d1e1e58987c90cfe03044d388dd056e106c300460d80de01ac3ad8bad0a36156c3748ba508c6220433f860d028e1dd625884770ecb05f4271475b97462ebc5988ab705ce1c1c2a58a93175e0b9c55b8ba30e0e2cc42a58a31145e2c4c3a8cb9717491c4638888288e3b2184388c69d0ac11c260a38787066d1bde3db8604899b133429e46f18b0a288c62b45358a6a157234bca5f1fc11a3e19288ea8c8b10bc1fe46078d66263c33244878c0215821a7c34f1e023292115c61f11ca262446a822b16250d9e32a8bad15060844351843b11ba187c472841b125d06864c481a1139d053e4a7867f1102107c589861d0ae217240d0814f06ce153c46a446188c2121a2e9c619056d1726027804d0d91169627a86028b0b2bf462b894b1681160637e854a8ae322042f94541827612f448f407b80e601ec59c452b88622ed2243c8530899069e7048e13034e2e8a1f7c5c917610d4e71f8b5a868f293462942c989a22c3a14cc19d02961582084c037082a0392081c10917760a64081402380462cca127cf0f0d8d029e7a380a682eb1b943138ba2815703043d7409f928a0b241c04083917224c2032c8b9127500ce24f8a9e80472ec42e38ba500ca00cc041802317622e845d2806510fe148c5cf8ba90eae2eb4485894d0a2a0e645d1809f02ea2ebc2818b9d062200dc1a98346813f10c40668606810701945d2803300ca2e845d485150eae3fcc8108ed717622e9443f8523004636dc52a8dc91ba6387c1e38795173e2e8c70486271c2e1ef47168e430f86027c6a183590ede2d047098a8916b629345d68623129a242c7b48eed1df21f140ba8baf1f7614ac22280ab1e523c3c26e8bc10fbe3cfc0414175974a19fc4a9894f18ca1d5c43f8523117217bc5468c590eca2c4c3198b6916c218bc36986c9049e26744cf88a90d860aec141893f090d027e5d1806517422ea428a87571762148c0118ba5175a254c04f845d088a2ebc2f78174813f2e8c7768bad1e7e008c4a68f6917422e94032887f175214543ab85231216254c4a78c650c463fcc8108ed717620e645cf84970a822e8404f8ba3174a2e7c2c583ee813f027c3754541975e14ac0558fbb1c3e36dc52a83c70f2a2e945d186270f7a382470b8e2d1c861f0c3e78f2909ba1f7452b8baf1b92374c5e88a7715e23d847a58bc11e1e3be45268b5b1512384c5a084a38bb61dba24cc431019a237c5bd43ef98b22ad459888b90a3a144457a80cd173a283420c84110502165c6228109010203aa1b7c6670b2d0cee4af82c5166d07e6205848480cb2ec42e38b9d00ca008c5d8841501820e6447e894d175901965d885c71c9636dc52a8dc91ba6176c3b78b41174a387c1e38e191c5a) (ReplayFast.packedGroup 6 0xfec55a88b90ac2232c2a586ff02a228e2186c6eb175a21bc404841f03c60c3437f89710a962ad2586c31b17112c1e3508bb10b962ea43078b9c96072ec42fa8a9c83631934301413183b204c40d8408393fe020a57ccbaf0e0e2adc1204af58d1a02040714af3973a039c074803912b92b7655b82868bf32a542fc4ad7829e28f45cf4215851a0a0410a4abf8cfe262a54ecbb11962159254dcb9f0e96196a544c38b1289022e5ce842d01160ae20f3c5db03cd28d651a8739173d021609a812d0109014615b80508f331e646ef83c714aa24ee6db8db517fe3782445c4151275113e2278baa87cb0f945cf485198322eaa298c53110a121e6188888a8c6b18d45cf429590f22eaa07cc0f90529267e008899e8a5314a45cf4a7d98da121a0d7c1af1745033e61180ce94d725345e74a5f9662302a36ec2130db912666038498821304245ce4a3d86261692132c42504c928965128b9c886f10dc5d546e7895e2eaa26cc52315ad0c3e5d884d90dd50b2e54d8ba4815f0c3c1654079815e01e20e2cba5038a1b9a35bc3270d6d26ae4468bdc892f116424b470d92a6109a007c00f0e19045e08b8f528de326ac37845858b0a2c1200dc01b00320792519c021003a0792513c7430b4d288602b8824943f2ebc7dd8c8e86d72d945d5403586d600d41b041a5834a2e7a50ac50f0ab615a22d8c86f0b6127ce0688f5d1ebe188c795880e93ab143c3964771858e193a0f3c771134d06560f38194912f112c44b45638f8215721cec2e7077508d61778824822f3d5431b839c822b18cc34e8562821f010c23240a9822e0454087855880cf02a40338116846708cc11a8934903f041440f48c18886172c19288c0852b1c4c14a42ef859e0bba4e4cbf9039927162088400821b1b2408686d48de31bc458242cb85e60b2a474c74d11d121364268ba2937b2ad42bf49ab98ae191c58249a79b922e845cf8db50c8e312202fc05f0955268e4de89c517791cb643786ea8c1f0304538446f8c1e204c39686231e550d9e1b382b885bb2ebc15c82dd08dd19060408a1f0c810b5e17382d70a962b2c5d749a180fe0efa49ecb9d03b22094216808b80fe28f203cc08b00f123ee03e8a3c8d172e944408a28889f181422740ef836a03bc15d44cf956a133a2c0cbaf11f62be42b08580867f1a2c49e833e92af1554467820b12ad14e6140853888e30ad4238899f94862bb2378c7931742372c6e986f0933b384c5d28e2f12ed255e1408c9e90a30adc4d6885092a32e7417a872687ff134450b83fe835b2afc55e81ac92972dc45d7494588220c5a49fcab7154114365d78ba301de143249dca0d08220f720cdc6ff033524de0b68bb692471efc485cba512ee38bc481ce091c251d167108744835706ac5cf48fd89fa28845c683ef01e123ce22e844518c123be22a8c66919b2eac4ad88429197106c5ce439f9746198c5f041f1972e058c5cf41e9975a285c1cf41e59bbe37840f88b9f0c8e2e840f481e48893112429b44f589ea286a460c4ef143520565d68a170f8f2eb44378ba50cfe21523a8cb7701fa0ada347c4f7102a3fa22f4cbad042217a20a7c325029d1a2e141893f067d18265658082829f053c5d843678ab20bc425a43658b861a3a0a7c14f17461f245d2414f829e08ae2448bac829f053c5ce41b9854618220a7c14f03722e8c3a8414f829e146c22585c302fa138c2768bad0e9a0d9c24b8abf1746219434e83650f8e22b447783990d462c8c6208897037214a411584d10c96233443c422b974a23bc1728865175a08ac543822d17ba1a2a1b2c367029e112c24b85c30e9a2e8c43286a312021a6428d817d09c613b455f84e50c162374217841b172613ac17a8291161617d402488a1004e23bc4568adc80eb0d9403a8360916308dc44847098bf61c22058c0b1004d1c764408c9888c71a845cb414f973a053c5d684628e23285c42a44639746109c5d78b310e0e21940dc88b91596152c3a68ba511021f2438e414f9762170c5d68399129a2e245d6894d1762170c1cc860b09a2253c4a9874b0d1e2ebc5d18b310e0e21940dc851b11722b2c2a5845d0e222e9437587c9130219fc2318787029d227e26e87dc9117105421f8316855b0ab41a848559312120a36ec21f038a1b72426c663039d1f6e43287070cb9167e148859e8ecb199c07a46d390ea1812345c3e50a0918d65d78ba317c21c1c5988667037a090456345359b96374a0dccbb116e606e21f2c9b30a6906e622a8b9d064a0fbc1f2851b037213b43b241b9974621941f28b85175a0c941f785a50e9a2ebc55b87071526196c5d18baf166206f42a5824111622b1c33a81b50cce213442a87d50b2604fc0dc86d287cb2e741f7888b113e2a745b08a9316d20f92294cba30e02197410d856e87cb2e8c4328325112e2eb428d8abd0e9a2e94440867f0f9214a41c5839516121a2c26883e509a20e541c58ba50f9219fc44086a30d3a192c47e43e58182192c47e82bd0c3a214431a8a4b11aa08541f2854e8d172eb41cb839510ca08ac3e382bd0c3a0ad4465865a8a532e8c5d287c9175a19fc440842710ca0c9444b851b157a1d341b3860b09a210ac2178497172614a45d18ba50f9222045d6842710ca1a8c34e8a7111ba106c345855b04fa23cc460468b975a2e9433f86e9134a10e448c8b0f046e))) (q (q (ReplayFast.packedGroup 6 0xd643c947c59c32385453d47ab974a387c3138b648d2b2eac4e989b10d29118e5b984628ee71e5470c8aea8263140c09847719c3238b44bb474587fa10cc5d6473b9c3e2e943ca87bd15d6189c7058e168e732cf415c46d3828204a235cc281144905d639d81748d633eec3ef8a57117a287a348c6b1173d1a261928b8082eb05d43a2466f8b8e183a329c329138a2ea2322c93512660b9c470463f96622faa10fc213043e135a2dfc3250b7e1912309c67f142e194a2e7cbdf1761155e5ce885311f514d63e4886316a114ae33f8970831b06345d2450d9746199c5f0447d91a20f72239c2b70df619ba212ca2f174615843ea884c862f105418b43db88ce0bcc59a4361942e17ca009c0150026171c61742d18cfe1a42079cb9f01e6035c565861d15350b36146886504e90a2e21880cd07161012135c0f10b9e0552133c3990ad107ee4e4833683cf3bb45d480470f9e303452641d9856a1934015899e834b14d462b40fb975203ea085cba11b92191c5b64105933a317a06dc21d04261ae206cc8cb11b9031e5d281c511061b4a051c2c116ed022e0f3877a80c31dc408b405f96463d4a023c7c51dda3be2019c871151100465d18ba50066350c1ac8b050a1a31bc5ce8db7173e34cc145876f1b922ea435b8ba9041217d400a8871175a00cc6a18359160a17d4023839517521d4c0358bad0066350c1ac8b050a1a2e746db8b9f00222df46378d330e72355c06c828117523564145876f1b92143c29085830aae31ec03084c1098a017c0d285910146046a023cdb7173e14345be8c6f173a34cc39c828b0ede37245d4804700b619fc04585c716862372045c885142e099c12e88770b9231ec0ec813b0a42075a02dc3950be9011e5d480331a860d646db8b050a1a31bc5cf8b7d04122e74699828b0ede372439c8d570d461a8434c869d0d6e17d421f800306422a345d7805b01b2036c023875280b7301c46e404795822e7c168882504ce0472019c03304ce0f6a019c5db160a14346378db706c237243b78bcd173e00440238b050a1a31bc6db83611b921dbc5e68b9f00b600445d488df16fa006c519891517462e943e886a110fe377c6f0863f03f607d42878b7317d2094c5ce826b04d2219c4b385f5175a19fc4d580330b22162c2a884390ea622443fd87fd05060b9c00382cd13722eec5b58425011500ce5b986a117d2219c3ab887f072a26ac33f82f3173a377c6f0863f122a1d4c17380330ee61b0441a88910ff61ff414186e90c2626e408283af16d500ce5ce8543021a051c08589d90dd211f41d78baf175616dc01940478d122e8c1048a470bea171c06389150f56377c5d6852b07160e645d5847307fa232c5d48047004e105c14a8199032e1f5a295c52b17511f5e17387d6948f0e546038bb917511f4650b8bac86c30d84344cba911bd0d865d48b9f173a1a242fa80fb85e61484588405b80b60f6a036c4311495016e02d80fb0bea01b424b8ba881f7016c07d8ba9173a09ac1158a89175503ee5d484310a4617d417983610bea0e5407d8c0707f1155e25a84b1175a02c643787d080b7016c0238ba880b72e7c5ce802b0162016a254c38b0951004600883a70a1a176c63741d581fe0752008c01107b72df42ed8b0480232eb45cb801100b70c9c5d4401180b62e5c008845d08aa11145d7873d148e0af42af855707f62e8c5d285830bde2e741ed8b70948f214c5ce473d96e6291a30bc73d0c2d2e5e22c85f491d70ca447888eb17512df6725805318692dc65d5841f10a12db66e98c5696b7014c5ad46598cb22eba57ac45d08aa2a82286cba31c12069c2864a0d9756141c5068af483f310640fc4abf893e2b620eec31303b9272e07988891396285c55f46c1911219fc36048ab919222ac5be418d911206325b2ce2d1c852d5e5d8838b0afa0e245814b538ac224fa523c8f113791b165d188b5148e1b122f9c8890be52d4643a8860920f2d2c483402385ce008a5a4cab517d92d0e0608b9c85db0bb45d04711910219fc3884b398cfe285c11b4b33974a220433f8210955b2e840a082ed8a420cda167c2cf05d929d602781470f1629d2336cad3155a2a9a32cc659188e19b2591c9a31ea907762768a0e821f2e840ee810e963321bc37646f788d61bda583cacb0c4121365d188651099281e5038bae8e7b3174499466f8e7a19ba51cc70715351b0626b89d50d81182630e8608826f2e7c09b885692e31a2c5f38a288313224421d8189057502f605e802d133d256633f8a1711021a8436749078f722f640f2409986221912029cba31c12014a047c099011d176614285d890af2e7c3a18959120d212632782c3022d206e5cf8baf0e0e2adc57c85fd102d1d1e2fd887f04e51ab61048b428c7721bc18745cb91222e8a286cba51c3e189c5cd44d5976217d426a415182a2172c356832517510cb6208808a861b1d1c37d881b0add05462e58bb1175e2c1c0a88ab517562e8c34c8baf0d3a15845ce88b91662152c099800f033b10fc35b8ba882a32c1c5d58baf11722ad45d18b3102a21bfc518854a82a3215c5838bab10922ebc5d18b310d422e7455a88b90a1a1a640a886a3175223745bb888a82a31a8434e8b9d160e2eac5d8839908aa172c5d78ba510ae21243518ba31662260431d830d175e2cc41cc85cb033a08241058669065a) (ReplayFast.packedGroup 6 0x3b5c4cf8ee11e963bd47b08c4d14a23ccc7a38f5d01a229dc5b88ff311fe3f847f184c903422d0c49e4103973a2eb40818b3112962ad445c88d118c204cc37f8ae302ce2e7a0b4cb31117223444ff894d113607244c3416797521adc0b38397072a10fc4138165109d059e5d4870d16ee122445c8b31156a059c554879104b20ab45bb814d02d20e6c20f8003111623743aa884f10a50ab65508b6909b22b6c390835503aa1d5446e80d9082a189459c8af683ab19fc396868a82cf148422a8167064a180c375872d0a56182c279858b0b222d4421581de82072e745d5810316e6069e5d4860e82072ea42908b970f922e745d5838b099a2e6c54e85770af6104455a804f0db602d415684530d7a10c42bf81f1050218e408381a705720bc41b1837b06f2040c5aa81d48db72eb433f88810f922e745d5838b099a2e6c5d486b7172e104455a881508b2116c3aa882716460ffc23988f113b2256436d8aa1148a20ec0a68a7f00a6325240acbad11022ea45cb87c9173a2eac1c58ab50dd618ec599860f11e21a8440a8aa1148a053453f4b97973a2eb45d5838b153a145c22a86eb0c7616445cb4b9b973e219438381b5102d2e661928944972f1f24027867f01621a2c3c58ba916e30304192838b14e226fc231817d08562e7c5aa81d0962b2c5412080ee96d71b5c3674b59884619dc21c41fb809e148c3c881fa902f2ebc5cf874d156e1c1c57c8816934f2e7c6da87b9134d13e627c853c8f5f2ea418883710f5d2d4602781470f16074232fc65f056d2d065b08150967b202c799485d9ba621723bfc283038908be5cf877f045d225e19285c3112d0d1e26e8346967304fc20f4603864a180a59acc4d0ee52cb619182d8873b19642ad839c9647214c53848fb91e223ea583cab50ac22a821a3c3470d6110d62a08366855b164421a82ac85c3259c5d5842100fa0b82582c2b30f25267e770895a82af055c0a9855c8cf7310c33d43098612325a4adc771133d0c26704894883772ebc598895b061215840dd449382ce124a170cbab05c215f41dd4afd82c6171413d86031537082c104864c881b0e2c2068cae95172eb479f86231e8e3d847ae8cac945b2e843d18614915722ac7e14793962e28b43c94a7b8c3e26a2527c94d082d29362c8858b1775291e5bb8af6948b1d7455047119dc21c4251ccb07175d28d61058a408ed33b8c3b44a1f82a624d2508c5fb110209ba4fcc4ad185612c24ecca170d42220458f49d383da09c24e8c14f0d6e2e7a02ec52100b9195e5658b5f165a281432b48f7816623da35cc6b9173913362ad8a9c83df07bc26649c99fc229947f1495f92be2ea24e2c9d10d8d26e62ed810b1b6d269e63b89488f8b37243e2499f8f2627424bbc6530dc9259e05e82b492530c9428d8774922b0a34432827091d3061401f438782661c1c5d7857d070d005e5d48017002a21c407d48bd865223a22edc5db18ae2d0459284a2893b0334151826e85bb127416e41fb83f62e82378ce0917461dac37886271c4225222b1c61f0ac522ae56788491eb901765d0804d0546017242ecc5714460d6242cca1113fa27e2428c9491446194a204cacb08110c765cf8acb0639172650b85c8848708fc12189348fb71f6c5cf481f8946252218ec61d06391f8645c89ff12710156714835280830154020435986b2315c5a08b2518ed1f5e598856118c11f163e88dd31682042c6db8c768f332ebc5cf8b1b15c61e5630e8560820b294c08243db8f960f6a1dac7d107691e4e7888bc08ee73c445e146c79e221b1a023ca4f008d1dc65278efa8e7729340234711949a3bea378ce4118691b763cc8e168da71e6470c46c58f321e521e3c3c71c2d1ab61e38e188d2b0f1c3ca4653946a1dea2edc5db15f918fe2ed879286b30d6457e430d8fc20c32312c41110a1184e45582b68b0b291436245578e222eb2294c695175911ce00a855688db2fcc239428b8b8e0a2a028cb1300a1114e478865287df18fc5d543bd8c262eb2009c20b00250c5e1888316862b2ce45d641a7903e2e720a8cb2d0779040622986ac817b0c5405e40f9820203e2098c1610da5014e36e8ba4808b2d0c0a88b73008a054442c884b10ba0fbc0298ba9173e2ec455e841514e20c4446e8bab07320e5c5d680bd089a04c4294835a8263196c099800e80a72ea40228db514aa0f1c5cf810b0ee62ec45c28d4306b2269c3e281a708d901165d88053008a04c46e4879917522e146a183590f26042c3eb4131808a37243cc805317622ea45c28d4306b21612029cb7302a101160a88b73117a216442583ef00a60a04512808117622e940228d431a66176c3c98163006e1bc41da862518f604c45d78707039e2a2c5d5855b071619a454e40538bb61e4c1e3873b1c3e2e943b8805282a3054445ec5db0f260f1c2c2cb050fad054645e8585176221940a8869988c62e920a8c74d174a1c740a886990d3a2ea42e380c102c61adc188844d058208245bb88e90ac21b4c5d748fb942e29fc4fc48e1925624a432d45858bb61e4c1e38db50b0a1f5a144cbab0e820c2414482b6917b176c3c983c71b92374c37887d79c321dcc3d5805380a611b23eacbad13622324282435b8c3e24ac4938294808b01142e3835b0bbe0e54334431d973e219451c410595d604145ac4045805a05ec18e80448fa3)) (q (ReplayFast.packedGroup 6 0x49643281250272238a0d7cb1306fd056637281539dc60d2a010c021003e257a091c123024a2cda02dcba51c3e189c02d4151975610ec074404180822ec20a6cb3f03c9045e5d286271c3e310c714830880bb0564285404197522e740208b9f0e9a2c6c09f8ab710ca1c1c32e82ab00ba143c5d28463018229c45d58b31175a1c342b08409043a10ec5d58b310e0e1c342b08409174a21942b781af0476091c08b8955083e0c340ef41178ac221943a8830d0a11031e502815080b738243a4404180822ea45ce805b1756183a053c2131801016e5ce80c100ba01045d6870d022e22e45d28881173a2ea435b852103c2143c31f8a71029a016c46e80d9014e22e45988ab5174a143c5ce80110e0e29f44798a5915c6031c25f8b4f028e12c417985f4814f029c17c85db18ae36dc6e98a7d1b9617bc06340a780ba01045d6811711722e745d48a7100b6036455a815304d23ca45d290210c4619fc76b88810c7e1a5470f86270f7a14847768f691f9e143c770899f014e3bd422a8897064a053c79f8fb90c1636dc7a585db1ec21ab4578892314ee1cec7ec84dd1fd61f7c52b880711fa1ccc7f38fd51f862b3c7ae8f471e6631341a78234814f01045d4805b01b2237402e850f175a2e9444081170e1a2e74538814d11722cc433f8ab50a42029c6db870714fa31844798a59018e014c25f8b4f028e2e3c25888a90d860bdc15d824703bd029e7f98b9d175201045388f2900ba2eb45d290210cfe045c76b88810c7e1a5470f86270f7a3bb42ed86ad12161f0c311899f0e7613743ef8ee1174a1adc2908f690a1e0974105825302c632744138f3f014e0d3c11a81d485f31ab44858b5a84d32cc43438a3708760dba0a9c15902a624ba11ac9411122071421c886884271b940abc8f90ca5016e02e8b9d17521adc02d414d91722ad40a6875d0736158420f8b7701fa1b9c0ab81fb91920aec0ecc05314bd045e0208ba9173a1adc02e8b43173a0c44104844c821f2d845b4833e81a33f847f18697146e299436b40a79e7e256c7998f4b1516029a020cba50d4201044788ab504562eac5b9805d0a1e2e7444082811752034422a8bad021e01745d680d108aa2ea41158b9d05022eac0278783071610445cc832512b20974105820904d2076424988210469043e414825d1686082c10481d914ea2bf41c882f308ae043c40481c509de0b9c43785b10ff2055c1098536821f20d417c40d180ba2dcc3508041110223c455a850f1fe607ec0208ed700ba2dcc3508ab100223b847768ef5175214841158f2b0c7e1a546db85db0d5a2bac48587c316b61cec26e899f0a1e2e74440828103e22eac7e7804f029a1e0c3ae8639175a285c33f8a7f204210440688ba9173a2eac1c588df128903464ec89591e7e2a0c7a5886f0fce12a47dc810f022e30a47b08a5111fe29dc0688f5d1e8e3ccc626895f018220820fdc82904ba2a8c550886703f6051c5d68809038a2d143fd833f0a262c1c09f862d0b0a24d2087c25d021d0d568108c2c808301741158bab173a2ea42d08421006e0a040208b43041211c218ec5a112cd0b265198c7a855b267c473425988aa28f2117ca7f0cbd084e4e786208343218c43a88310d7d067653f831482af056450f405d80ba2e92081c45d061d01765d68ab5173a01742228103166222e45c581a1072e0e64373819d00ba11145d6810317162cc455a8a4902ae28c4517805d03422eb40818131087e0af43ce4157973e21943a6815703b5067610981310339084e5cf88650e9a1c1c2048157018219740798ac7043a26c411d829501d214143a884d10582192c4388ba883b703cc2b080f58cc603a44d880f4834301742228bad02062e2c59887c9156a1cb40d08213034201742228bad02062a74248857916de16445c5813103b62ea2109cb9f10ca1d343838409109a055c2d580ef048e08ec5d481df973a1f24060874d11722ad424488dd01b21054063893915ce0ca440c82c90c15076e2228b930f922e7429084970d6e214c15a82bf0912237406c840b03be031c3ae8ae702c62d420eacee10f9e13745bc87930fba3d2c4a140c7882a22e45988ab516ee2bdc09f841f1116031c52f41a180ba2eb40818b9d175229240b38a9d0922122424b8a3102621adc42982b511ba036415f84150ac22ddc09f8af682cf2e7c43280f30849040e02e844517562e2a063c21314c6297441988b916621f240298875110616cc2838b41018d03a633189530ce101765d6805d173a040c5d480e908ba28bc518852107160e643738395072e22e459887c911021c343ce8b1316ee0e6c15e8ba7063a10fc0b281410d0a111c4e784b313f2014c437875a81d328c451784890e1a1e745bb813f0182237406c841515ed01760818a31145e117479f8b9d175a1f2455a8bab0716104431d84cd1752059c5cf88650e9a1c1c32081570182196c4c08bfb036a03cc11782bb11ba00e42038a7f000e03a42ab825700ba10b20b3cba91756382422e8e1f061e16442c5838b153a18ec79590211f721f245ce88810cfe075459980b1118610e459b860f0c7e0f1c3138b650d2a1ef40f0878b1b96374c62b8e131c520d4c3df81e709ba28c45178b130cfe22045d485211dda15ec5ce84111f9e013c5b98a1708c607c46db8b510c72128c0ed8b55109225243d787dd192e) (ReplayFast.packedGroup 6 0x3cfc1bb80f31b6a29540708d4306b21ab43d580452042189c70f86231ed2002c5d784450a823bb43e784dd0d622c5c70481251c2631ec02a8e290566325c699801c81e7038420a8bad00ea2e945cf88650182171c3a6867f11021f244378ba911ba0c444aa83fd09a217a4359898f0aba2af2070cb85175102d635b84310546058c1408c9c8147148421a4075975219bc5d54041989a05d465040178d9e1b5c15d401391a2261a005cbb10b8e005c5f28bad174a19fc03a801309121c3400587c911722ad45d4852101e61adc5988bb1008203d405188f516ee158416086ff16ba10fc6308a59028e02d41fc84bf09a21e1c4fc40a389122f94208839b11962e9433f88810e1a1f2445c8ab516622ec457b889d1272028c632894f16f6165c26884331316064c14c819b0df216b452c40a3974a19fc44088b9156a222c59988b9156a16bc4458993132e1be44c58750802f2ec42e38017174a220403a8bad00261224386800b01e62ea435b8bb100820dbc06083fb01462e9433f888109121c343e48ab517620ff41fd839b0e8a13444aa843f0d3a04d4160879d0ac20d2c0fd87508147028c21f4017975a2ec407a8c2317520134218800b174a1f24009807511722ad429080f30d6e2cc4200894d13fe23c40e48369002e24e4622854f058e160c07040f597522ec407986b7002e177a005c0fb00262eb45d290210c7e1a543138e1f0f7a1f2403a8ed7175203cc0f08bb11fe6002c3a687570ebe36dc6e583a709461ab462187ab00aa1f0c38684891102158477681d90b8e3b5c70f8e291b96128c5d2862716863da431181e114e23ca41cd8b371e7e0c240ea40e191722ad4598889d039203d40e980e1167d03d607083dc801703045d68bb100ea2e9419480130b8e22e455a80f317521adc005848906420ca45d288b9156a2cc4465841107c60f7c44e8939073603d44198891111610ec123894f0b2e1fec3ff8a591462043c1a740f5913a2e9433f88810f9222e455a8b31176207143618439016a014c4c3845d0b9d002e07b8039188a282c1948ab511aa2eb433f888109121c3419087c90a422ec402088dd12aa0e5c21f882702ca0b040a080fd05ee08cc255886f0aa210e43428891067e065c0c58a1916d2002c56a80f5026903f607e81af0ea103de5d280fb175a004c244870d06521f2445c80f317522cc45d880f7175a004c2448ba50f922ea407986b71762174446e843f01e62ec40098b310502212c49b800e81ef0a04583816d0d3a2e9c2e3860f11ba255407b8a0c816b11145c78481134901d65d68ba500ea285c0b080b507ee0dfa0b0cba501e601d4350828111022eb433f8a171762042408685c7008101d65d885c701822ea41888bad1762004c5d2888100822e1420a80f30d6e0ff446e844d0e8a13444aa82c1162604d43ea87c9006e2cc41408c931921004e5d281610d422eb450b80f317521adc5b98bb1050207c400985c7008217cc00b81b8802722040b08ba90d422eb433f85c916e607c40798281142e14845d584110c7201d4440816117521a845d6867f0b922dcc0f880f305022eac0098bb080eb09944ac804107ea0fb41fb80750351004e15185c700262ab401941d380321044412842d01ea11cc15a416181822ec45d58ba90b8e29c209ac67f0da103d60b0814103a503ce5d885c7173e2e942318b9f01f61d341c88ba501820dec5d48b1b00722eb45d880f312aa0e5c1ca81db05a22da45b08b9f10ca2adc383874d05562cc45d281350f921f6c5d88817088a22041a28ba5110219fc5cf8865055612fc10e8261158e092c21d823b142603d4292434594b222dc15d8891041e0712168c8bd127e1c3457782b50145076e5988b9f156e2194383874d0556076a07acb8f068903ce5cf8865156e1c1c3a682ab166204d43e480c10fb62ec446e80d9082a23cc07988b901ea15843cc8a59097e0874563843b052a091c11d841f04322d741948b8f0c161344168439197622eac2e3837b974a2ec45d48b9f0182118c538436391961054304434f96261c720ccc19914410976563897a81f703ec12cc5c3176103ee5d68ba50f920dec5988ba9029e2e7c12e88b901f622041928bb104b22ad4029870d13a212241a7804101820e4460786ff07362ddc5d6804109122e94440867f16620e4460786ff06c61a74589841f0d5e222c46483fd057613441a586ca873726d433386e707de255406c4391910228bc5188b1308661d145bd862484b3053c12c8b9e81f72ea41bd814f173e27441928bb101f6177a1bdcba5175a2eac5d4837b069e285c1bfc04104c90dee1928a8917610de64e8832515ae117c230436f88220e2c59084030d4610ca1b1c133174a10cc30587ea869f183c5d8434b83161acc46a40538e0a014c3104135826a1d921a2cba50f921dfa109c2130982044a0e8c1d108ca051c2fd8a28865b2e9459d8836861b2e7c30f88d884d30e7433542658d4215c212ec8971761094e1cb843f10e22bb2098c209026101565d28e1f0c4e01520d4c1a910420ae211ac86f1211084e08984c50fa5034634b89c9068a03420ddcbaf119a2eac45c8b3113fe2ad42b081bb08f9031e5b180c683cb13cc132414d8f722d2c0a641df891611a42b5401d8e6e214200cc01f003a00645ce80b5065905d601088f902e9055e4a0802102ad))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2c42d8b7d0cc60d145b640a3975e121411a84b4803f002c5d4832b0b8e010455e80c1111e2e943138e091c3e05947258ed71792237c1048eed175a19bc5d586231e523da42908fcf1e7e36d452a83c70f56317c0f38b7909ba1f740d28bad1752002c3378bab0c463cfc7948ba50c4e382470f81651c960cac76b8bc91b6a29541e387ab18be079c26e87dd0b8e010455e80c1111e237c104850f1dda3da47e78b3102021c1c45c8d3311e6176c5be80751dc2239c77a8af10e5e0d2c2a8843f04a60af401f8039069e3ccc0ac8f471fe62b44574880301be350c0748db5091a028c7f5801f1582072439984f71f8a204c40786530dca30044a0890710ae0d52074cc1314722a5c5498a871532158449a82e5135603a412f82b0834b2ebc7dd8445091a295c3f783770aa210fc1298541007e00e41b3801f058a06944738af117063fac0e487310e663fcc27b80df1f86350c56883591e8e2df47998ee11dea31341348941045508d611a84b0834b36d452a8793162e2df44a0890710ae06921bbc48d088a03042e388df12022eb43378bab0c463ca47b48fcf1e7e23745dc860b0832350c217835916fa01d44738af106df2e0c7f58369972607245dd873109ca3fca1aacdcb0789037e34480df11ed0d3e7258a2b189a1b940108941166e23e408c865311ee350a1a5ced71dc23bd45d588b90e0e2cc44808bad0c463ca47b488dd01b2182c20c885b085e198c53e8c6117260e045dd8c4d09ca3fcc0ac404180162e943138e091c3e05947258ba906563b5c5e4820b0412143c7768bad0cde2eac3118f290182171c7b48fcf1e7e05f40b1817b14863fcc5cf8db500da10fc24b8abd14aa350c06c82e7078e0d6430087ab16fa2d6c023807509ba062c4738af10e5e01044a9841f068e0d2a020cbad1752002c3378bab0c463cfc7948e0902c636d452a83c70f5605ec0368d4306b22d6c7768b7d00ea239c5d286271c3e0594725832b1dae2f2402384dd03163da4578872f02fa2e7c55e80c10b8e082421f80d90416290c24b82e70c0223740018ff31f9e0d2c76b8ee11dea2eb45d586231c123ca4598885b0b5e05646998663136219241a2804086972ebc7dd848d06a90d1e76b8ee11dea2eb45d586231e523da4080815914fa313407c8b36868b2a346e5432b91be082406085c7001a1132029cafb00a50c8e52688d285f327942dd41e58ac22eba0e4c13103c905667e78f3f00ea239c578872f1e663d1c0e44153931e1acc330414d91622c02042ce1f02a605643728ac1010a0532170c1b5103505360a6894885bf2fcc15b81e309ad0b764d685d285a328044368ae485632e7c302886b08d619720e9c57d06ea2a720e4c1c915a23ee4574848d03a5072679f8bad1f9e3d1c0c98af11706200c0e481bc85333f3c1588b831006053c07881250e623fac7f68fe11fc61a1c7ea84cb1f8621240d74237973e2ebc55b8707051a09444ae82ab099a18744eb8237038722bc45a8bf31122070a11bcbaf156e1c1c571862108ba28c45178561032a1cb4077ca7f0cfa08dc07742699456313437289a7067505661ac8e13174a387c04486270ca60562115c8571b95074e3f781d283933f3c7f58fed1fc23f8c3438fd5099622aa00ecb9f03922b14302400b801600741154265975e140c16e41db8a4218e2005c1db173e002c130cbab175e2ea45d886b70b8e2d5a11dc1c5115212f45c741fb801a2eac1ba82e081ef247407b41f1867e08620f7ca2316d906f60a781bc83cb049407841dd864625b20eac4b1027607520edc01d0d3107665d5807f07a612520eac2b9079a0b7a0e9c14f1fd606f60de80f083932e7c1f287010dee1a420dec7310249065e7e1819681ef03dc15d41b98ec23d7c26d41af9eba1d9a0d4ca770fe1065e53b8fda83273d347b1418b9e961f920bac6c50f79059652987bc82c31b14575415f94a62baa0a7d0210f1d04c681084fc824b40845c6410f81021782029c053175d04061cd8baa81fb06f413440fb89522ec2074c0e9175503de2b18b9e81af035c07689ca81eb110c0ee40f38b6a0792070c32b11d102f627d81ee816b05ac080400d801a02f203acb051751007600e8bb0808b2af446340298ff61ff42cb401d8b8e030479f800b175e00745d486b7005201145d4886f175a2e9433f87c9110210e4599801d00162ebc41c815f18f634cc03a801d03c2315c1da8d43016a007203ac63f11522cdc5388f29112e3fcc79f8ed700ea188c7b48eed00a900a60148131087d00a65388f291a662e943138e1f0c7e1a543de800b175e11142a0801d112e3fcc0228ed7091a3f3c0f08bad00ea188c7b48fbb20421bac70483c70f561f0c0148125067631ec776805518ae0ed405a8d42805318fc6db80110bb60be401440459752007435b831100162ebc2e380c10262113200ecba900162ebc2228ba5173e03042e38a711e5201d40a78ff3003a3b5c5d68db51ed23cfc77680e11dda3cfc5cf814f1fe62eb45d285c711021f24311886f166622a402240e18a8204947948a550c460cec2ed8055a0422e943138e1f0d2a1ef435687ab0f861f3c26e86b1162e2de402a8902808b2cdc76b9021174a189c70f8db514aa1a543de8f691c120f1c2ed87ab1c261f0c02a87cf068d00765d28b9f0b8e03045d48bad00ea29c479483791fe6) (ReplayFast.packedGroup 6 0x23c404285b7166227fc45f87e1128e17fc53e8693057603e415b408580762ea41058a43041205ec21f88df104e2eac795803307120bbc6a18fb91dda3cfc0058e0902c636d452a83c70f562e943138e1f02ca392c62f87bf1dae1cec0be8d330bb62df47708771138a267c0c5801f175a3fcc33f8a171f9e2ea477a80e91e663d1c0c98a510532203c0428fe11fc61a1c12584cb0676029a042c7ef029e03c409287311fd62e0c1d08f531eaa18dc4e389c1055e029a02acbaf015e0b645d588f1157a25342db89ff117e0dac2ff893104320a544d982b710661fb438080f90e2621ac436876305be1b7c341888d0b62097c227403b82c62e7c3838ab71752082c521849705ce08240bd843f00060944131817f175a2e9433f850f003e285c18e80af175616dc59889470b022b8c3108a3104960b7415d882f043a00ec332401f9f9e2ea479f8bad0016392c7b4866f0b8e03045d58f291c12188c776801f0de60a04142827f1b6a29541e3815f00aa29e424e8ba51c3e1eac1528d430c4e317c1ac87bf03ce384c26e80890fba01d44738af10e5e02141cc88dd082a102c76b81f71a663b843f78ef501d23ccc7a38ad115d23fac0e487310e663fcc7f3832508aa3f541b48b46810b2eb45d4800b0cde2eac3118f3f1e52392c70485c70182007c37982811b6a29541e380550f56317c776849d1a860d64709808900ea239c0af87bf03ce13743ee8f6915e21cbc5d2867f14f20a9413f82851f9e055c5d68ba9001619bc5d586231e7e3ca470485c70182007c37982811b6a29541e380550f56057c7258c5f0f7e079c26e87dd093a350c1ac8e1301122e943138e1f173e09fc142828d1dda3da44e98b31073e34cc0ac8ba9001619bc5d585c7018201545d2801f0de60a045cf8d33051a0e7c55b89d31c123bb453c82a5093a350c5d686231e7e3ca46da8a55078e1eac0af8e4b18be1efc0f384dd0fba0d64709808900ea239c7b48af10e5e19fc2fd827f050a3f3c188841512020ff40fb84d10fde054c5d58b310c463ca46da8a55078e1eac62f83591c26022403a88e715e22e943138b9f1f9e22e40428bab11722e7c3a18aff11c20a52042cdcb094602147998f4715a2021c57480f5034b3fac7f981bc82b33b5c45c88f31dc2021c77a80e902b23fcc192892909ca240452681de82af2ebc7dd8445091a2e0c0d48feb037a3fcc19284e51202293453684851632247c0a3897081d328ac62681570dc9037e7dc8916810f2e7c5718795151d01560058e090b8e030400f86f3050236d452a83c702be2e7c1468eed175a2ea43378bab0c463ca479f8e4b02fa05fc0bb817b1fe610fc46e80d9082a3b5c55e8bc90bb6384c4ce8c5f03ce13743ee8055117201043008953083e2e9404487cb068d015600585c70182007c37982811b6a2ea40bb817b087e23742ed84151dae05f47f98a5504fe0a147768bad0cde2eac3118f291ed23cfc5d7844516de2e4c2c8838100a901065cf8415157a2eac59881010e0e22e442d85af0556180433189b110e615845638a5e803f3bb45d68ba9001619bc5d586231c123ca406085c71ed23f3c79f8e4b0416237c1958ba51c3e240476b862702ca2f24020888f003e12641cc8b7b1a86237421787d108320f1c0fb87ab18be079c26e87dd01be2ea400580c10b8e007c1cc88dd0832237c5bd842f01b219bc5d58bad12a6253c020888f174a19fc19589010416143c2908abd0bfa021c6da82810d6e2bec2fb882705e6125c1738601083e03a437d8b3114fa2d3c6308147100103a65d78485046a1122043cbad1752002c3378bab0c463cfc7948ba50c4e382470f81651c960cac76b8bc9003e12646a187d1078e1eac62f81e709ba1f7446f85c701822dec2178041111e24041cc88dd083207dc7768f691f9e0d645be807511ce2bc439787ef01d23bb40058ba906563b5c00f84991a860d645be8ee11dea2eb43378bab0c463cfc7948ba50c4e382470f81651c962f243e883c70f56317c0f384dd0fba237c2e380c116f610bc1cc80d912a6010444789010a1e3da459881010e0e22e469988f314fa0d3c63081591726021c7f940e9975e3eec222836e81bf2e7c00886b71dc201d42fb88271dea239c1798af10e5e1fbc0518381189a3ccc7a38ad115d23fac0e487311fe6154c49440a38b161ba40508536810f13ac494401f80160304020888f174a189c7048e1f02ca392c5d4832b1dae2f242e388df120208247768bad0cde2eac3118f291ed23f3c79f801f173e36dc008853b0d6e14e452a8d43087e0a941e3835911ba1eac5ad841903ce01d40fb84dd0316239c578872f0fde028c79f8ba9001619bc7948ba50c4e382470f81651c960cac76b8bc9003e36dc52a83c70f562e7c29d8d4306b22d6c0f384dd00223bb403a818b0b8e082435b843f0a1e082c413804101820a0457d808711ea23742fb80031dc23bd45d68bab0c463da4598810110b634cc331819b069e15840ac8c61112e3fca051cbaf1f760dda00fc00b0182010444785c717522e943138e091c3e0594725832b1dae2f245d6867f11be240410582090a1e3bb43378bab0c463ca42908f3f003e078429d82810d6e14e46a18afb0bee10fc41382a50fa2021c00182f311ba0f1c47a84190f56317c0f384dd0fba028c06085c711ba2e9446f866f1756)) (q (ReplayFast.packedGroup 6 0x17bc0e08877135a1f1c255405b854a028c4478bab00b6002c02185390a76005c55a8bab0e0e022202dc1db00223fcc0d8864d08ae13a42a982cf083a06640e889a507620ebc01e811105710046795800b1c963824021853b1a861f441e387ab18be003476b8011133e3b846db8043002e11647958bab1752237c1c482cf1f7234cc79f800b174a189c7048e1f02ca392c0068ed7179214ec6a187d1078e1eac62f873b09ba062c0f08ba900762eb46e581db0226322c02d880f19523ccc7a3819314a20a62046c08d06d9022600582a508b22ea4179803b111e007c00688f1174a143c2908bad11be125c1c489bf010a0b9c215886f0b62269425a8a390af6130a021c01708b22ea4179800300762ad45d58bad174a19fc287801f142e14845cf8707011225942fe8097009e010c026853101da28c45a781470962029c0ee845705ce1964385861f0c0e257457d40a780062eb44b285fd11e227bc5a94097974a00345cf803b156a005c5d4801f175a022404acbab0a1e000c4b285fd08b223c433f8521092e0e244f789f113ba0b9c16985ff09e223ec53e8b4f07b619643848439048e2242044cf2b00162e943138e091c3e0594725800d1dae2f246da8a55078e1eac62f873b09ba007c1048ba9041600ec5cf8657175a005c22c82f30146223c5d5867f0a1e148479f88df00660e2420889bf059e350c7dc842f08560d645be8ee1133e062c0538279050a0bd41c081f705b62b2404480431dda3bd46268f331e8e064c52880971fe61dd404a8537096221bc29f813b121207a415c887b111a268c4d040979f9e1fbc6da8b9f1e7e2eb414c814f101e03c460081250dca1cc44a48feb18ee2e0c6e583a10e862294482864e81132ea45d5800b11be26fc217803b002e116417980a30856029c13c82f50a4202243ba8097094102260538d331fe6035479f8f2b00162e943138e091c3e0594725800d1dae2f246da8a55078e1eac62f873b09ba2ea41058209175600cc6a1835916fa267c0c588df137e10ac217801707123ee400f803b173e195c5d6845905e6028c44788f10cfe143c50b852104f20a3414282f5070202bc2b0869b01120b6c32b88f1174a19fc43d8889111a1c24232832d03d62ef456e8a9110b102265418b3b168a016404440a7802e2ea45d583891f72104410582090066125c5cf8459001a2ad400f88f1174a143c5d6824d010a029c4d283b1080d02be24b82e707122e7c3838459156a2eb45d2867f0a420b5c32c80af0b62092c36f818d03a20c3444840d5802e2ea45d583891f722e7c22c803b156a002c3a7861d12ba029c1394017975217d435b8016815f051c176878d144d01663e982db0dc5005e00f82091752082c01d800d173e195c2fa8049057a2ad45d588f1175a2e9433f850f142e148446f803315de00e400b896512c227bc4f889dd14fe15842fe8aab0c2e08f423380f904b62634384889105761b0c3678b3b168a1b5a00bcf3f1e56002c5d286271c12387c0b28e4b001a3b5c5e48db514aa0f1c3d58c5f0e7613745d4820b04122eac0198d4306b22df44cf818b1dc2237c4df842b085e17d45778039007600fc208801f173e195c55a8bad11e2143c29080531f7202bc22e84550a8a3fcc06e85fb010a2cec5a2801705ce34cc01c8db5173e3cac76b8fcf1e7e2eb41dd805901aa24346ab86530dca32a47998f470326294414c87ef101e053c07881250e623fac5c183a100c22d2c4d48c74802f23c45d68ba50cfe285c26789350cb2279434988e504be087c00b40dd8a8a117401c8bab0822007c0058ba9007600345cf86570e0e17d40248ab511e22e942908bad18f203a414680dd05ce25cc33080fd0c8a0efc267826d08ca12940c782550a4e278c29981e9052e23ba074c039173e1c1c5d5800b18f20a3406e89730cc20eec232857703d60bd2057cba90a42007c0058ba51756104401d85f511be00fc0298fb9137e10ac2178aef00722e7c3838049111e2ad40538c79051a0a144b9866108ca07ac19182f4814f3cfc795800b174a189c7048e1f02ca392c0068ed7179236d452a83c70f56317c39d84dd1752082c1048bab0066350c1ac8b7d133e062c46f89bf085610bc00f803b173e195c4478ab5175a23c428785210bf6021459d8b45134a15ec2bb859f07020b6c3718d3301123fcc3ba8095171e071419f828313fa24ca044cd431b6a382470f8e4b12ee3b5c6da8d4306b22df47708ca91e663d1c0c98a510532203c7768c00810b17ec5d68ba50cfe285c1de814d1506084445488e505f1014e5d58bad088a15f44d283bd03d20bdc0ec855903a900361048ba90416259c0068baf072a02ba006c01f0412082c5d4831d12ce003401d850f17562cc45d6894d00062e9433f8a17018210fc24b8879082a02bc1738053050200dc57d8a0d02da153441789e513362152029cb31174a16dc5d6894d0cfe285c5cf85fd156e1c1c4a38ae30b021884518824b158e0b741468053057501562be89a503d224644be897912fe24b4366403b8416290c001817b104e058c5cf8bad174a19fc104850f003e2ea446f843f092e0b9c02a8ba90416290c24b82e702c62e7c104801f175a2adc01d894d12ca27bc4ee89eb1756273418e8a7c8077058c5cf8ab71752082c521849705ce000c5d68ba50cfe143c00f8a170076) (ReplayFast.packedGroup 6 0x365d78b311172021a005c00b001a007453c82a30bf6004400f85b7175a19fc50b80c118d61bcc5cf8017003a00340058c6b173e03043798011003e16dc5d6894d17521114026886f0e5a18ec58c8423072a0e5c02e843f04a6259c15e803913fe23c455e843700aa2fd4498404d8016003406086f3050a00746358b9f14f20a4415282a30bf62eb433f801f0022253450b8ba90a4225c458781e9028e0bdc4db89f9097212dc0fc80a9090a10ac51f8441070a23c455e89ff11aa0864026898b17e9005e5d78b310e0e2adc00b8085945e1eca02ec1410d0a11fc48f401d8022007c006817f02c605dc5fe817b173e0174006817702f6111400e843f0e5901765d78ab7173e2ebc3838bad129a002c060843f0de60b3431a8b290a1a1174396804583d20c5412e401d82ee05ec21f800b001a0304379827f050a2ff40b18b9f059a00445d6867f003e285c58782f7129a0c540f4891902fe16dc5d4852111e22af407b805d008a10ec3f68701042a1f2c32e861d056e11ac107822d145227344468b5f00390176222841506221014217842b090a12d42c58a4d06e213e201dc7330391005e5cf85fd175e2adc383828d12ba262c5f9856105c100465d2800b001a03043798281173e0a345d5838b175a007c50b867f002e25944b089f1153a156c2be8baf13ae004424e8a110bfa067c3f48cb71035005e00580c1001a0044508849d14f22eb433f86f305022e7c1468bab0716007c50b88f1157a00ec005800d01821bcc1408b9f1752004455e8a79054a284424e8bad0cfe09fc142828d17560e2c00f8a170a420c444df842b00ba0b0422d81410d0a18ec0998971077a054c17b814d095612c43e68a15149a1214261809b175e19ac5a88a2f002d01765d585a1001603043798281173e2af4146838b063a07ec15f8baf099a021c49388af0bfa257201dc03b00a711145c5403b975e274c26681530076021458a845d0c7500ee3e687cb010e22bc2fe82b70c3a257200bc5fd0a6100465d6800b001a0304379828117560e2c00f8a1702fe05dc0bd823703a500365d48209002e01740058017050214ec00f800d002227fc5d6894d1752082c01d88f1174a19fc2878a170a42030435b80ab15f6138441382f3092e0b9c029814d10de269425583b3028e083414a405d8d6e10fa029c8e50d6601740ad8650809b17ec5d68ba50cfe2c3c48c814d042223942dd4017803e00340088ba50b6e2eb45d4803b0cfe2e7c00b804d088a15442a08209173e2af44ff88f1174a143c29080c111be10fc1f58253007e0af4024803906ce235449882c513f622b43f682b7051a1c4c57d820c809b007c287800b174a00345d4803b11e200445cf8abd175a16dc00b844500a627fc4a6867f142e030446f888f011a16c44d28b93128e09f42bc808911ee0134218811913f6235c15d408980aa09cc57d82a5011212145c7820d114e0aea046c00b1752237c0608bad003e00ec0068011174a16dc5cf8abd129a23c433f850f142e1484587891903d20bdc588808504f20a343f6897508762acc2fe8044811303242158b1c80ab2e7c55e827d051a046415d83dd008a22b42fe405393fe2eb44a68a1700a9005e55e89ff11e22ebc0b488b914f9004600b801104c1010e0c6871714fd005e5d5838b0016082c5d4820900861934006803b173e2af45d58011175e15f4222801f11e22eb45d2867f0a1e148457081dd00a615542fa82bd00922bbc00b81d1007225944b08a7f0bfa1bec4508665051a1f0463c8b011122090c1198b7e80b708cc355404397560e2c5d28bab00222ebc2be8ba9003e2eb45708053008601241c485f4808700445d7800b174a2eac2be8bad15c22ea401d8b9f157a19fc00f801712ca25842fe80430bf628a44b0896511e22d5c4f789f113ba0af40c381e311f5010e06088df16ae010c13c4053973e2af45d68ba50cfe143c3a0888910ee06344548717033a04da021c28d1141005e0088baf174a2eac2be8bad15c200345d48b9f157a007c478867f0a1e285c2908043003e00445d78ba5175615f45d68ae1062a2ea401d867f0a1e148415180168087010c2fd814d0586187c472805317b61912021c01f00222ebc5d28bab0afa2eb45708315175200ec33f850f0a42005e17681470dbe2244161841100a500465d5838b018200ec55a801f001608245d4820b175a2e945d588f10cfe285c290801700060bcc22c80a3008614ec140853915f60a9402d89650022013c0df85c90d9612ac34f89ed13b626b44378a29038e2c1c0d8845701e613a4173811b012d00460058bad003e08245d4820b0076005c00180430a76016c4b280890a720a945d2828108b20bcc051888f175619fc29080110362193422b80f309d2154c167841d0332074443789a5096a0ebc047808c8023002c5d6801f002e000c021853b00b625940448ff30022007c5d6805b00762e9400b800d156a2ea404a4097988a1c9a044cba501ae0eaa02dc03b00162e94021828115f614e429d801708b22ea41798003001a2ad400f88f1175a19fc2878a170a42016c02781bf0b921b2c255869b0d3e26b44378315029a28a4108837d11ca1acc0e38ca70c2e24d44f082e708ae2c1a02dcba90a42007c5d68a1700162e9433f803b0412082c00b800305e61164021853b050214e457d805b174a))) (q (q (ReplayFast.packedGroup 6 0x178c7768b830362204423781b9026103765d58b9f157a2ebc2f7870702022cc45bb89c3026d00d65d28bad0cfe2ea40608325176200ec0888bab08aa002c5d08b9f157a06940c180350312068c06e8549072a10c43258417187222645e982c501c103760058dc9173e36d452a810b0da62ea4192803b176204445d28bad0cfe060c48581bf0c4e030470f8d4302ae0d4c3df8c7717422af40d28bab0876037422a8515064a03040058ba10bde189446e83fd072e0e542688a410a0a195450782f710de050206ecfbb091a22247b48f2908aa193c7e78f3f0c8e06242878681022e048c023889f14ae1fbc0d1839501ba3b5c4cf88e715e22e0c0a9826b024a066448b8ad103a33d1c61b8eed124900d65d48bb101820c9401d8111174a2eb433f818300162e845cf8abd034a2eac21d84550a2a063432a8509028e134417b84b10c9600d42ac8295058a22cc09b41a381b216c420b4189975a2e9459d8b4510de2ea406083251202002c5d08b9f157a06945d5843b0e861bac58c8423072e0e542ba84170ce229044658a0b1412139448a85bf091e0bd40f5855c83072eac5cf8abd174a2eb45d480c100162e845d785ef0e0e040445c8b310c4a04dc31083fd09a2092a088c00b17422e7c55e81a5175a2eac21d8ba501da07744ff894d06d62cac61c88ad1166226402ac0550311038622a8b190a1e17d4070855911122e3c0e2405580aa2e843a187410b6e1b6436b82b7091e2b4c38b81bc80772ec422a800b17422e7c55e81a517520c945d28bad01821044538838b0516035c021803b1e5610ec2db81e910de269416a81e5110d00ee5d28bad17522ec433f800b174222240608a71173e2af40d2803b170e03ec287886f08720c542e5403b9e7e002c70f8ba501822ea45d88a71173e1044192828b08c6189c6a181d103063b5c6e48db514aa042c36987ab02ae0d4c38881bf0f861cec5d68ba1157a06943278e4b0c8e31dc70489490dca1da408c8111012e06c47a383a10e5e19fc444838b137e10bc26880d701da11547e78743175e3ee432b8b831a66200c77681a3167626942bd857700b2027c0dc87230075068e0c6865510aa0c5434d89f7026e15845a487890345010e06b896513e2258402181e3951a2eba0c1cb9f17522eb45d28bb108aa1054192800b17421d0c0608a7107160a2c0c18387137e035c5d784d1111219fc2f78ab70c0e29fc0f78415064a0a2c33f80c1071626fc217842b09a2060c5d785a114e21154437863b134a173c51a8577005a0c7c507804b009e139c4fa89ad0d361b2c4a88a2f03c507be1de8483062a26b415d8a2f0442026c50a8ae283c7184c1be418f86a6063a07bc03908762832051cbab106a2d6421b409791ce028c04b40dd8b8a037204ac0d1012a28da03fc0d100fe129c16181e280ff2e7c4868c2900fe1e8c332828701ed07ae04080f683c719d451b41e190fe1f245b98ab703be20b202ec42909fe16e402e41df96e61aa43538abe82d700dc140816b02de104a064c6cb01920df2095c45b0255077655e81a5038f071c5d54183862613b40c1401f803e2eaa0c1cbb1089617140c18a0e83b713c414a412397522e94091894106762cdc448823a815f17140578a9b0c5106163a3818483ab372425140db975623c45d081bb182618843ac813f1502036a0e8c7c516f907260058ba1050205c431487471125071e4ff8a4e83832cc44ff88b90c79057e3f7815e82633eec0988bae834b29ec5cf4185912609c20c1cbb1030a060c1ba8b2d09a9055e3e28dc917422e7c6da864718ee30ca0a0c47b0969022e6a18db518ee269c6a189490592022a098c141026209ac09281a502ad058600e8160837f1b4c0b0401d803a1b4a0acc1590da5067633d86f0830f2bc45748186812f239c04b8623033906a607c80971e8e27ca0cbc1af02ab06a40cb813b029a04940788b7502a906f62978ba083631da459e41a5891a3f9a0afc99f02bd067e59884df084504ae0b5812a830f1cbc0c3419d9e5630da0cccfe702ad010e4448a170afa11140cc8893071603ec57080430f8d0666444867f153a18ec1c7818d0e2a21520b2ca5702c9063e5bc8b1711ce29443f7813b01e204940a68b8315e20e847b48f4716e630dc725872a830f200c0d2416995d2200c09d8155024a02b60a680ad002105963f7815f91ce04ec57880f117060534092401d8c7e007404341598f8a1f4442e41319fda04c2008cfed0021055e7f6873282a73fac098414d9fd600420a0cfc3103904ee7f9814e8237093c3ee41198d8e1f72088c80b0ee503e66268f3481ef101c5ce40f5878a2ea2064c49f019103ce0e98bb081ab171406a408f8b8e023a045c851011503b65b380ec80ab2aec02a40ed95aa126a074c94d16f500ee7e78fc51faa3fb4347803a81ab115406a40df9bbe37840fa858e81bb290407a40d5862613d2066cba51c3e189c5eb40c98bde158430940af89de110c50d40ad891a037a055caaf11a9004e2788012814f26ec54640a38246193a04dcba50cee20d4165409798e6064a04ac675094d023e066840c811337240448ba0811b1d5c5578ad3015902265cf8db50c8e207a043c63f1371002e0058bb080bb15e42ec405596be0b42026ca17163d007e4a68294803b07bc2ed40178ce62daa008cff30e61002e2e3800b1749) (ReplayFast.packedGroup 6 0x2ad445c85ef16622ec401d895318ca2ddc2cb889d00260aec22e89c30dd61fdc3ff843880972ebc55a88b916620a04060800b174225344ff88f1107a3114040816d0d72222c04181bb0e0a1c5409f89630c41005e5d68bb1175200d4060800b17422eac208838b14e22e9400b857d15c2012c104820b11be00cc4df818d028e11141c48043152a0ad41de81e9007e265417b81d906be1aea025cbab1762014c00bc00b006a2ea45d88bad174a03045d58a71071610441408ba1175e17bc4788ab5002e082410588df006626fc06b804309a2222433f8893011200f406e804d06c2013c1d485f50006125c1d5822f05ce19e415d81eb0d26090c125805a802f002c01a8ba917622eb45d580c114e22e941c58281174228ec13a8889099a005c04987cd00ba035c025401797562ec401a8ba901820a0413a8a3b18d618a45d28017009700cc07f8330807b002c5d08bb11752082410580331112224c33f80c10716237c4df84d114e2035c2088035050205c402584551112224c33f80d70a1e17bc001845705de01ac1d589ad021e06443e3803d10421ce2025c2b500562654025804f0d360324352408981822ec41c589bf09a22ea4538803500162e8401b80d50b42037454a8acc80bb2ebc55a8561014d005e5d8838b175e13340058ba1006a22240608895156a2ea453888f1175a03b420880d7008605ac1ff80dd0f8e0134241830f02062cec181866d13c62d7c00b8a068077002c5d085ef0c49007e5d589ff1126007a01acbad00162e7c01a8ba5174200ec3cf80950c3a25ac435886d17421c54419879f0e8622240de818d038a2b4c56a886f167603ec3e587f50fe62ef45d5841f135e19c201dcbad173e00d40058ba10f3e02545d28abd12d6187401d8715106622240e2403b975e1f343fa8bf30ac226ea01ac00b1b922e7c6da8a5502161b4c047890b174a2eb401d8bab176212340458f690c463ca401a8fcf0c4e3cfc5d481bf018201747dd80990732237420a8e091c3e3b5c46d87c306a61cec44f8a570fde04ec0788125029a2e0c57888e7133e022464b409980ba3eec5d2800b174237245cf8db514aa042c369808f12162eb401d848d01163da401a8fcf1e7e191c04c8ba5175a19fc01d8bab00162e845cf8abd034a10ec0458ba901821054188835b07fa134432a8b45167602543d287a10b66105c14a8b2f1872307c48d85470db2226204cced7037e1f0c70f8bab0c463ca431384a318660d4c39d889f14ae1fbc09d80f1024a05345c18af111ce045c4cf4095973e2af42f5405d80162e845cf8abd034a022c5d28bad00762eac5d88ba9018217bc598815116ee01741cc841f06c6237202ec00b1b922e7c6da8a5502161b4c047890b037e2e943138ba10e86128c3238ba9175a00ec5d58abd0182022c08081a51662387c61983530f7e2cdc45c87070cfe2224246843b1ed2188c5d88f29006a3f3c79f8671052a16bc0408af3012a11140058ba1173e1d0c060809900ba238405487fb0fe610e449084d6812b3b5c39d889f1dda2de458b88e7030e2b447a38c37124a0c22047c03b17562eb40058ba1173e2af40d2843b01162e94032cbb1175203045d785ef0e0e040445c8b3118c204dc31081510ac216f452d8a61048e2ddc006861d06c6019443588dd0b660e645a285088117002c5d08b9f174a2eb4076803b00ab2eac55e81dd165625340d289ff187210ec28c88991406015201dc0c1175200ec02cca71176100ee5d888f1173e2af401a8ba5175a2ea40058ba10e861d0401d89ef12ca010c57a8b5315122ebc46f8b8a80772ec41c58b9f157a2e945d6800b174200ec222857d134a0c5409b809b0a1e2e2a01dcba5173e118c725800b17421d045d8838b175a2af40d2864f006a3f3c3138f3f175237246da8a5502161b4c3238baf1f7217bc3838e09094626740ce810518be011c70f803b1e5603744a4889f0dca0164544808f11be3b5c54e899f0362239c7a38a5107422e0c401813b01e204940a68a3701c208ba02cc00b17422e9401a8b9f157a1d045d780dd0e0e00ec7958bad142e19fc44488551dda2eb45d28b3b1e7e36d40058dc917422e7c3a18baf1a66128c2318e4b14aa042c3238bb1006a38240ce86d3133a317c1598105008e2af40d2864f0c4e387c04586e5187a046432b8fb9071603b44788fcf1752030403a88e714a201646a18a171112193c22e83030cda27dc3718095002e03d459b80f90352203c408819680b318ec4d288df00b210bc4df40599e7e36d40058dc917422e7c3a18d33094629540858647033a1b4c4ce8c5f05660414023811900ea239c5288d430cae1c1c5d68a17157a1044060857b0aee027c02c8c37019a3d1c0d4880f035e05a40aa89f700fd038651786f481bb1a6c4fb8abe80772ebc2db87d6806b2ec401d81111ed23ca45d58455175a002c5d08b9f157a06943278ba90a2a0c947e78ba50c4e3cfc6e48db514aa042c0df86d30c8e030433f80350732254c07488dd01b20d9458684d1085e10646a18ed71c3e1eac63b81570f860d4c39d889f01ba12347048949192e267c4738af10e5e1fbc070894f12a62e7c55e8b450b6227544a381371166180420f846d0e2e2a4c54b86c105ca07c2070c18d161e051c38b82f70962107c5bb84bd0976084c08a8363067634cc7258fbb0e92)) (q (ReplayFast.packedGroup 6 0x1c740758b6116d2326c08640539752030401188dd082a00640058ba10006160c5d8801d088a007c5d58f291ed23b5c246803511822e9470f86270f92048c01d8fbb1c12372436e87ab1e7e05d43e186231f9e3bb43e7889f14ae1fbc09d80f1024a05345c18af111ce2c5c5bc8353010e236a021cdc902ea1f0c6a18042809737240ba87c30c463f3c2188d431e7e010e3e288db06a61cec44f8a570fde04ec0788125029a2e0c57888e7162e00f67768b78803b2eb45d480c10046237420a801917562ebc55a8b311f723f3c76b80d91e52007c0058ba100061d5c6e486230202021c00e8161174a387c2c187ab0c4e1f242f7803b166e1f0c20f8c6512a623d41f78a4711363bb40a5813f146e0aec3e7843313860fe440283251c12218479f88db113e063a011cbad00322eac001848880332eb40118ba900320e245d8857d174a0304538803500162e845818a1d0085008e5d48019176215f401188df1539008e5d8857d174a03045d48a710822007c001800b174226fc56f8bad09a227642c18ae10d42120a00cc0c117522ec453888f10006002c5d08ba50f922dcc2088757006a0a045d78ab50bde2bd401189dd13e200f446f832706420c3c5d6886f0b0629fc021809b0c5e006408382bb000e22d415c8c450256103a01ecba501822ea45d88a710822002c5d08adf175a010a011c0c117522ec453888f100062dcc0058ba10eae2ebc55a8af5018e3ee47e78dc9174a00743d580870c4e387c0ba87c9006a008c19288df062202340f08a9f03be0c3c76b8eed1b6e2b5429a8bad1e7e21bc3e18e0903aa017c2c1809b0aae236c59b801906a61f3c62a8a6f16f2252408d8c97124a2cd404b8a510fde04ec0788125029a2e0c1d08f47186e29ac795402381822ea45d88a7111e2000c5b9800b17421d5c55a8af5018e2e94208801f137e2b7c5d684d113b2160c07686a110b2120c29a8b3b0e5a2ef401e808c803f000c0058017910a2e82001ce4b17622ea401a82810182002c6e48ba1175a3cfc00b8623009614045d28e1f0c4e05d401182090416237c70486dd0f56317c3df800307320e2c1ca843f0aa2157c7948a9512ae28740158995030a1d1c6a1804f0f8a3f3c5be80af091a011c44f801f175a19fc06083e113fe285c0b686cb0a52318a00fcf69003e105401d8ed71f76267c0b2401f87fa0d741af84b500ce0392001c00b1b922ec40118e090dba1eac5d286271c3e05d47258c5f0f7e2ea446f804b175a005c3118f3f006a030402d8bb11752008c46f805315122eb400b800b062e012c1058035143a11442fa800313fe25345d0896905ce0dac4d78ba501da23c428788890cfe285c449801f03b618c40ad8aaf15721b541418b4d1359016e7b48a710cd22ee4794805b1dae350c7dd873b0f8a227c7e78b7d14ae02bc246815e80a72eb400b80351752012c5d880230016372470486dd0f562e943138e1f02ea392c62f87bf0a1e188c79f828101822e846a188890cfe285c3e28fcf112601745be80af088a123409180fb0dd2011c794855b113e071c31886cb0dc2042476b82ad00a5008e02580171e7e2eb47258bb1175200d414080c10c5231ac51d8275019e2dbc0b780a501e63ca40368bb1006a0a040608a3b019e2a740058ba1002e012c5b78ba5111201744788bad129a2254635816f01e621bc13a80ff031a16dc1de81e9028e1c5438b82f708760b0c03d855b13fe01e40628559010227e41448023190901ee2fc8003056e26b4317406d9ed2036446e807b177221c403c82931752102c052886f00162e8401a8bb10a0211142c582a70c56293403684b1028e063203dc00b1b922e943138e1f02ea105476b8bc9081621bc01a8bb10a02188c5d08d43031a1f140ac8fcf0e2a1c5c3d5848d0b16317c70480df0e76236c44f876b133e239c57881870e5e2b443f78f47027606c407886e5024a25240a68c77170636dc7dd8ab711721894300841e80db13ec17883490a7a02f40f940538c4e002c3e288db0ed63b5c7948623006a014c7dd8a510fde04ec0788125029a2e0c1d081d080bb27fc5d6894d10de2e9406b867f031a16dc50b81e90e2a1c5c21d82b70c62239435988ad0d963084026c6e10211012e00b8bad17622ea401a82810182002c5d08baf16622e9402582090416237c02688b900ba0e641ca843f152a28740158995030a1d1c6538a0d009e014c01d867f13620ff41be84d10d9501765d6804d175e2ad400b88b917622ea402588df174a2cc401a82810182002c5d0805b143a10c4475831715be01b42fa864b01d231140dd8af708fa222c653875908ba0b1c38281c901b610b44b48a9f0a4601ea02dcbb11752237c0058ba10bde00d406088890cfe224c02980d911ba19a41fc803b09a2254c20f898b148d014e55a88b916620a04060894d13fe23c4411803b067101365d88ba90096237c1058209174a005c5d78b31175a00d414080c100162e842088a71006625340e089ff11e222e455a80d7188a222433f816d1126022436689908097005c5d68bb1006a0a040608a3b019e012c5d880350502030451d80cf002e2ebc5d4841114e227fc47888b9156a311454e83b701c5012e5d28baf16622ec40058ba10cfe012c38288330e2a23cc360404b9752030401a800b17422254444804b11ba10545d7810101b2) (ReplayFast.packedGroup 6 0xd040e5804281470d040e580a31c5503e601d87b481ef050c34240f5828a08e2079c087120503c64228841057503ae5d088850ddd03a60be829b04ed02ce14e80b304e903260e58341013a147c04f837280770d0406480eb1b92288c074803a81d7031c01d40e98096013205bc0b7175d03965d08049174214840a2817b066d038e2ba857281c316542b94091812201da05ec29b0179010e699804281bf22e455a88d081bb07f40ff82b481b738d44208e36817b05f413740b984fe0a3c13a40b78e0a29a431040af840202ba05ac8af0d5d02be06080ae805b0c6c05f802c8163081c10282b4815f0a6c140816304f500b60168181004d02260448ef0815702c42f2409f813e37ea01fc03f1b9d023e04780bd1e11023e04480b71de50226055808f0e4a022475140ab816a3b7a047c0a9011e02bc73340a9814e02ac72840a7814a02a471e40a58146029c71340a38146029470840a3813e028c6fe409f813a027c6f3409d807e02746e8403f813600fc6de4077857e02e403e81ff00ed035629682ea81a7168c1eb4043860e351c021873481370c1c04d856c8133396c04c40cd9cba0262065ce331c8d00ee01d8df2819300ec6f8404d809a3762063c04d1bad00ee026803b1bb9012e0258dbe809b031c1d683d1009a1e5a063c04b1b8503160258dc0817b3bbc05bcedb016b02242e640999cde026204bce6d012d024e7348092816339940474089815e0f9c2f38e63011239d2057ce4d015738e4054ce23014f3834052cdf90147378c04fcdcd013b00fc6dc409b9aba010a01fc5dd05fe0f2401f83a281330d0c38f80891cf9025e1f9871b011239ea049c3f10bae022473c408f87d20ee40448e7680970e0c1e780b71b06012a021c33d0796010c1ab405780ae2ec2046c3c11755022e14e827a811339cc1508e70810f390c7228e351c6e38a4041cc091c4101ee0a284b280f32554029c053176100ee03c85f105f600ec06940799b8e371418083331b0a01342f640719c6a38dc4238ba280db300c13840638536018a034c7431549019e22a856680bb06dc02e4063840209ba02ec23f0575016e0a284aa80af1154029c5950acd01462ca8091046100ee01d8d96809b00ec6ca404b8076364a021c03b1b2100fe6c7803b9b1636340a440098baa002201bc43d001100161858004806b0c14002402985fa0012012c09d000900060388000803f01a4000401d80c6001200cc0250001000e5d18b9d0006002e2e38bb08007000c01a8bb100320e541cb8a9507162eac5d6801f00162e843ab8ba9050203046e4870d0052007401d8a1d086210fc16080b5025e2ddc0a38e090dba1eac01b804b0c2a2314516864b0f6205744b781aa8077007400f8003174a1f245d88bad00162e842c18029088a048c5d48035118212347e78dc91a8605643d58037176200645d6800b1742000c2c18ba5073200d41408ba9003e0e5c1c58bab072a2a54025803f00763eec6e48d4302b21eac76b84891ed2189c70f86231e523cfc704804280972e843ab832910e202d409781470c2a23143d8815d035a235201fc00b174218c45d8801907162eac0018bad09122e9433f801f0eae00d414080c107fa13444c781350c2a1b840a380e5016a00ac21f4037976200a4222801907162eac0018bad09122e9433f870d0f92002c5d085830732007c5d4803711960f6420b8295187222b444c8bd301461f8c15e8a4a806f007476b801f00062e943e48bb100322eb40058ba10b0600a42228123175200d4460848d07162eac2448f690c4e3ca41cb80c1006e2cc47dd803f1c3e2eb4704804a807f0ff446f8871033e02c405a4037976200645d6800b1742000c2c1838b175610ec5d2867f0e1a1f241cc801f006a0a040608671082e02040f58a0b13ce10fc16080b516ee051c0e2818d065a20c45a285b3067e02aa00ecbb10052111400c838b1756000c5d6848900162e842c18ba5006a0e541cb8a950732007c5d482810182105401b8311170a05b41fe803f176200645d6800b1742000c2c18ba5073200ec1c58bab16622ea401a80d5003900fe268803f0c62013409a403f974a2eb433f87c9175610ec2f4867110de156c0cf85f5007e015c1324029976200641c58bab00062eb4244800b1742160c5d28399175200d45d78b31007600a406a8b85003900a6060803505022ec400c839907162eb40058ba10006160c5d58baf16622ad445c86e7174a00ec38680230cb217bc5bb80290a9604cc5718395072e2a5400f87570026282c0288039005624d42fa843f104e29cc4624051824e2eac45c8ab516622e846538a0d18fa0df406587b103422a12014cbab08760aec3388a0d048e07ac01b88d480472eac45c8757146228bc2b08b77162601445d380f6803b2ec400c838b175622e455a8003175a1c341cc801f006a0a04060800b174200dc0b68a0d10fa10ec488801d10be1a7456c401d8c6201344514019975a00745d880191756014c704895318ca253c222801f00162e8400185831752030401188dd082a2e943e48123006a23042468fcf1dae03647b48f290eae0a0433f8029174a19fc6e486271c3e1b743d58953129e2e8431184d10862045479f8a8d1f76010a014c3f90652237c133872d0ab6026c0c682cb0e2e107c0288b130c6600e430d82bb116626142cb80290102)))) (q (q (q (ReplayFast.packedGroup 6 0x5a404c410f82de0262062c0430189006e0aa801b1696043a073cb9d065e039a069c0d30241048e2cd8350822305e45d840a78256029c06d8110805f0bcc01740dd81ba048c15a417988aa04d20b9c41506222e020b8c17100d9051e5d08dc90c8e051a0b7c06f02d103a652180e8816302c4029403f807e1dea0b0c2f10976035204dc09b0edd051e6e98164822b2ec41c5811482830354613404d8e2a013209ccbb1040204d65d88595061d04a60a08bb0823722d415d41199c12009a088c12918f5043e09486110215032e0b780ca80632e7414084110062103a051c38b0b86028a064c595088a043a063ca4300c500fe04d803e813b032404e8b9e813f031c6ef8035009624ea013c0271745015e04f805681ef116c10280f6820f23cc03d409386420c9c06e832110e22a54091403f807e024a06ac4b517ee12c205dcbab082201f41dd4049856a290c02481d6814b209c178802e8147156c09f40939b922e845cf8db50c8e0582047c595020d021e2cc86ea80df384c0798e2f010d01ae0b9813480af026c0628dd302ca38540518c8d174500b65cf873f0699009e052809280130c945d885c30012146c225817d09c6080403d859508ea1bb2004cb9d00122eb45d184271762170c5d78b310e0e219428d88b9159618842a5845d0e9a080402b807b07162c2401380b714ce12bc5bb82bb03221582004cbad1762170c1cc894f12a61d2c5d78ba310ca0024565802c804f0e54160885305821bf421f804910560444013402d864a1d4c0c2814710a60ad40bc87b680132ec41928ba305ce18342e18bad09122e74004851b005a2c24271847700f500b6004860b085610bc060817d05360804272808f161500265d68ba310ca0b9c28d8baf156e2cc438386210e9a00242d28139055610ec016894d0176080c0cc868d01aa01ea016cbad05ce2ebc28d8ab717461c1c59886210e9a219400485a502720aac21d8b9d005a01bc5c4402d80d62e7401685f480d72cc4173819900f601e403589ce81ab199c4e740bb85562e8c59881b5139e01ea035c6670d1900260048ba310ca2eb44a68baf05ce2adc5d187071662152c03589ff17462ebc5988ab70e0e152c10181cf0cc6121a035c9ff05ce121c0cc884280132e74004806b005d00261008ba3175e2cc455b82e70e0e152c00482bf072e02ec46e841b090d00265d782e70a362adc5d18707166218840bc89830332046406a85890b2a01ec2b584c70012046a0bcc18102f106661d983a50ad1065e2ca8145046103d62ca80f482732ebc09681390e062b1c310417982f20ad2016c0490059064634e8618831f38fc04b413d84061baa049c13d1902024a0c6c2bd087d06161028056828f081c02b413182621eb20a1c0430edd050621f805280a3081c1548050819b0334394409981321ca2098c1310f35031e0638142806b00d40a140979cb2025a07dcdeb028102ae0c280aa8117080404540a781f602aa012c231004a08e2049c0a7012501c671a8e3700e2051a0c4c451027d052e0a58778830f0a7410088ce830b382407d408b952a022a0c1c2b501ba03da0bacbb10402171c5b7416d8f5204720b4ce57012d05966f4814082bf38fc0af41618ede052a0afcef51ca6024c770415d857e2dda0adc14b1c2905660a5877a82af394c04940e3829630c2054c0a90155023e07182f481130224047880c82ab38d41248e36828f20fc5de403f9b922e8401f814682a70a3c13d41478296277c04e40e38b1a038a097c643028d030e5d885750b1a1bb204ec12f01860272064c12f01860322053c0c3025e029a044c0c3025e0222052c0c3025e029201fc0c3007d02a6061812f015103ee061812f01f5027e061812f013d010e0618042829704bc28f40a3825e030c05140f9825e03e201dc12f00762f2a098c13105c5051e09884d2828704bc7004141825e37fa09fcbb10dd230142b4408f825e2e440618eed011d04f63be8092826b2adc5534131a066167481a412f9bea080c6fb40f39c4238b40794069957a01a2095c785015504a671a82451c6d026e061809a824f024c1e14123828604a2049c8bb012502ae45d80aa812f22ec04b40cd9176033204cc8bb0131022645d8088811f22ec04740e9853609ba05ec5c50179021e7218087122502f60748be30179036e06d8ba280e705fc0314067854209d2026c70110661e7c341402f8a4200ba01ac123164e01346f6402980e600a40464005800a00d4046405b8fb22ec42ca838b0b86019a017c59500b50076017801d0399032e060828100db01b4139408381961eec71a8e371c5a020a092c2010165024e049876c818f031c6f64123809a37ba057c5c7015d01ee2ca807a8237156c2c3411985ce2e541744117818a1dda08acbb10b8e1592070c20101c1044638c865a813b027404f8ac2821f12f409e891e81372e74699809a821b2e843cf87150d69042e71a80f11c6d04264e781078286247a05ac8ed016904160da89ce81ff0a8414e86ce8137010c04d870e818b0d0406240ab8b5202aa053c3410396029c72a40c78682031a025c341009501361a0804c8113072c1a085a9011102961a081cb0149023e0e583410b52023c78e403f83960d0401f40a98682072c05440fb83960d040538e4e813f0d040e5809e813b0d040e5809c81370d040e5809a8087) (ReplayFast.packedGroup 6 0x227c52b80251dda0aca01ccfbb003e00ec066809b1ed238840148047113e295c012871100d63b5c0b9801a80672eb40008ba1173e2af40d2864f17621654100800d175203045d78707001e2eac0cf88b911e6304c0ee81510c42014c2b0810102120632007c001173e36d402581471b92007c01d8ba10c8e1d0c5d7809b02b6033471080e30e0e3ee455e81a50b2a080400e8fcf1e7e2eb4060841114e20e2c0818005061e045432b8117099a3bb40f38c6115422be439e8e0908b615dc56a8f2b13ee27a40858e4b017200bc1c0889f024e04ac02e8c3d11ce30dc5288f4707422e0c401813b026200e40a6807f001e00ca006cba9003a2eb40008ba1173e03041928515001a2eb45cf800117422ec4100859508aa04442b5855b03b900364808bb10402165422a8a71175601e42118abd034a054420b80d9072e0e545208915015a138c00684eb018502b613f81528157295c01240a78402014a010cd431c4230dc0108b3c80cf2e843a1879f021a2b7403340a58e0e2eac46687410fad028e4788bab13fe2ebc30481ba813b2ec4100811081232ad44788b3113fe22e4009408d82261f4c2888160804b3eec5d78b37091a0092044cbb1119e17e41988393044a2dba01fc8cf0bf2089c198401b9a86050c69980a70f72006c0958d4302b20b2401f403b813e00ea021c043013d00265748008810f111409a40098e5e0022042c445027101ee704806e80e72de458b88e714a21fbc09d8131007205345c18af107423da47a38b73186e392c0af4025962e0092004c8030011016e0358b1711ce2bc43978c3d186e3d1c5688ae9100604ec0988039015900963f788e702762bc40988b83029a00e2008cf4703262bc45c18025027604c401c814d002229bc02d8916803b147414f801c808703e4062804280d73b8c3b8406389ba062a02fc089175101160228bb0800b00145d8403f813a00fa02eceed00e9016e31b8ad080a302d42364049975611142ca807902a90116413813480832b5402f402f9b9200bc5d04037872a2902017cb9f1b6a191c07d40259f9e200a00fc09f01e500060008bb0803b10bc2e0812280133fcc02440058b7215ec2b240018b8e2ea40048201000a007414d802f00f629e44ab819701ea290c2aa8b9f057e000437982cd003e08040048ba9003a00bc14d819714f2290c0008082803f2ebc59881ed156e007c029845d1036199c422810e803f02145d7401d8012080400e8a79053500760028041040205fc0b1817717fa05ec5cf801d02f605dc1008445025100765d78ab7173e2ebc3838bad129a0024060843f0de60b3431a8b290a1a11740438044800b2eac10080411752148400480c107161044379828d050209fc5cf805b00a20a6c01780bd00c605142ca807301c2065c07a80c702f600945d7801f156e001426681ed02062b74155806b01fa09042a58781043a2b1c07882e70b2602ec046805d036615dc579801d006e0f54069811e80b700240608063175a002410080c10de60a045d5838b0082285c0bf817702f6016c0e940418012171c06080630012171c06082010de60a045cf828d175a2ea43378bab02fe05dc0bd843f11ba03640488b310e0e010447980788123171c100817702f610fc5d78083888a014a03ec22f026d01ee0bb820914f101460288201005e03a202dcb9f175e2adc383828d04a2257415584cd0c3a275c0e18baf156e1c1c571862108ba28c45178561032a021c0774049829e3fac0988731007100ee01d808280734084097400f871a0242004cbb1001202bc5cf400981822af43a6886517521484017814500122ebc2228595123e02bc100829b02ea15ac1cb847f1486003c129843f009200e407287a70ab900260048bb1015d00160a285950a422eac052807d000900be22c802e80132ec42e3805b01562eb402d807b12aa2ec40048ba90a422e7c3a68ab710ca1c1c15580a281572e7c383816681472cc438381070dce273c204407b9762165402d8b31175214845cf870711e6041c09e813f0902059c5cd405b97622eac2e3800980122ec45d48b9f0e9a165402d807b0402040c49f88f080f72ec40d3405b87162dcc53880bf0eaa00bc058400984b2002422a8bb080132ec40578b9f00b600245d4405b80b62eac055405b97562ec402d8b9f15961c1c43280a30b5606d43a686910556086c08d85170e0e028c03d8105147101460a2805081572ec41c581188043008405540e18b8e0382010c941004223e2053cd3301362e740ac80a681c3111407040439ba6010a014ce210051056e0ad816481c30e2c2be80e082df2ec42be818882cb38847148165012d055e0ab844c8053056c014414b82b6052a0b2ce0902b100a67148028823315f409f40e78102039a016cb9f10ca00b207ccdc901f100a67048ba3024e04643138e2102b1001600280290959055e1888ba8822f2dbc3758baf08ba169a021c1651446010a04ec15914460272087c28d03da164a07dc09b02b1010e021816501f62c940a140f9818a374c07d81471b6e050a04cc0f9021d00d608b8035010603cc04c40979c82025a08cce4102ad027e04f8e188077027c01d4035806a386208bc0350075027604e877a8087010c08b405780ae0462058c0b11761037654a80dc804f015c01341558846105a087c083021d048614081708133)) (q (ReplayFast.packedGroup 5 0xb1c6da804b028e1d0c32380c11b92388400f8bb1040200b44528e4b017234cc13a80b300da00d40b4809b053e350c01480471f9e2ea47768595175a3cfc006848d010e11140ba8bab1e52382406186ed072e0e543118075003615e4520889f11ce30f41c0808d186e017c004400d973e00045d08743000e1e7c5d88201018200b445280b31e7e2eb47768fcf1b6a012c0a38e4b006a372400f81690c8e34cc04d8029008e025430e806d0e0204b45d78fb9001a2ebc5d88b9f0002001c5d087430402030445285950f3e2ea404a8701082a24ac49381eb001e04540818334801f029443e839911b9003676b8925001a2ebc5cf800117421d0c0038bb1040203045d48bad0b2a25ac435886d157a0274538810311e22a9c3368041001d00365d58f290146304c311807500423da422e8561113e295c05382bf006e0042003c0491762111401780531f7600046e48b9f1b6a012c0a3809f009201ec0038bad00662eac5d88445174200e47b486231e5200347e786271e7e2ea401d864704021654064842318f6382421b8d330136052c0c780cd004a3eec7b48bad0c463cfc0b98d431dda079c013889f056602aa012ced70e76227c52b80250079014e0008b9f0092001c5d08ba9175a00cc5d58abd018200e40808137034a2cc40a885ef17621114100859500f21bb4240808f02520af43a888c9151901260198bab175a00045d08b9f157a069421d8039000e019201cc00117422e7c0038bad01da00cc02a40099e8e203c1d081af001100ce0608ba900b22ec40708007173e00045d0874117622eb40068baf173e1c1c2f7838b11e22af409c820108ba0c0c2668a9d15f21bd44fb807c805f0e64053401d8402012200cc0d712ca258404281e2800f2eb45d48b9f018200045d08007157a06944788bb1040216545388bab033e10ec0a88b7705821bec47980790252105c62d890f08f20a3448a80191419001e5d4801d1f9e00045cf8db50096051c6e4801f1c423cfc5d68ba10c8e03040068bb10402165455e81a50c9e00cc07080c9009211145b780c317563ca419d88cb13fe282c5048079084615ac1cb83951c1210ec7b48d33086e05442bc88db005e19c409b808d012e0204003803900022e7c6da804b028e372400f803b1c42382446d8d33005e025c06684450402030c00e80c90b2a15ac2bc808d01c23ca45b78abd1f9e2e843a1864701821204579808f085a10fc6a182bd00ae15840238069113e3bb45698ad500b601c405440398072392c0298b81085a0c9c43880e7011e095c23f818280a73eec5cf8db50096051c6e4801f007603347b48fcf1742191c6a18057008e) (ReplayFast.packedGroup 4 0x23cc06f86ff0c4900465d6800f17560014244400f800a03045d48bb114e22dcc0008ba1040216540708baf11e2040c04e89bc801300140008016800b001c5d88005050203041008a3b019e020a002c005175e2eb45d88ba9000e0a040608201019628ec067800901822ec41008007050201b45d78005175a2ea453881c10b2a05ac08180908013002406c8157020200365d78ab511722cc4053845d11e6209c00986ff02b900265d78b31129a070441e8081014e289422e8090800b3cfc5d68bb11752001c0008bab071603046e48ba10402061c0658d4301f2010c002816f002a0222002cbab07161044060818707fe0a041008275053e0a8453888f1017228ec090806d01963cac7258baf1f723f3c2ca80a702d6011454e80051c120c0c22c8ed700ee15dc04c806f16ce27dc5af803f0632085c1c08eed02d203fc71089891c6a1f3c5bc80d111b62c5c031807300620182003c00101822e7c0038009174201340168743114a2ea40068bb1040209d41148223088a12fc48f400d976208045d6800700022e840168b9f0e8622945d881250002001c5d0802d175e03045cf800900ce148c3a188a504ea1e7c04a8bb1009a29a45d4861d0e021654111891f095a117417b8c131756104453881eb003219e4028400980022e845cf800701b6))) (q (q (ReplayFast.packedGroup 3 0x21c40088ba901822ec4006838b1756001c1ca8281072e00145d68489152a304c09980f710e22404100827b053e02b426880130b2a145422a84e30dda154c050808f028210fc1ae899480272ec4006838b17562ebc45c82010b2a067c0028bad000e0e540608281072e022c3868a95073200240008ba1182604cc37f80f716ee10fc4de82bd0056265442f8751141a013c4cc86c8802318941fe400f974228b43d8811c801b2ec40068445014d00365d68baf01822ea400888dd082a003c0808bab166203645d882010026253c6328079001a0fbc47982bd0335004e0078bab175e2cc45d480c1002223745d880a708ba) (ReplayFast.packedGroup 2 0x1214027891f0292150c075852301aa0d74325800f003a1e7c0b64011976200341c58bab040216540cf8005175a1c345d48baf156a22e400880df016e11742b0808f031900465d78bb1001a0e2c5d58007072a03041408397000a2eb424482010b2a067c3868a9507322ea40008ba10046304c09986ff01ee)) (q (ReplayFast.packedGroup 1 0x2c0038281176200341ca8397152a0304100827b053e02b41c58bab175a00240008ba1000a1d5c5d4859509120044280844501260374480802b132a) (ReplayFast.packedGroup 0 0xcba3173a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 1, ReplayFast.get4 done.1 0] = [0x4084000006000000000009000000000000080084000000850000000000000, 0x4084000006000000000009000000000000080084000000890000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4084000006000000000009000000000000080084000000850000000000000, 0x4084000006000000000009000000000000080084000000890000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 1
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000006000000000009000000000000080084000000850000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4084000006000000000009000000000000080084000000850000000000000 (by simp)
  refine peel_all [52, 54, 59, 86, 91, 103, 156, 159, 205, 206, 230, 235, 242] 0x4084000006000000000009000000000000080084000000850000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000006000000000009000000000000080084000000890000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4084000006000000000009000000000000080084000000890000000000000 (by simp)
  refine peel_all [52, 55, 59, 86, 91, 103, 156, 159, 205, 206, 230, 235, 242] 0x4084000006000000000009000000000000080084000000890000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])

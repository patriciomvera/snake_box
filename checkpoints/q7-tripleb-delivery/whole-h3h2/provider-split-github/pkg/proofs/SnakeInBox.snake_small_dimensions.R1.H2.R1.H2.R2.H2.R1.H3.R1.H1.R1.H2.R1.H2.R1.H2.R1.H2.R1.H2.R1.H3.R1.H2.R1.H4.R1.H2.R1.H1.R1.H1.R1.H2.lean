import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c4c859)) (.fork (leaf 0x20220430841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c634c61883)) (.fork (leaf 0xe619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1762744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5388f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3184b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x15e2444788b) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11a804)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10d197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xe618c29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744d895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x107147) (leaf 0x73066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0xc217c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x10a16f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45588d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b23544c859)) (.fork (leaf 0x15224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1de39c578a7)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb7d68236)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023045c8a1)) (.fork (leaf 0xd619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda19422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d459895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x104139) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d81b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x107607262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5d64234)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ba36c668cb)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee37c6b897)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11d88a)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba13425845) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c6584b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1922a444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43584d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c22844e891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc2d7e23c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10a175) (leaf 0x106605262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12a824))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e478881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4d62234)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc558a7) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3346588d)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2844e895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x79072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e195) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10914b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d81b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x12223c46889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8d6a236)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c52865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e234467851)) (.fork (leaf 0x10116f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6d66234)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842e859) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c71867)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c45788f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a23346588d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae15429813) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x6a054)) (.fork (leaf 0x1ca2d452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14224446889) (leaf 0x13a844))) (.fork (.fork (leaf 0x108159) (leaf 0xbbd702de)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3346288d)) (.fork (leaf 0xde1b435863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x10e1b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f81f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x2022043c841) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102175) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb4561234)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b435865) (leaf 0x12c828))) (.fork (.fork (leaf 0x109147) (leaf 0x7506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbd5732e4)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c43786d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10114b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2b45282d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce19c23827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1622bc568ab)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8569236)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x202304588a1)) (.fork (leaf 0xe619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc4782f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15a2744888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x10d1c7)) (.fork (leaf 0xea19422825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3785f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16626c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3344684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x85)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb6565234)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1021842f85d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c63867)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c678cb)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x104a07) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da344668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba354668c5)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca19431825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x20238440861)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5d03a)) (.fork (leaf 0x16a2b452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a23344684d)) (.fork (leaf 0x102169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227448821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb255d2b8)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10313d) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4781f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043e841) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c456891) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394718a5)) (.fork (leaf 0x16a2744c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a859)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x102139) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10c175) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xd618c2582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20238460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb5563234)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x15626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1a233c668cb)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be35c63897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11d80a)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233448851)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c6588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2ec578ab)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1b23542c855)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224447889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2b44888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb155b2b4)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432825) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4d897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a62cc49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a815) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a859)) (.fork (leaf 0x13224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x87)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11b806)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c48821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d436865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c457831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc05792f0)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x101147) (leaf 0x72064)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16224446889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c22844e821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb355f2bc)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bc21e4cf0909523c2a1d7c8f516ea23ca1d6cf5d043a3d7a1d3c63f0cd50e4e56d820f04b50e364068ad686ff29bc53b8adf0872132a1bec15702d207821bcc75117261d4a1bbc8fb11fa2bc21bac86f15c10da656a871917261c5a1b3c86711d50d464768ba711d50d3e56888070695097e12f8ada84b7096c56d434b95a2272c322866a85f70bec17a81d88693078419a886111e50c661808318868f05ec24a4345878a0f040ef43418f560cd219bc8ef174623ca19ac8ff11f20782199cadb042e06dc12d43318cde2b42196c4450653154c291432793b6278c57843258aae2b6218ec97706390c8e5708aa510ca293c51b431d92f6078218dc67315a10c6617e81d8862f04bc09881de862b15542914313923624740ed43118a460c261b8836f03b10c0e1b2836303b10bce7bf8f8e85270a4c6ed42f185263762177c2931bad0bb61498dd485d70a4c6e94113822633ba174c11319d90b9e0898cea85cb044c67442e38226339a119c23319c10b861198cde85bf08cc66e42dd8466336a166c23319b1090e1218cc2858f090c66042c5848632fa161c24319790b061218cba857f002c65942bd84f2316a15ac27918b10ace13c8c56855f09e462a42ab849230e2127c24f18510a9e1278c2684a3094460d427b84a23062122cc0b04f609145fe42a584f62fe2151c9b1175626d2150cad301361084090429f8eba1b4c38f429d90a6291c444429b83da181449185f8852f049456942959bda21bc6f742939b9e00046e84253998a1b6c663403395a604840198126849b01fc03e424b986230cc123c60f15ad027604e8ad8848732dc0fd8cb88467335466b817d8dca2b640be8ae0846333145948cc6844f33c467981a7834e1c0c56a411399c6080467240d38c8e034c56d41119946328463a8b2318ed002e0058c9d1919002e149811104f2317412c8c4f04a630fc1278c2f022608c41198243048e089c0058f8d1f162efa005c00b1799089e1138bda848f092c5f24243848e2fca119c243180508c61188c1282270934610411184f20964124824f04a231c46398c5f18c2316c6258c4d188230ec6148c1b022609141198bfb17fa2fdc5f5811117d1044e6058c0502262b4a149c27904b209246438c8918ea31dc13e8c6d18b6313461c8c31161e30ca13ecc7718ea317c58e8c6084f709ec5f381e917d109ee1198bea84f331440fe8c5284b309241298c3c8493096413c8249048a08cc6068c0f180e2fec5fe8bf717d6043c5f4427984a2307212cc24f1855094e1298251049a307a129c24f1859094660a8003182d093e61181ed184909361188249182108c612182311801090e123824317e1091e125824717c5092e125824d1f163e245de424d80162f2a125c22717b10926118824517fd08c6121823117dd090e123824317c1091e12382491f123e1c5dd424980162f22123c22717ad0916118823317d908c6121823117bd090e12182451f0e3e145dc424580162f1a121c22717a908ce1188bdd0466090c7c18f811769090e0058bc28467089c5e84231846208cc7c28f83176d08ce0058bc484632f4c113cacd179d002e5648bc0801300245b4800a844b00245b3800a843b00245b2800a843700245b1800a840b00245ad800a800f00245a0800a800b001458080068403001457f800683fb001457e80068007001457d80068003000457c800283f7000457b800283db000457a800283d30004579800283c32b3c5658aec83bf2b345648aea83b72b2c5678ae883b32b245668ae683ab002c5638008838b002c5628008837f2b0400541bd957e002a0ddcaad001506d64fb800a835b221c003419f910a001a0c9c883000d06464408006831f21f4003418d90f6001a0c5c879000d062643b8006830f21d400341859082000a0c1c83b0005060641c800282ff20cc00541778df2001a0b8c6f5000d05b6379800682d31bc400341678dd6001a0afc6c100050566319800682af18c400341558c5e001a0a9c62d000d05463158006829f18a4003414d8c4e001a0a5c5f1000505262f78002828f17b400141458bd2000a09dc5e5000d04e62f18006825b1784003411f8bba001a08ec5db000d046e2ec80068233175c00341178baa001a08ac5a5000504462ce8002821f166c0014109800e166400240ed800e165c00240eb800e165400240e5800e164c00240e1800e164400240db800e163c00240d78006163400040c78006162c00040af8006161c00040ad8006161400040ab8006160c00040a9801215f400540a7801215ec00540a58aea0022051c573001102861768004813f0ba4002408d85ce0012045c2e5000902261538000810f0a8c00040858542000203dc29f000101e614b800880ef064c0024073831e0012038c18d000901be0c4800480db061c002406b830a0012034c1830009019e0ac800080cb02bc0024061815a001202ac0a90009014605280048097028c00240378142001201ac06d000900ce0348004806300cc000402f80620002016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14b62968ae4892b125457045938f4a2b5a2c8c7a315ad163e3908ad48b1b0004421421b84362a422c5ca1915bd162651b8ae08b0f28fc570458594722b822c1c21d1561160600288888aff28d45704571947a2b82112c2250ae1040e0818ad08afb19ac568457b8cda2b422bcc7f515b515de3f88ada855300041544575840a27ea2b9c1fb02b515be10086fa8adb07b403e4107820e2b42080c10115a104160828ad08ad707a401c449b89362b820cac2010329073e0e78ad48393072456a4075800601d20e5c1cb15a907360e68ad489a3134457144cb89962b8a267c4cf15c513362668ae28ad307ec362422d845a2b62117c22f15b108ae1158ad88533001c14c44d389a62b8a2b3ca1b15bd159650e8ade8ac71c7456a45618e2e2b522acc71f15a9155e38c8ad48a9b287c56f4549844a2af2004c0091585151e3fb8ada8a8b1e8456b4543942a2b7a091c12315a504860908ad28a4b1494572426184c22b6a131c26315b515060f685f88a7b1fe456d453b8fe62b6a29ac7ef15b50b16004857685672b7c537847308c1013e02785bf15a9094616282b31956328c6508535056632ac0888cad15a632346488c7b04a2317c0698c608a6b2b4409b8ad285670acc6464529850a099201ece91007a3a4a293cadb0fe22e5c3fa41c7838e2b52182c30506160762125cae10aba2b840bd824a8a3b033c06581d88a332b44400860d0661145e4d78ba913691456569828f00ba0482289cd250eca349a21ec43d03b114460048576824f049c56944ed89da3022159c2b3192913162628f528a1f13147a84227844e30d225dc4bb1889143656c809b051e12fa1a6ce3f069a3902285ce9112fa3a4a284c773040e078427fc00503bd13be6da82891b6513266c38d631ad503fe71f89011c8103f656880ff163203f224ec00106b212a224bca8509fe2b8223ec2d9093911ee27e82be865305e456c42bf89a22d2c26442ab86522b92144c82515b60a2456c429795b609ac227425d95b609ac12e827d8432085c0ec427995be10e426f847a84b3125c570424b8a0e11f2124c1e90b51090e56b87a9171e1e92119c6d10f4108c6033808903b104ae491892103b5044e5698297162604aa085c3c3077e2bba06cc9b3175e26ba005c23109de044c119824f19a6090c155824b0016092412c8279196632d413e810b18c2317c6518ca1186230cc06c865f15a1042e61c8c4d057e317c6508c4102162b4a15fcc5b189231646378c83191a3262125c24b18d20afc0888c7e85570afc08882ab1906326c0058cb489df06ac67e42319a22343c2778cff04623402277c24f199e0b8417482c7835633ea127c2c709de0acc64d824f05563212277ccb10566325464642b3849e320463f827d04a30914632424f848a092c6354245856613bc284824f04a213b41224509844e30da277c4bb188d13b660285d3180d13ae6e080071b8513966fd80051bf9138e70488991c1513765698ec3084a3b0226bc4d715be3c9c5388f2489af3c941ed8f26898b2b947a784851e990af67b782251ee10ad67bb80091ef10aae1258c6f057a12ec12c8c4a84970ad412582270555092e25d8c48844f30c4619824b01062b420d5ccf1035633c41138adb0e1233ca0d5cad519e606ac57142959bde0a5457082db1bd912fe1148ad8897b1b643d044bb9882027462144b99942328c35d86b503c112de71c8e4d1c9e38fc7208e33169e38aa25ac893139616bc46744b383c207f40ef44ab939616e444888ce89530b4418282a8831b1b843ab418795be06340c38a14894f1e9c56b44a58db21e9a251c90703c112860be809d0451127e78484ab1e15126624687ad06ed124e3cf8ad6891b1ec43da83348913024c0ef44879aee35e43dc8ad6890b14ec2398ade890314a4572447f876202341db447d85b2125223cc71b15a911de0d3870915b511ce5508ad688e313642728aee88db2b8c27481a1099511ae3388ad088d305e41144467817a03040ec446588a611440ec446389b6139c5774461942e2b7a22fc6b70d722bc222eca49148a290c52381e10d621acc57843df9e12292c78543dd936e2e244dc43db89c62b8a1c6cae309a22d34265437f86b60f7a1a1c9dd13ce2bc2094c6bd0d7e2bc2020c89103b500fe7aa855f1ead00a627d8028807b26044bf81e080770cd446840359a563502014c2d90685009e0948ad2804b0f7401e8ad5007e00ec5688035008200a40158025004e2b941bf838d06d20f6c3698ad687b70f6c56c442f95b61bfc3fc43db95a22b54572838d13960dfc568842f07b62b6a22dcae3088a13ec220443390da2a0c1a843e388660f8a22bcae3088a115627e844087b722341a7864507b5113e12e8ada889b2b8c2648b5d099911062648ae2886f3ce410d8f3a886b2cf412e442f95a60a14095442d887214b2215c88d136d10a674883c71d25109e569828f025510760958ad2881f0d6c294412595a62c4409243dd804e009401a83dd052e103c56c437f86fe2b8a20ace631cf1103e5888ad288173b341028ece87e33d641f84409888a148a203cb530a550fe621c8524875b0eb47b143f1875a3d821f3ca4514862bc21f1c5390a590f8651d8ae085770aec42d8ade87bf14e429343dd96262b4a1edc66d11a2054419a43d58f021b121e7c39f16860e821e6c75f0ec6)) (q (ReplayFast.packedGroup 6 0x19be57184fd0cdd182e30589468d072b442da88d10cce04ec5bb846a8d0318042a0426195b6096c59982608b5716ac124467f90ae19f6467812d11ad19ee57181a50cf32b8c270838c8cdb19b457146778b7229bc467467389ea1352338cad113aa16e4568860d101a15f2337cae303621102336c1b10a0a1102335cadf10ae1b64159466995b215740bd850c8ccf04ec096857a8ccb15140a984a68cc724344848af08cc32b7c3108628885f1ffc217465f8a46155456c4657817e030c0ec4655892e1332329c9c1139e0f9a251c4a30f661edc32944a38f5e1edc3dc87b309462bc2329c90b03c1194624b850511d511d622c84750a59193e56f85650c42047c09c8560845b08b4595822e8c9b085410985a88c971ffc37f87fa8c93125c26641cf95aa072459381ce88ab067422a46478b5e092231dc70d0e16076a31cc70f099518de0d081d88c6b2b7c57883e714ce159a319c41701720fb2318c7070e0a076a317c5b1049116ee28e85ba8c5b2b7c54f88570b1518ae0f0833510c623d2314cadf0a9a159442986d703c106462b2819108c1189e4df89c907cd18964fe89ff03b5188e426858c8c3706c40ce8ad50ffe11dc29e459f9096167a0fbc9fd0c3507c60f881f7068918865238a4903c1187e426859e8c3b091c568461b909e167a21ec4cb166e134a21dc43b0879185e15682a88c2b010c061819b0ad5184e16b82a887c70f8c572461195ca1554291860f842a084c0ec45ff83ce07ac1a245f982ea15ca2e2c1e703d6077a2dfc0d10b77105c1f6453f850609ac0cc826488e711cc29f8ade8b6701140d9856a8b530c3418781d8820f3a74214410195a2041c58681008b4f2b842ae8179092916967748efa85db3b7475c82ec8a1f3a5475345099cda3a1a275ce6d1d0113967228e5a89c7386c71744d79c3638d2259c4eb09c50f566be8d9286ab35f46cc42fb9aa6359a175cd531ad90b061608d40817b02f468e42e39a0a347216ec0bd1a2d0a9e6828d16852b0a5415382dd05d6379214ac2951c390a9e17182a70b7e36aa171c2cd0b763652166c2cd0b6635fa166c2cd0b5235a2166c2cd0b4e3552166c2c10b4a350a160c24d05c634b2126c0bd059a34620d5c1ed00260c0c12640bd858206ac6834039801e00340f4805f05f600e203ec1ed017a01fc106807c86a70d54482890f06a612ca179c76b03fe14220fdc70b13fe07ec37186d107a9091612285c484f70914648827b09ae32a2160c24505820bcc64944c589ca131221bc4370a1d17de272850e8beb3c1c78b45f39e0a3c5a2f8cf071e2917be7828f148bdb3b8c77a45eb9dc63bca2f4ceb105e1179e7478ea28bcb3a3475145e39d1e3a822f0ce8d1d41177e7318e7a8bbb399473c45db9c7639422ecce3d1ca1175e71e8e528bab0b9c71342939b3e0a4a2e8cda1052517366ba8d8a8b9735246af400b801634e22e3c00b1a6d171664882c0848b17141228c668b8b318c63e42b59ece0ad2174cf6505690b867b38f6a858f3d947b5424f849e3482152c24f1a3d002e127800b1a4509461528d08849f171416382e905c209441278cd08b8b0a9468645c3854a342a15acf6905690eb67ad83ac898b3d2c262450f9e921312277cf470a1d13b67a2850e886f3c8c21b44e59e4210da26ecf1d09d912ee78d84ba85e33afc17842ef9d7a0bba205cebb08161374763440b88163b4a173cdeb05cd0b966f482e485bf379c16f44e39bc60b7214ac2eb09c613946f082951be113962728dfe89c7138c70642939b620a4a161cdaf05850abe6d682ae89d736a415342eb8b7e0bac2758da709de36da275c4eb1b8916fe6c885bb9af616ce6b285a99aa2169e69f85a59a520b8e68a82cd8356340a160cca704f506ae26b81ab05c60b346648ca5058106ae0d58cf489af323c179cc6318f1089e5fb8226857b2fd411342b585e60ad415e8f74856b0ad47be42f385e6135c15e8f7289af0ad47bd4437886e3cdc26b8f2c886f10dc7a044ed89da3cd426b8f2a89db10dc79f44bb89763ccc26b8f28897710dc79e42f185e2137476542f188163b5a177c2ef09ba3b22177c40b1da90bb617684dd1d890bb62058ed085cf0b9c17682951bf10bb62728e0685cf138c70a42e585ca0b9c14a8df685cf139470242e589c6384a16fc2df05ca0a546fa42e589ca380a16fc4e31c210b7616e82df052a37ca16fc4e51c010b762718e0e85270a4c16e84ef1b7d0b762758dcc85870bc416184ef1b790b0e2758dca855f0bbc15784ef1b750abe2758dc8854f0bb415384ef1b710a9e2758dc6854b0a941738251199a0b7a152c1ab19f109ee13d82e505ba0b0c665427b835633da113c2af0976089c153827b054a13b2225c6dd15ad10fe2258ae1087e280456f45a39e5e125c7984425884a2b4a188cae50aa20c422d0cae50aaa0c420adc1fb035e05d40ad459f800222544348842852f2b6c0d28296831b1d740c6447d95c2154423e44a9800212a22cec1ed0166025403e442d95ca14e4216437f86fe2b9222fc1ed013201f222eca43148a117c22e459b83da01fc1ae807c853f0a7c56a422995b2122c248822886e72b941b98314853b001414e432d865a2b9215fc2bf15c516661db8b490771165e32c8783053516561dd8b13076904960928026816307f4058452b8a562b92291c52315c9) (q (ReplayFast.packedGroup 6 0x20761ac83bc90170f9c22e880b06611126223844903b12066064856c902f1834402480f8b6a2352402c857153e251a3fcc44515c11fde26f84ca8feb3ab417747f395be188436b858a8eaf1d843ab47f188360fb2069c0c9019a076205dc0bb01a62b42013cad3024e2c2401344bb897617aa3f7c0b503361bba3f6c24d058200d40f78d128ea73a64205c7531d52102a390ca5b1e1508b61168ad88d9f1d84367413d9946328409e8ad28e132b7c7728eeb1e0617d42fb83ad0e120fc4276872109b91fa671f89011c81143e71f8b4f1c810bb628782ec8fcb1df4020c89300811f8e572852516aa14aa09bc1370d6a2b42081c10315a11f6e6b58d808e3f2b542dc871e8fb31374347c74f0d1d1f5e4dc8b83135d02c618b80b0813f125404f849a8fa3249c49481da808b06e40068301008a16b23e6cad1101a1ef23e5c0cd0ad51f2622386128e030ab419545ad83b2119c2b542498b9e1c042d682488f7f109401944ad895a2bba3decad1139616e42bd47bb938e26c23dccad90aba11a23dac0c90f591ec66bb873b1af11b6e3d5810082cb059436d8ad48f5b025c2b647ab816602d40ec47a99e223ab478082ef0f4f1d3c77747a581361e523d1c80314d615223d0cae109fa1252257c4af14962b823cfc65b0cb2076a15bc2b707391e760908b1902451e6e3ff85448f2f0b6c2ca4795876e2d141da439d87462c341ce425984b22b7a2c3c2db05b216165708587172216123c9c09b076d1e4604d8ad28c3b2004306857c8107020c30e478b8dee000c0ef42598b162e342a6407180e209623c3c86b0b191ac64f084328cbb197435881028efb19144e589b08ef72244311477985122b6404d84be8eef1bfc2ac434f95a216e41a746b18c8a1ac4568477595aa05940e5444b8136048a0b2c16508962b7a3b7c76f006611fc0ef40bb81762b4a3b8c0ff1c9119f646b867d03260782108c21115b11dbe569812f0122049a103cae5041e0c520ffcd251a4e07fc10381de8edb10843adc09b076101be0e3806f03911aa644689cb13651a46099813515dd1a261ac82d70c2d166e04c859a87f32b9429c83f8880b0fdc202888d07b917a656f884d05650e661cc8b5107350f2605c80d115a2034c29e42bd8bd20af41e445e995be0af478185f50e421a222d1c2bd0d52168c7278e611c921a422e1c2bd0d11131615e84c489771aa42f442ed8b461aa417644b3857a12ea205c6a90815094e12985c2852b1aac259422784a61aac11382951c690b7e35582de859b094c11382cd1b310b9635582e48bab1aac2ea42a584a60a92128c25304a102f611382530179093e129824e85bb089c12982dc8eab089c12982cd1b250b0612982270581093612982270499044612982270221172e00585ca8bef0af42fb4437857a10da26ec2bd09b917b62d185ec8bd7168c2f542ef8d520bba178c6a91d660bc23a9c5a31dbd1d3e2d18ee08c7b18f432081da8e9b0b5c1d8474788ee2b540d28ae2836f06dc0dc81d88e7f13246a68d568e771edc3d981e08e532b840f0862110c60f821baca8508810b6e16d837482070414581810288f32b542c78b8d08f10d4e71f83531c810f4e5718505036611021e5c3cb07a62bba13dce69085209ea392cadb03620a0c13147219e223c4c1ef8ef91df91c7e40685568e3b3c2437b8f0a8e37089c129824d0a2600d238cc4cb16c2133238bc9e113751c561a687139c66385c70f47119116223c0ed4703949612c457045c78ffe2b5a005c2530b8e1c4468986cb0e06002a388c2a500151b2e0f78cfe8b472b8c76c843f1db5094e66285a3198a331c365825315ad1b2e0b28ad48b472b7c2258cc6857b168c5714227844e1b2c56885bd05791aa675b8eb50d52276456847099eda0ad2381c251049d1bf62898d008df72b8416c84fb092909c613886a10a89015e02b80250ad51be6572855107c51bde5318a6103c10b3e16783c10b291bd6651813719411bce1fb83ec8de3017c377c0430ad5091e123860d07411bb65bb857a8c532b7c56b80e101d61b5c3148177094d1bae4368a4087b729c41ed436995aa29bc36c836887b70f6c56f418f91a2063c46741698a8a05a42c946e9808e15aa373cae3034a1b9627084ca8d23397c73b8e890d211b8e19a81e110a6235a36ec5530a5d0a7e56a875d0da60a7c5b7858e8d2f2b6c14186968d9f1d740f043c99e0617d43448f111e260f2477b8efc8d9b211c2c6427b9ce209167428e9882230914088827a8d4309ac3508ad68d970af402782268d93387c71946c79e12298c78541ef9a4a07bc69343d79d220f5c74946c595aa077c2e28049039d1b0e7758efc8d832b4c04d81208d7334943b98d268d6f009c23f83168d6304c4569420b841608340ec40b1811e02c2357c8ef174223c21a4cb7506911ab6692876b1a4d1aae6ee82bb1bbd1aa675a84051d6d1a9e6bb87b31af115a636385688d23179c08385e91d5a17ac17786908d4b215c351c6d71492150a350c6d915a91a7e1358ad504e2129456b416d82da129a34ec47715a91a6e7448e9c8d332b6c14586978362096a34ac4fb09a50b5616a82a887270a141c94693866a078443088f48d2317bc77086890d1f3bbc346cf011e211a2e1ec81de8d1317dc26e83ad09da0b1c1f882e88d0f0a1456946859aae35aa21ec43d15c5) (ReplayFast.packedGroup 6 0x21ec437492b954a2bc2492c6910225247e1bd8391121924761968ae09237178425d490f8c8a0e4c569416b9a2605aa08fc11f066123be3068233953e08ca0b5c2dd02d522a62c981de87a33a441e88e9282d700d437e80ba82bb05ac0ae485595be2154460476b8ed61dcc0f047ed9aee3602131c26315b50096012890e84c7099c13f82628c87190c2d7857c8e37062c1f04531923227844db452b861212a2276c4ed07e112de57285310a9614aa1afc8ef115100fe1af803f096d17d601f85f4817723bc05d87ec8e1300fc38442bd807e0af22d1c35f007e168a355c8ef01761c6a2e1c03f0b8513961af84e4844f23bc05d86ab044d0b3605d88ef0599177e1af85de882b0d7c20a40bd817602f216ec0bb05b91d5605d88ef0ea90b0605d88ef0581093605d824c822302ec088403591de00d22e5c8ef0b95002e477800b1a9235821d6c03f07590fc601f83f0922f0d7c72f491591de351a489c8ef1a8912661af8e60868312641a08376921f014c2b5490d95ca14b459f852492172b843708a490ae12426108820f0a4d15e611c822a8073011c01c4177902203442bc416782ce05dc1f046f78eae07f437b490790f610ba194c3290ef11e862ae87a086ab0d54157490385ae0ed220fc41f058905760ae85728a1f143c715403f807e2b6247bcd71099123ce30381f386fa17e20f8c1f103e6042a2fcc33116da0c6a0b6c17702d9164e1208ad886fb15141be859282c305842fc48ef9a76084469e48e595c613a421e473f9ac635bc39f4639887e18e246dcae506d6155443e48c5918a2b4a43ecae510fa148a46cc13f024523363d38f00912f225444b81da91932b9421c88c795ca15541bf48c58ef220cc29d48c195be291c2a6427995be0ae413c4637835218da45fc3d5052901f604c835d00f922f656d828501a60982124c643112e0922176c4eb05d9096656f8a4704b10ee643188f0833f0ee458b83ba831306240cf8584915302ec2898ad503fe04f43f648a39aee08f46bc48a1848235346bc8d570fb5227e56d828501a2098244dc285034a09ac05b8264835b062c0d68584911302ec5698c8d0dea0932443c3db099916360ed87d10b1922162aa850c90f321e405dcc5f18c202ec56948299ab235ac41f4211842220a456d440f8aaa103a419c09b1065220e40b8e36910314e421c83f9167e14b243fcd8f0fce363243ecb5f090121ee3c0878303b521e60888c8c90ef16bc44989cb11a919ee57184390cf521d627484cc8f8709dc3e1882090e7227c450857c8ae30f845d285708c8f173c323475b8aba1d6a323c6430c8d21c616c855d0ed916661e280910b3121be56d88010a4d21ae04d83b290c31ec442dc2af1b02365a42cc35903b121461ad884e87670ec45a883b2909f0d1416783b70122077a1d1c5d300be23c202ac39b00aa0e8a157c6ab055d0a56355829485871aac16145d18d561742149c6ab0525212e16c83ae85530b241544847876e0ed421282db11e917d677b8ae105ce3c0415e85f51dd6170c77383df1e211a3e067805d0ad511f657082d908fa01b424a42258a6e08922eecae30862138426744b79c3e38e425b85d71cc2177473a85e11d1212ec74e85ef0fea1a3c2e14757895e1c0c0ef443f887e2b8a2c4c5c90ead0c9619285530b11211639d8ad68eb31b843b387588e4b2b8c27481a509951a5e56d872516361a5a3bfcd250efe349a421c6a715ad210671f890f1c8120fe6c18d4d05f51e2e381878a907b225c2e788ea90772b842bf8bb30b1120e64e1888d07b91a565718695166a116a2c7c58f16de15620b2c16515ad1d7e4e1842a864f1d7c3b183268f1712bc3c5483795b20a14035c22f00d612fa31cc639071920d657184e9034a0e32419c285097d1e86570817b0f4110ae4f0842a80e32b840b980708d0f1a1c130450795c2141c1a348318136105c1d846ab9b4a09dc6d1424f8d56093c4178d1a849f093c699482f9a4a349c59d8d1286bf395c72a835e8e8f1904323454395be1b6442b84618a862ecc23046398e8e18e456d482d8272078240ac81508811e163c28ad915ca154c1b08408868f2b842a983468b57224c2d54695888a1a52415c547133e14f232fc1a90cbd06ae3d581aa8acb2b7c2c58b9d0ac920a63c28ad68c07180c2a048279a020b8c56a8d2f1a6207bc21acd13054d031656d80c504d6097e56d843504bd1eee09587ba87270e4c56d450b9d323a6c2858e7d09d5209656a875d0daa15620fcc84d0ced07ce0f981f90689208656d844f163e098a3a7ca950b0517362e68d631add17b6232852282a315ec0a8857c837711840dd85668bd72b7c1f38af1152a162a178c2f10bd90b7e17885ea855f0abc16f42a5854a34ca355c24f1a6917b63a785ec85cf1d3c77842e585ca1aac1738e28903f0b94712481785ca388a177ceaf05dd205624b8ae2902302ec56947f381762b4a13bc7f315ae205413b8ad08fe72b544088ad68fdf02ec56947e181c21fca058c0210161041656881310f560412378c9d5102d197e05a86f088ab1154571442f885e2b6a30fcae50f0a197a2cfc9210b3d16ce4fe861e895b0c042d941ab801a06aa22fc05d0fdd0db617e84470d1108367848f0b093e12b206ac20d01aa0db422f41f7924207da242c4850901069e10881a70fc2096a171c25305c5)))) (q (q (ReplayFast.packedGroup 6 0x2bc453285668327010c07e414f9386215c571849715a2053c322867d15ae2a7c378899f0c1a20044f685190c3a0d840ac85b515b223bc0c98ad11386191430e85b506c2200430684970f0a154c0f9888d11f225dc3c8884683272b84310819315c21bc44de84b50b2e18920c9c5550536062c0c9871b0b2e0274446884685370df40f0861f0dc20a6a38dc6250ef6076a14dcae1087e10e432e829a8e1314743f846e785be1fb233ecad1029e19144e1888d07ba109456b899f15b210ac569853186b606f2094cca302523282264c3db11ad12d6570831d12aa25644f944838976271214dc71b03c106d620a8913139d053e0a78ad315aa269456c414f95c62b444e1814f11322b5c4cf8ad3036a10ac4db842506b606f456c414f9b1e3404128824f0016344c68d8879054e243c6ae85cd15c62b540a78ad515c62b6c392845108a627d4569826115b1053e70b83ad15ae053c569845108a62b6c069826115b106f62aa8792836b2b5456d81a5110a2b620a7cad10de22a7c56d81a51386215c26586e707b612d42418ae10d46223446b867d036a05640a78ad315a2183454f8adb034a13244d889b7066206f438488130536202c312854c8993221456c448395b6069426583db0dce3a9478c89c309f638ac07f888d0bb6120c56d81a50a62221456c448395a615441ad8e7d09f6215c4e1888d11ae23e407f8e2b1dca267c70b8d8f0b2a0b3c241848f0ed63c2477c80351ab235c4264897f102e38dc7268499059a24ec70f8e331e86168a4fac0d315a5255e56c85550426255a4f7c86d13c207ec4f749f38dc220ea4f8c213065927be41e81da87070854196437b86f60e0c1db42e983b607a423242c7858e0ba23f6c2ef138115f62be87ec8ed309cc08047678ece1da457849ed95a227542d7861c91df2b5c3c0880111dd26760888c8c833309ac0cc899c93d714dc45049e982220a9a4f2ce3713bf39344894095812a15b2119cad70f0208ca420c96f122e210427187b1117d274e1ad810b076d25d64f0883891432b441c883970a661a44081483f9d163a72013c09b004d080e69282031a4d1e2e26b80ff12dd15f66b18ad90afa228441f45df92ea34922e8cf090f163c2a2b7c6d70add06ae009801503550116008800f00890b962e882e485270a4c17245d58ba217521d6c2930ba90b861d682e0858f0eb416344998932177a48ac4991ced244e24c8e74854b0a9448a424f849e2452161cd9d0585243e69889128abf157c56c48c5918a2b620f9c1f315a1226e4e98ae4908f1e5442345ed8bda2b92321c64315a122163f9890e9103221456c47e1841e226a3d0c7a115c11f0e4408ae48c8f224c323440f881e2b9232ec0eb0fc1110e322865d15a102c600f80b082c3110c0b0470984221f0a2fcc5f915a115c62b88ae083471e9c3844039834600e24d3c049026207ac02c8074852b269c14a475990361d624edcad113aa18742d7887a8eab2b4422e86210c1217e2119c23315ad08d63aa8294832b08d40ca49d9954e00224ebcd8106a90b366b18828855f0b34157461d8c3a2b424e9c539060624323f1c5390fc524be6bb8d79090e24ba4e7c5e11d1212ec74e89c58fea270677b8ae115be3b941ef868c937b242c4ddc31d0de126d601a82ea9357278441e426195b60a141078260934f35343aa480b90162b424d2cadb041e227a122c24505dd073602981de8397073458181ca904f209c48949179c96245a4d1cc8d0221267e5ab86f0914300d400288a103fd04fe651813f194100e60668038933b0a2c132499b826207ac03a4143994205060a0814293272b941b5887c92db25b456948a98f3a2b4a2e0c5c115a508f66bb84a31af1065e11e88a882c3065c0b04991882e1e4a118cae506d6236c30882150461263e64680ba8f3b026c147879c81cb042407280ed0e5115f66b18d81107e15f43d8498d9ac6340456a8d81107e1a9c25c80ba87ab0a541ea898b9aee35e43d88241047a13fa4c4c2e71e01099e133826492f3083c207435f98ea34044bc8035000a0d7a2bec6b90069047e08f857c930f0b6c1d947718ee2245a4c2c04315a1260e719896e924b2494569493d9c5603fc49e49818402077a4bfcd9b05851d5e78487571e1500fe7a1803e8c27184c0ec474d8aa20764184874c92fb34bc489497998ea2b446808ad5006a02ec35684b892eb0bcc693496f9c92245a4b6c28f054125ae4e1879f05452596153803492c3013c02688ce92bb05644a3495782ea14324a9c51d0f59253601a8d5889df00d417d43bb868a0eea1f8c4ef07e125167108e3292873a144a0ce49122e39c249fc62107c11dae6928d2703fe07f43b5493d9c66168a244ce850ea50eee1dd83b70596122249dcd97055d24e601a8d591ad524de04d88368287050c577468d8bde1e9c34685c2926b16d446846f79e121bdc78547c986de1f22499ce731d0a10a474c448d8122009a1a0c05d016a12b20b0c21302c10296246834081472b4c04d80a50226028c348452b8a560762052cad3024a02943ce45c181361e72052c0a50d2116ae2e085aa89cb138c27249318f3a2b4a331c66311e9217e5728361110112f656b8a9f0979164e6bb85931af100264118008906720cc56c46cd90be1b321fdc36b07f618ca48dc41512350c561b58314925f1ebc578492d95b6) (q (ReplayFast.packedGroup 6 0x21942c245fb9d1225bc37342238bf6088a52ccae308822cd426946e79dca1b9a52bcad710f620dc2a24a55938a115a529c201007905ae0b589648dcf39f4083827b0dcd234e0db84408f1b1e3c3c685f88d173a4c1eb868a8b3b2db4469457b850a082c12d423b862e08ec34845358a762e6429a4331900215ec19885b50c0e18820d7cae3035e114c15f44df95c6137c21c843c80ff01fc2ce4a519e223c043d387f5149f10a474e4a4d802e004418485550761292e1ed84ca906f11cc486408d884a105c4d9403395a6034420b836b15b20a1441880c5013600cc046883703bd29164be8513104d290e0d2870f15b525966898ad519fe144c4b2445b860a116a520c4f309f21a4251fc84d0f0d28f616d886d076908fe56981350822049a0e6c47f039a08fa51dc1730edd28e63d0893a940710944f083b686cf27841b3476d9d36102a2e3c0830b8e15123b4c65d03c11ade56987ab03b20174089406f95a201bc18b81008207020408140fb860a280a07cc0f901f6072211fc6b715a506ae56880b500862bbc3488768812f025c0d5423793ba26ca058c0b1046e08fc57740fd809203f20b6c66502da0782254c5550ed9018622884a8806f018401b83b6946f05f425f4091803e00640488345076d28d61ac82d70b291e8643c82531a3625f4166444795c20b5c22387a08eb70b5c3ad46239e221374311429f95aa1bfc14f4a298b7229bc3914a258f061502511cae3033a13dc4aec4db09992556715881f12a9203e47f880e8c132b44304895d0661288616682c2891b2b4c097848c8397358c11a41c783962b52078c0f101e6071a347c1d90b521a3a50fcad3191a1bd416e443195c610c427e84d089cb385c2724623886e13b416342238c321502110c8690c4507fe0ff851315a904861118221024101de04e812080db01dc036822a943b2b640b7850c94370d5c2dd4a19868a0e72039c3b7084a23aa034c06900e608aa50bc8950f3d11e62db84788a87150c56f454f95b2153c3af4975923225d220cc4190a9e144250ac0b50ad5282620a85e0940b06742e281e49407197c0ec45598ffe1b642ac4543953e150a25ec60d0979150e56f8a6f0a85107e2ad841e9403102c4a18e988c17246430549fb912221ea4fccad10c1a0d3a4e2c1b3138927b656c828f13d911f6570855108f927de5698063051e273a4facf1909b91c863908f089267196c32c871a8cef010433b41a39ce63b944998e8508163a7c3fa82df034527ce57085510df521d60ce887493db2b642a9817b097d27ae6ab87db12752796171851312f91b7e53984d28ad31b7c2b449cf95a610842e049c5835e07624dec41307d9269656980b915a60a3c04d84170edd15de40086450aed25ee6c082c292ef205c4f249559c6e233e73e88ce8c832b4432089ec8fe32b444ea87f092a716d42bd4497892e2b8a444cad118ee2222362c01b00320074362493d9c9a1262467ce1701fe387c7268499127922861ed84e910ae233a409c4390cf11fc6321812a89cb38ac07f84e487f70bfc1fd47ed80361d5a170c63d10dd0ad617082b48f5b1554184852e8b473d0c2d1475f8422148a379c7ad15ad1b7656c80bf06b62b7c3e144c9866a204a10bc219042d130e239890c818b0dac062403f902e00fa25ac5af0c49050e0a18ca286f7358c157431d85860b92174c5cf0e8d09d631b84ca83330b6c4368830818b105c0de40c3861a254c2d440bf95c62b5405f80c501862b6426182748187031457180bf111a13f457089c310ae2b5456b8a9f15b20ba41b5819901860c34187861085d32b543f88839084a2b4c14781e30b8109d6229845115a6117c3d58465042a166a0ccca9f1386215c305837b15a5030e0ce84cb01860f6c27086a3066905a674c82ee82b302dc0cc40c595c602fc28284fd15c22b5424b80c515ae2b640ce8ad1110a0d84378860d133e2a7c2d9888d13860ba440085190c3a276c0ac85b502d22b4c18e82750c550ba64d28ad284eb10940de414f94ca290c2a640c595a22b8c05f888d15aa06744e18ad315b2221421589b7084a2b5c4cf85308187067426588e5099102fe571849715aa053c56c827515ae0ba406284b515c6053c56c82e9169a0d8420986f3018602fc232849d0c2112d636e8ae10b662a7c4e1885713de278430285970866251c2e484b48dbb2b4c1bdc36107ee18cc261855506c20fdc20b8633037a19341c5852e818b2b6c0d280c485d32b5c571827515c22b640a789c315aa22342d9837b0fe20f740fd84250aaa2b4c1ad81bd07160f1c207852d100a085430282e8874b207c71b437b92ea1d7a13acad9029e2b8c5b087ed04ea2b4c1fb836b082e18cc0de864d07161b7213acad515c6270c0a78ad90fe21fb456b855309f213cc5b08839084a2b4c04d835b06f60ecc0de82d707160f1c29782130f560e9413a84e70449167610a859c9027172447847f195b61f8456947ed95a62b8c27d8ad5029e2b643af849713c2223442b89c315ae2a7c305869312ea13e42798b6101720d843c2890d0a6e22843d6c60d100205a23afcadb034a09ac12f80c50fe61d7a1d2ca9f10ae251c378808313d6040c1d283c30d211e4e13a82248ef7114c232872586121eb2295c4650a55085e10b83188c1725ec3054693866a1a4c2e486ae8cfb07ec0ed429b87ce) (ReplayFast.packedGroup 6 0x173439f83b505ca019c57981d903d2109428f85211e862b5470b8ae307b6205c22286371e320cfc1f28ea50852189c73481b51cfa1f4443686ef07b91f6e56f843915c51f5e570844515c51bbe45883ae8c4f04ac41c43b592fe29cc6c6433f95aa010c26681e3142a2b4a19dc21f1ac635dc3ed41e3892e109468085d30676078c4758d1305b621b41538035003202641a2859515a5022e56a8067010a2b5c4138d4d1aae2bcc0ec8aed15d6109415d851f0a4210fc1088ae3088a10b45708adf0c6e1534523808b1a020cfc5598ab514922b5c1808ad30dea32343558c771002071c3eb86ee867f0cfc3d58ad281170ed424a8ad91ac6083c6b58d8d127636046bb8593043e022c53e43b595aa18dc28f8521085a2b7c2228ae100ce07642128d0115a61bd41da83e50c4e19144c746279366189c3fe890915b10ed63d5833e8117022c1da498f98ee263a377c0a504850cfe56a86ef0ba61094680833f150623ac4368ad308be00943cb8d13068a0a9c04c80348a9b153456f4af3842a2b62576c2cd12762b641078d8c95d729cc56d4937926e2b62574c43f088a161250bc0d50c650a1e32c865b142e29c20ccc36b033109fe13f828715dd2b9e21f820688c3118456f485d851208aa424cae50c1e0c522c6c85d1092163256ecd6f1b09260e71580ff13051be6572835b0df10ede572820f1561019644c84568097012c03283b6959b2b8c5728acd08a611440698ad2959f02ac56b880110f6180436b8544959b095c5608ad895972b0456c4ac98dae1ca20cfc357033d2b1e70b881703692b1630686749237176c48d454995661522323c64715c517ee7348e7d1c2e03fc70f8e4d1c66244c2fd41b59dca38ac07f8e370bb606d2323c50505f2191a419cad90aaa20ca204c40915c90cf619c833d07652b0e5728551080d2b06572820716aa101a55fc2d10c2d2af64038ad710f61b64300854495770c5457241ad9002272c37f86d90b720d3c51481510c021b3c429867683132b8443281ad03120a72551c80115452ae64e5842a86ab0d5456a411d823a23d255bcad50b721582558cae50aa6101a533c1db0082299a557c6d5145104360868c8d19421aaa2a6c54d171e159a556c9b3176226c2391c6d90e452aae6a6837a95530f6c33041b59c9a06d2553c8a309fe1ec2551c6070bf12a8624b84d091b32b54318871f94de1b6438f48b395a6016446c47e38fc62b922abc8b31162155a1aac5b90aad0abe3558d4d05f621e413182cd15ae0d5415785930f6200140ff47f78fee2b8a15cc2bb0572153254ecad50ffe0da254cc09b15a52a5e0ed871105d10bce6938d251aee35e42c987b705e51a7652c869d08812a4e5ce88d095231b64404426f851606c405b826f04c92a3e56c81751101126e0b9849a951b2a2c45f48419c6625bc4208e409517164c53e46239e0217c43114a89972a1582543c89506cd2a161ad834507792a0614482a115b125ae095896a8813154420446e983520c04374491d950624745714a7f95aa16e41b44a7d8f622b6400188a303bd18be05580410c5d10661438501083119b657183050cd929de2e9805f0d6129d65718305088129ce1078ad894e3076c433858c94d70844155403d807a000c1f443b587820ed2534c3db0719299e3e8868a94c715441ad82ce86270c4c4dd4a5d80b2044a528c30f08bd1fbe3f78ad8947f11cc29645118846144246acb9d11a91fbe3f7820f15c910c627084308fdf2b943f781a50a7e22145684a3989ee140c57749b986c220da425c2db1095241657183070d29120e7728e8b0bce293c24145c39ce23a2c2f384bb0bde29442e1484192de21044828e3e8fe7102c383c4291d3118be383862e8faf071c3038334820726bc3eb89b90fe6273408140e385b210841de40dd81ba038c1cd49f18632137a01bcad30aaa026c147847f024600dc0ef49e58c8a2ad44f386a890132b54318855687a72b8c18583d28a93275454c8a6b101215224eccae309fa1114268459d851e018c0f2410395a20c5c08181de83cf1a040ed41c78b3a235a0b1cad502c6079c0e345a795c20b642d3487584260854182416b90f205aa355c6ab01762b523d0c6f515a50a961528d25049e09446808cff1672349a0e6c1cd15a50a6e14d8ade855f0abc160c2c10f411a3e4e2868e8f270b0451c44c981c21322170c2e115b51a8e57283610a4508864fe82208d1727f451f45778aee2b6a32fc44515c50ba638682e88c8f21d4571457b89d22b8a201c4030f250e0e1c18ae4829f053c56f456d8d462b7a29ac9f115c9125654089d8880f2b94203852286cb14d456d407f86ca01fa030c36f00c101de144807687d70c2c32f43e98d163a42131c9e5104d08c656d820f04c5006600e801903fd0266011801f03fd022604c8a5d0ad9021e04380890929009e0138ad2833f0d140cf40d595c60c3c1868a6704160c1c1f283e907d62264572820704620cb421f84c708ca2b842bd80d515ca15542408adf0132298c0f6863b0c8e2b5a2bdc57b15a5299e5718307061e0c341f283e907d6226456d8ae50c2208c42aa864d087e11942228adf090207b404c856d15c2298c31d864715ad298e110892714bb0e241db464795be07ec54180990ada07b42cd838915a20edc32387d1147e27ba52dc37706860cda373c62103c2))) (q (ReplayFast.packedGroup 6 0x12c11740f586b60eea077c29b0c1d022e52983e880eb21b4541883c809309b42788224806b175c2ec850f1c6d00462a88850800b2b4c0088d0115aa08440778ae1191a04444138aed0116086c0f780351112191456c8d63008e083c1478d771af2228c2438ad71a9a363443787af043e09046ab893b15662ad46b58ae303c606744468c75036a2a0c002800300b207ac09880490f6224c403a88630551001654180471aee2b646bc8241043e2b5c4518b3f01ea077c15380050b92128c19b86af084a1e7423f805d06110aa6212866284373234088882715da344c10d42a795b22a9c02341b581ea0f4c153801503690a9e571850514e90a6e210809b05a2293210dcad71a022b5441382a7008e0bcc01a40a185920aa4050859481df2b5c0778d0115aa26744138aed008e0bcc01a82a71a26067457141e39a021aac4c6813f09fd075e43c82a681df03bc0888c8c83a72b8c27489d881df340456a882715da03bc68982a7006a2b5c17980468393026400c8a630aa20d143b5884f0b2a23e4212884a83371544085859481f30bf418081b481df03bc56c40f5801e005c0da40f186d620c2077cae309fa083c6c6893b104e35346ab833b15ae0a3c0bd8213042a154c5768ad503de00d40088d01008e08ac6bc88430f6e03c444c831901de2222078c45515a903be19a8ae3139613441ed84e111a22b7c2da86e2817f191443740bb95c613a426740858c8a27843544067866a24d4371401180222b842228ae280ab04ac05f405195be214c523854c8023004456f843915c500465718d01191a04444138aed15aa004468982a7006a2b5c179804795b2358c1078d4d1b1a27aa015c57d1275004656a802b15a60f946808c8d0222209c57686f50d5631dc22f83411132272c07b83e500562b4c02e8c8d0222209c05a801101da01446808c8d0222209c5768ad30dea1aac63b808b15aa0f940d4845f09822b5c40080850a36148410880f501de03c4023839b02ca2a7c0b640519a9a355c56c820f084e363419d893a80233234088882715aa0f940158ad308be130456b8439088a340457686f50d5631dc04580850a3e146c2908067087e1884023862115a6003456a804300221a3c02e8a83035202d40f481fb0dde014456a862d0c4e1dd421280ba80a30e7402a80f90b8a074c02840f7901e23fc2da8a9280a3014420e40bb891a171202acad500aa0e6c2e280f70391011e56983e515aa117c26081a9087234046468111104e2bb437a86ab18ee021428d8521087e03d407780f107362b5c0b2862c80573234088882715a6340456a8aed18ea02ec5688ca119461aec56b83e503d2022c0fd843f00ce14841af82a71a261ad44008ae3088a10e4310843508b2076c300819b0d7e1af409e800d0a3e0844023802b098216a418089cb13ca2a0c37785c50eea075c54d854483af1dd41218545014a2a545788a650d4e1b8a023cc8d0222209c5698d0115aa2bb463a80bb15a2328465186bb15ae0f940f4808b03f610fc033852106be0a9c68986b510022b8c22284390c4210d422c81db0c0201740cd86bf0d7a147c10880471506188456a857b07b615344e588530dc619440f14047899a075c10d80470f961dd4170854515662ad454a834b11860a6a10dca8315a207a40fd81db0c022004310805d15aa066c008800d13960d2c2de868f0f961dd44f282e10486159455980a5152a0a6c5788a13043605c437146ef8c42001432881e08d4f1d9c10d46518dc2242c1f083c10f2d14563e88ab888b318840cd800d08b2084424b886907c22b643a287430e72083c415865088b3145418284cd07b6116228ac211150621a41f08ad90e8a1d0c39c820f105623aa22cc84d0a9910d621c8ad707ca022c21f8435018e1c4221acad103d2076c31e8ad10c0220041a58873114a15321f2c1b508a22b8a042c88d01090cfe22e8330811729cc56d408595a6022c042843515b2083c6c6893b1a9a2b5c042860f1ac6022c033800507ca209c5768d571ad63604353833f1a022b543d58ad118ea12e405d8c8c867f358c56c8d0115aa355c6b5833b0afa0cfa21ac435104e0444646443595b2083c6c6893b1a9a2b5c3078d6300ce2b545768d571ad60cec2be8d810b26228c0ef813f1a022b5419f87ab18ea02ec64643e58222323219fcc8d0a2a044421a41e38222340456a876b006a0a9c689845f15a231d405d813d027e260425c41b58c1e2b62045c08b10f1043668d897c8117209c5768d0104a2093c6ae8aeb0a3e14847a180670e7e2bcc1da808b15c6021421f844508722b8456b8adf03f63c645718ad11a020944127800b104e35742e6873f05ca07640f48425021a16a418583011d4a19144e58627136e39a43e8842907c904365708ad715be07ec56a8ae30c6e3c6463a8d0115a604345688251049e002c4138d5d0b9a1cfc17281d903d2109415d89cb036a2b4440081e90fa229dc3c3856b03b616f419f41b59cfa10a420b84211d4a0f740da8ae315aa13a437481e3099906d609581b487cb39f4563433f8c020d2a0dace69158d022e3eb87db01162b540338085104e2bcc0ec8aed0a3e148457183db0c6e06d4182833e836b2b54042882715da06d42bd806715e6076428f85210c6e0c6419f41b5904e2bb40428aeb15ae07ec22c808b1a020944127800b1aba) (q (ReplayFast.packedGroup 6 0xe9420a8e3313be17844b78e890bae041c17782df0f4e0af420582cd1d49188e572835b10e2026c56b855313fa27fc3cf8a31145e28b45d9843f05ae22345268a35084a0f1c47a88fd00122ad45598837014a160c31187fd0e9f090c25385fd0dae117a004c8f511f6149c00488030ffa1a3c052874e80c32b6404d8ae515ae084c10a8a31145a18940f4863f06121f6c4fe809b15ca154c5718a2d087e27bc03080e3070a24323edc8710f5d1f5e4f08929135d1f3e20b8ad28f971e9c20582bc8f5f07a441e84250e99066e572835b033614dc296457995b20a042bc452193c2148231fc60f15b1180e31f860284eb09d457147a3813a2b4c56c8285041e12fa13ac4e904e91e7621284170a2d1e1e27e8a04822304444be890f105e27a23bfc6e31a36243c1368d0113d11dce264894d0a26340212bc5cb04ad1bbe28885750b9a1cfc37740bd8dc602f23b7ce4f12251ce672789148933393c24c47079c9a245201ac81f00691b6e40f8e388d7f205c01a46ab902e38e2161cd83058518be6c1893a854b0a946ad458d854a3572005c2a50015093e1278d5a8aeb093c6ae4511849e002a175c6ab05d50bee35582fa89931aac6ac42e390f20b8a129c87904a5044608882e2835b06b4568433186622b42160c58d03b50a9e1608aaa844b0a9c5714095844a2b92006c00d012910ee21d8ae2833315540cc44bd81562af224dcad915c201b424d44b793e22b8a22dc89714e10ffe4838ada87ef116c571437b85820dea1f2c4bd15ad0f364e8857486af0c1c57142ab85562b8a18ec81315c50c560638ace85d30c5457242cd86ae0fda146caa315a109f6146851084df2a6c3d140ad815a18ba134c0db0991098e066830103720092110c3e515a101261ff8048840b222c110415b911e0ba2084c0e1021103ce0ad80f31b1a35346ab8205049e094c4d142058d7e357414988f712fd056e0ad820504c62b945698ad915c60d0403f846511ca0bf418c860f151d098e67f826302223232102c26d04a60444646415b904e044464640f381e602dc56940f38e0e33fc128824f15aa03cc13686bf191a04444b286db059a0c72079cad301e61c1c67f8251049e002c56a87cf0fd61bd46a68d5b0b9a09a4571834115ca137c17e843904de03cc571834115ca137c17e827d08721c1c3e787eb15b208142c7816502b60c22137c61115b109a656f86d914de0d5463b887904c61cfc1728a210d563232102c0f315c606c45728439057e13dc1a084df05fa09f4137828b04ca09a42818d4d0e0e33fc39c82631aae0944127800b1ab6173439f831d15b212dc577820515662ad456a83cd090e36046b18d6a8e730444646470795ca2b8c56c87e115a503ce079870715ca2b4c56c87e115c503ce0798c7710f2094c1278cff04c61afc5698c8d0dea1aac36d82cd06391c1e0798c7704d7363443c8253049e1af4522826a81e71dcc67f8251049e1ce4322870715ca2b8c5698c8d016e044413186bf1aba2b646b1873f041e0c74414876f12ca14a407986a9084a009a3b9cae30e0e2b9456987e115b11dbe0d281b112c91d9e37f86cf0e451ce639c8ad28d172244493868a8e732b941fd8ae28e2f223438b47078c8a36345728707191a0444129824f0d7e3574149873f12fd09ae35f826a8e0f20045698c8d0222094c413826d0a4e0844124887b00022b8c1a08097151e076237dcad50ffe2a42376c4170f39095e2e6825684d70a4c376897e84bf09ac12f46ef92fe0a4a12bc25705251bb66ae873e8dc7044412946db9aba356447b45938b2600643bf8aa68d7f002c6ae85cc8d7b2b4c64686f501790d661ac8abe891b123456a406b95a602e420b8ad90aaa026c326806b0edd1ace4e58645155915d647d86b30ae9163e2c78ad4854f13a415346a795061622347c37715e229e447a44ff827a04fc27f84b88a17058c18b43c1866a235403342b787820ada162c5030589109e284850a87ef0fdc50b405980b2109a331cad300c625b2328c36b134918b656981df062e014c092462386ee0d0c47a402191320bfc4db401f95a2008400f83170db517661ad8a188baf39f413d45919dca1e9c15e840b1d4a26e422289c086770cec57245478a8e2e2429e457d892e13ec47a457b9cd21424383411d823a23aa290c88d0d25147e56885b902a1146e6928d2700321dcc37b450795ca0dac29644f195ae16442a288030149138e1ad8ae4899f2b941b584808983234c57144a5802e003c0098ae508ca2122251c96f122e143c27142d395c20b4c283448d9512158a235c8530b020f1a234c84d03b5117e19a833715061724315445995c606744ec42bd9dca3bac15e4455836a26f2224cad10c0e0d3a21dc43b0cf110d63fc89f287d32b8422486fa87cb1bb423543cb95be1b4431643bb80fe11921cecad5015e02ac53785b110110e6e2af840681a3106c068836107d90426084884484172b5c40684a4812b082c04a435f95c60be434a433b888a2ac2104c20907950b263d38622855713d44ae42a995b2154c234429185220b1212fc1a504bd0a9e31b84cc838307042ce426d9a26144c08642578e7e25fa120c7ff1002261456a42258c1e0aaa10dc4f309f22bba0f1c425126106d60da8257159505ae0b582fa836b2b94571845108a6034c56940f58aaa03d2025cad90126) (ReplayFast.packedGroup 6 0x1bf426441a389c610220cfcadf0db22a6c536846082cb059436c8adf0a7209e20cdcad514de0d520a5cae30b52115a098cad3026229720a4c2e312fa243c41781d6807b1c0c01e41479a9a18bc6b184ee828b11cc240413595be214c12c4121917e07fc277403d881600f474c40a992fa1b2c08840a788260074165819e806317140ef81f50b1d00a6569828f0895007e0048ad6802f2b5c004c031087e00240148009003e005c018843f15c613f40a2814903da0732014c66f15b5002600f8017028a0524018802915a602745718ae5146228cc516843f02422b6c56c8553080e084c0048ab3156a029c56d8ae506b61562053cad514b213cc27c8491091e029c56c8ae50aa605140a4809d0f8221741218ae515b2154c04e814d0af20424290819a814f029c4468ae515b2154c052857911ea27840cd40a784861f1c40087fd0ea22b442e980a7111a05140a489e10c3211bc148857c814f066c31180a701520a043d5892480132b941ad81a302422b6c00f8017028e052429387ff15aa00240a58ae515b2154c0f6803115a60274571843f111a1f5c1b686370269068e0908d8d003e005c0a389fd015624b463b82531a26346c56d81490a4e1ffc68081d7121e0b844bf86ef15aa2b4c56886f515ca2b642a98d63029607b401880291c560024752809d1e322b8c7a18a3113fe28b470b80ff111a09a43ce896b0d7e220c49e87d708520ec43ad8e691cfa07246468d4d055e123c31b89df0bc208d470f85dd1d1213943c581a2826b2b5405d848f0f3a0ec2090cae5003e005c0f6803115a6027421f8ad90aa60a1410782290a460dbc260401795b22b9400b836f087e0edc5168a33003e2b4c31281e9002e2b943078553013a27f456d81350b9e048418440178c4a07a421f809515ca154c31281e915c6005400b820f0bd9005e56d89fd145a28c457286250052007c04e89ef002e00543d7403195ca06bc1ad843f0052007c04e8a31145a0c4400f8ae3006206bc004843f00523a9478c82ba862318941888015002e1eba188c1e90c222b6215dc0ff028a05240f68ae515b20d6c6a685cb085239f41db8d8d15b6154c7348e2b1e860cec37c85350ab23b9418c8d01000a385c1288e1f049e38cc2e6896f075a39c42eb85db081610542f084bb057a1e9c3fa8e9d1d16277c441897f05c2044464641af887e2b8c56c83b715b62264014801f146228b44fe89e111ea06bc5598ab506762b5c10880a513de051430c824308de1ff4148ca9506ed06be5188029145a226400489fd13fe10fc56c83b715b61e7c3eb89ab0c4904d656c860f13d9048631d813480ef2b8c27e81ae806322640148009003e02745728a31145a10fc4e1855106b600c4572835b0aa201dc1c58a03107901de572835b0aa214b2018c09d13fe10fc312812b028e26dc501838b0a5900a656c8ae515c610fc1cf8ad315ca27fc4fe843f00520a241428adb0f3e0d6c1488ad680532b4c2108ae50aa6007c04e8ae3087e0aa40908ae5003e0274154843f15a6154c57184fb13fe27f4108820f042a21d456b8adb07ee1a7426986df0db21ffc3cf853d0052017c184852b106e0aec23a84608053108404e8077126200a401881ad064214aa090c409062212fc117837100be048401883f6873f2b5434a887515850c3602086b28553084c15441cd95ca15445718a5514b20dbc2ac8ad480132b8c004830f087e0c344248ad882032b54537810080132b941b5843f14622b9400f856d039a241452c848b0922123c3d18adb028e28b404e839f13c21864296847315ae05140a48a2f1766256c4468693075e002436b8ab509e111be4f08ad7111a1a4c1d786d709e10e7e3e783b0839b0e7c0e6848b15aa007c2b6814502922b9421f836b0ab10e7e56d839f15b1073656a8ae506d62b9421f86df09a6007c2b68145029207b42a885070ab22b5c239846f15b61b642c181cc8adb2b8c572801f013a28c4516843f0c4a15b427d848b091e26ac41e842506d60ec22b6ca590ad9160e15d84608adb15b456d8ad715aa1b6431287ff073915b61cf8ad88ab314b456b84730db21e6a1e7c2d710910e7e572843f041e0ba2194c55915a90b862ba873e85232b8c572832d14d621d4217869515a9007e00f8ad28483203453f41cd95c61f24260401f95ca007c56d843f039a083c56c41cd95ca1544203401f887e007c561415588460a4209ac3290ea104062d886fa80df10944f0801080c3215c4e188d6803f08444fe89ff0f3e2b945188a2f145a2b642a98ad7013601842cb835b003e278449485410d0225cc041815515a20f1c20280e3073e0f3c1d0847305760b34446842b0a420ebc458856c803f2b941088ad9041e018456b85970c4618fc1ad88711c56298c73e84291cd235346c68213042a27f44ff879f1e322b8c7a180ff003e28b45188a2f15b22b9456b835b10e222341348a630136154c4fe89ff0f3e2b8c5d9843f156a2acc48688370a6601bc2128a03132e16641e385410d0217f456887ab039a08040f08335053901be1ad8ad711ea0294170827710021ff43ff824115a20ddc56a87ab0b0618dc080806f078e04cc09a8463084606f2170c74f15ad007e29382e104ee1ffc1208ad1003e2b5468080050f56094c17181ff0c6e01bc127897d09c213a439f82571dca385c1da85db1c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x45e0ac8ad50ffe29bc36c8117073a2b642468ae106b61554464814508c2213443d8507087e12b2283c555080d12b60a283ca82b32b642568e7d03de141c7528e69091a31dc1298ad113ee2b4c35e897d0aea05646c6807f119215542148f43080e3534232873f04ae0d044bf8f19158d12b65688ad90a0e14c46c6848d15c23c6431f80ff1e8607bc7528e6907be3bdc63b82530a22174c297843908a2114c7728ad30d7a01fc3d580fb12fa1194715857503d212b42e6887b1c2e0eb42ed841505c225fc44189df0b3225bc7198e1f08ea222429ecd010ffe1d2c39e85468a632b3429f452f95b21554203452b8ffe29bc391450f8a9614ba283cad10ba62b6407244b3894a11442cd448d95c6068a20ec6590fad0f6e1ed89d887ef007c330410f821e270c45043cb8aca06440b6430f861e18521e4c9191375077e56c802915c611142a986450e9620041ad875f15b211141db873d0a7905de3d986d30925057e56c874b005219141ad855115c611143af8801076e1cf429e40298c8a00a456c41158256077a014cae50051032e23285a90c2900a6014836b15c61d2c40085d315a6170c06580cf08ca187c39e83c880530f2c014888d15c627543068ae10e9620042e988a9084a26dc4918921022a12dc56f411589c6155421c8177147e187c29e8545022a057c31343cb8052275457183f715c21d2c4008ad30796107410888c8883b10e40bb873d0a790f2e320897513ca18344008adf0a921d5418f87f10c4e267c2128530863f2b7c4ff83ca82ef081c27140e58dda2b4a014cae50c8a2b6457180e5083a200433a8adf03360d6c570874b0ba62b4c2e182cd082e032c067802908ca04dc30f8837150605dc1e4811515be272c44680d5134214ac525848d0c5507464da814681cb22344e589e51d4a10744008ae30cea2b7c0cd855506b610a47348ae115a6323404d828f0dc63c6433e869304221e043c1861f028a2204116843f1a9a05f4287824f0fbe21fc55980e510022b7c36c873314510396680811104ae173c54185c9096e074428a80e5096608144348e7d0e76265c2ac84930a0e13a418f46938cfa2b4c33a8adf0aaa0d6c570874b10021d142e7873d1506172429e820f15ce05640a280e5096607ca18fc31f0ee9143e4e5867515be174c35488e303c61d14287467d8cea200453f8ade883b2004571867515be066c20e83070a0a2b4c33180cb019e1194220441d91ce1aa447088e90cea2b7c1ad8ae115a627dc2b98745083a0f8414d843f09e119d6571835b0a7210e448645c395a6105c2e1419b854206740cd44df95b2137c56944a3894639c2337cd1b015105860b085a90af1071e5078a11038d18a640086288caf01440f986070cc118fe49382048a0f13a456f86550a0e047447a88b9117622bc2a6862108ba181c33a457395662ad44e58645067d07060ba81c10ae518b640081f90c5318c42b640fb80fe03ea311c0e101d6198230ec4e30f85170e569828f0d81137e14785c288eb358c23a44b78b9e19f21b8c43909be12dc17e830106e218421ddc3410775177656a87330eed172e4a683f28b37195c2cd8464837f06fc49545c589de0f52189c8ef0de60c4a2dfc8cb0c3916c6303828d02ae090a246c48d0c51164e4b7873881f3220c07c8e1687e7358c6b585b105850bde1f982f70e1111de1d28476889727a46b18ad91a9a0164157844b09dd158642d8593028d130670f85be88eb253423a411b929a26d208cc1190981045e08d81170ac1170e569841715b2255c28e86c08b7f1b6c11a45678c4a21342b345b19a9a13ba2ccce690b85160e1ad844506da02520cdc19b15a915f617f83f30b7d11ee571844508f50e7e3e8839e83371b640cd457995c610e437243f78232045c1fb4137826e0a322b6c6d9145115667a18ad90e7e1f0c4bf8ac68a5704644a9441d95c221b420e8ab88a1f279457086a904de237c19f83e08a0f10fc47244f187a6184226bcae50aa2111429644d58dae1592260c117063512fe18c88e489672b7c57086070c0218843128ac90ac90fc61f88f190965124650186a8891f0c6426a441d92c620ea047cd8f036a363202ccc8d022235346ab8d6b15ae2b4c15789d7027e262a00ecad3011e04bc20e401b803a006c5698317017201620d7cd1304b20b740d7448d862a1892245c439088a24fc56f447995ca2b7c56c835b0f8511de4ef87150edd11d66b5814685933a242f18e9d09761fd4164446f924224b221dc2db075d0c8656a8a6f104a1b3c23c81e0834314241908e9f05de0b7c1644013884a105c41c400f95c6004c00781a10875113e56980b50c59058e56a84e102c5082621289e10f2211fa101cd251a4e080c10481fe889704f40ff442795c6141452c44139c3e1aaa1fbc80115890ec656a86cf03c216dc246437f88720dfa14fc7df0fba26ba025cad50ffe0a7a019cad9041e2b4c0198285082e012a01dc51f00750e7e4e5871686df388426b435d87e6286a190c4270af50c461ae885885c727341f989b685770bec277813d0bbd09f62ad827c854311dc5218ad485233c2452f8f0a84db05241368d0084f30b642ae842110d5038e04d80e284b3344c3bf423593be1dbc114c50f1c6507d6569805f0541077e02086cd03b5073613b87ff089d015e0dc80568393083c46441af929a) (q (ReplayFast.packedGroup 6 0x101a04acae302e22b8203bcae315c22b94222847b00ee06cc1848ad9088e02520b8cae515a20d3c22489cb0b722234300835b0df2135c56f84730782082c0b8862c806f2b4c6c68009006e2b7c772824b01fe094c2888d01029215d42e68ae115ca2b54571819d03a6385c1d68e2b0bb62b444e583db0c8a1114446868308ae154478c8f4309fa3be413d8ea515b20b84334844702f60a3c4bf80050c1e027c4aa802f0e3a07f43c3427b81aa2b62125cae115ca2b8c222824b15b100de5718ad5033a00242188ae080132b940048ad1006e09ec0af80ad815a0d3a13dcadf15b2155412486ff150619144008909125a14ec4628001112a21a44fe87431036208c0ee817b07c2137c3298180806f2b64571827a801300dc1518adf03f62b446c682ef02be0024300819e8013358c680814915c62b646a68d571ad6094c170897f153215543778ad5033a2a0c568864502be3c645598ab515be38ac40089cb01fe22342b9834b023e176c0ac88bb11f2218400442ef86b600dc56c8a990aaa0a8c56f81fb15062b44322880110de24243c18481112e11cc17783310e961cf41b2433182b201cc1a2800302b62a5c01488f90c4a21343038768833f225c5418a9710d216cc4cb88ea80532b7c0fd889715b22a645418ad115a619a4014815915be07ec44b8a8315a2191440089cb02b609bc1a58a9711f622dc456862510d215340cf88ea85df287456942a395c62b6413dc43906b614e448640ad95a218043038adf0c8a1f3453780ad04f6189406b87810e0a01442b4882d0c5109ee56f86d915a2191453780ad0ae6159c0ed41c5827e0b3c4c5419f93ce202a0c0cadf0db20a8c4d9818113ba067c2f581c50c6900267728adf15a219140af8f4306b610a444680ff139638ac4008ae31cfa385c07b8883127a178470f8e3312de041c16f8ad90aaa0c7c2fd827b088a00241ed82ef0b221d7c32b431f95be223456886451002190430681f7063e0cc44ed81db0486165c052809d14060cda1cccd4d03a10cc656888010c1a23bc3f8899e806f2b445728ae3006e0d6c56c85550c8a16e42168adf03f606b43238a9c806f2b445728ae30a0a2b540ce8037063a2b7c2b98ae506b62b645698421053606f413c84a909e217fc16d843f0b3a05f454183e0806f2b44322886f04222b8c5728ad90aaa0d6c2408473139620041bf803715be1e0c568878d0662088425a8564806f2b64569803708420a3c04d88b284532b44322834f139602b430084690ced00de56c8ad300c6108401b41079cfa041a01bcad30aaa00dc50e82110a4d041e08382291d110dd673e85e1085108a638382290e710b3e65186bb19410b26390829115e1087e01a80f9082a0b220e7c377108d036606c865b0c4d070e54684e4834310940f1805d0e99058619a83b903c103e671583a501f1024e04983c50f2901ce51e807282b30cdc4788425130d045e7108e330ee104260e584e481bf35e40848d7681bb0e6406e80df039d03e607f89de81cb006c57240cb9dca150c00288ce81171104443844d087e014200dcad115b227dc00d408186b61b64109821504220d0418c83bb0802183c30b8837055a0ea42e383a08037006c56a87ff15b2045c10782110dfe1d2c2a3401b9c56045c1088ad9041e03946468c7715a2094c35e80a90aea353439f83b51b1a095c109821515a63c6457185d303de06740878e17111a03fc35f8883127a03e473489df0102278400d80811c56045c6468c7715a2094c35e80a90aea2b646a6873f076a2b4c10a8213021e385c44180ff01f239a44ef820f1b1a095c35f893d15c606740f7828f0ba605ec22c814b02b217242708ea503d6070c772898b0116340400285e31112387c25d8e3312de39c47458a4f0fea3d0c28388bf1ac613ba00dcae11dee0f7c4368f431ac611d42778e1f108239c474585e7059e3a94326816101960dd4772811d0342006c10f42cf9e862b8c78c848306b61f0a072c53d1111020608b8c8d18ee2b4412986bd015215d456c8d4d0e7e0ed456982150426043c07c8e69041e363412b8b3f0ba639f407288a906b610a47528411084602c41ad828f15c605ec22c82cf02b2139c26d878703e20202058cf1915c63d0c2168ac68103020405840f981f22b840fb8ad115b2174c07288a9084a20e449184b6821f2b8c1a084be81f32b8c0ce8e2b022e323463b8ad104a61af4054857515b2353439f83b5041e363412b8ad3051e084c10a85d308f605ec22b84590296385c0ac888d01f203fc4e189750d7e070c49e810f081512fe23284be821f215c54f8ae3033a27641ed810f09c21b44230440b95c62b540ce8117000a38ac5708ef908f627641ed8e171c3e38cc205450795c6067478c847b13b21394270857b1dca1f2a087c85715c6067423d89d907b6043c46b88dd0c4d102e5718ad509c23b947528e7d01fe22345698f1915a2174c4e188570cfe258446b890113361bdc2d142ed9cd210a4176426f939209ba15ecf430bae102c17382bd0be912ce30c85fd14490af637c82bc895b15d439f83b4843f22fc272401b9aee262c10f801a891b1fd47a1868c872b0b4c307430f872a0152022c07d008a17b20acc4fd033a079208bcae3022e12345708ad115b207dc2e988c90a862b540ac8555061e12cc35141599152109441c8923096d) (ReplayFast.packedGroup 6 0x8e01180a6801b032400640b1818e12f2056c54715b5015e18580568153248c30140a18ab6055204fc71915c502561548ad8810f019c175408185ea0d6203bc2a10c9101ae23b80f880cf05242644063817a25f2030c4150bc501762f4887a8053385c030401d91fe029404a86070485006e5718003003a006c3588ad915ca00a4569805d08a2114c07d405d8006007400d86b10a0a2b645728029033a018c1c68213038100765708ae5088a00a40ce845709fa2b4c56c817b0676154c1478213013e021c3d5860f00ba00743c3406380522b8c0ce850514ea01fa02cc9cb00cd006e00d8ae480532b543ff86d9000600a402c86ff0b1e1d94398806315aa1ffc36c839d03f61a2c43d806a80c72b945718ad900c62b4a035c79f0c95018e570844505a605ec282807f138a167202ccae315aa1ffc36c8a6f000627844468ae50dfe1774219858f15c21cd427e844511d60b6c1a38ad880532b8c56a87ff0db20e74537800317122b941b486ff0bba013c2c787650e6a1cc402c802903f61a2c0ed887b07fe07b456c861b15a62b8c28280630b3a05d4336830508a216b2014c02915b1016657289e1111a10cc1b38ae107fe11141db8ad880532b945718ae1088a0cec1e983948037077c00d400395c601dc001844515c9005e16780588007000c00b807715c62b9421c8adf15b20a0c0d8820f08a2114c23382650d4209dc29f855515c210fc1ad807d081e051423281e915aa2b7c53785e9026a188c43d86650761005e03b8ae315ca10e456f8017087e000c57080dd15b2083c2aa835b028a020456980a100062b641078ae300ee11442298ad30aaa034c21c8adf01ba01ac0ec80290e49005e12985111a0205242ba85cd05c2000c5718ad50fde2b9456c8555041e0a0c6b1807715c210e456f80dd08a2114c21f8ad301a6198c6a68d571ad6005c03581d90e4a00a200bcae515b2083c2aa8ad3126e026c568880115be2b8473e8e1701ce272c446835b0baa03dc01981451d4a2794214801715be039c56888010eaa0c7a00bce6901521f9c32b80b114ca25ec497848703aa23ec00b402995b2020c0f6866315a22b7c0fd819f005102a644689cb136612443df834481432b443228adf0db21ffc53787bd069e02b41aa8ab7139622341ad817f0c0218c42be89e50301025656f862109aa0cd2040cad10c8a08a453785b908921f343308705027214aa03bc00315ca2b64103835a80d7017437440658a0609f2018c86311f20a72013c00b0b9a35341524017911a05c452d40099c2e38ac07f89768007009c5728ad314c62b64004807f01360a3c1ad8ae302f611142a880170ffe019437c84d715be11cc36c8a6f094e19941158031032e111c00183f680632b4c4ab817b11020a3c27e89c50f56183c35b86ff02620174097803103c9009e57080a915be0f7c00b86d91dca002403580f31dee1ffc5728d8d15c639f45698c8d07f60d043718ea515b215544fb828f1e32009c00b8ae10152150a013c35b08020eec08788371a9a1844291852d0c3e33fc12782fd01420ab404085370a66171c2538111087a0e8404a80910e7e355c26c81f1021607fc4bf869104720a6403b802701d22222054cae515c601ac56c8ad312ae0dc2035cae515b2155470b8ae1002e1ffc0048d8d1cfa2b4c64689f70dc614440358ad915ca155457180b880d72b7c2a18e6908520d6c1668d4d1d4a223412785cd075a02c44bf873f01521af463b86ff049219144e5856d03f21cc41ff406595ca1554108840680c3387c4c1401795ca2b8c035801709fa11145718ad5033a0afa00bcad91c2e2b8c572806b088a3404128851115aa00246c68e7d15a632344fb81111c5615d407f85cd075a176c0b18ee501e23a940b78ae300122b540358ad915a603c47528ae5033a058c56f83db1dca27dc6808c8d0222019404d828f088a15446c689c310ae018433f8901134e1bdc78c80cb1df2005c06e854d12ae19a45158a27042a06841a840cb95ca032c1ad416f9cd210a45618415000a178470f873f0976260c4bf8883020e1fd478c82bc81e32b94222855101e229441e7416395aa0674218415f8e420a441a1410f95ca0d6c1a083bb11ca0bf430840e7956609ba072c4e7080503760af80e4819703fc7158e171a02094428885750b9a0eb42ed8f4315ca148c002873f12fe2552035cae115c62b540ce8ae500122b4c56c895713ee1554147809b019601fc06e8adf00d60d0402684e90776100418c81d90e0222344808aa101ce0562035c00915ca2b640658d01191a04441ad84291cd227dc6c6825105c225fc2aa86ef00d63a9473e80b081cf057c07240dd86b62b4c56a819d09c2058c29c82b70a161adc15885d90d8a07ac09880e701b9032e0048ad915a62b944ab8ad50196043c03f40cb9e322b840b78adf07be3b940048ad913ee38ac6c68d0104a2323408882e112fe2b4c04d828f15ca1554377806b1d4a3bdc56a81ef1e86385c35f888312aa032c23a850d111207ec0ad81dd03c6189a0b7cad915ca155457180b995ca0d6c216406b95a62b54572800915c60dac05c841715b21554013828f01360254328847f00d605bc3198a2304560ff411d417194f2056204ac55b058901de7a18e6908520e6410f40379e320af2004c03700122b845718ae50aa2111403b80950422))) (q (ReplayFast.packedGroup 6 0xdac56c855515c60ba4252848108a22b4c06283810712030c50d4115867e2b4207dc9ad1342117a07ac2650081035e57180d708721f8a06bcad715a2272c06b8ad5101a2b645718adb15be097453786d9054222143e6851f06762b84560855506b610fc242864e81af2b8c5698adb15b2098406680c908ca2b0206ac23902a1021e2228ac2810b22fc179829480af074428982f31a02021a01fc35b15b2155443e8ad1022a00fc06a80851c2e2b5c71580ff1cfa000c322835b111a272c646815b15b2155478c86a9041231d412981d50aea04c46898ea515be3b9407b8241007634040eb805711ee17542ed80d7007e38ac07f8e1718ea094c56b811515a20354042800303aa15d40988adf048222344e58c8d1a26191401d8d0103ae015c47b85d50bb603dc772835b15b215545718f190d5208242128ad31d4a03d47348409012210545708ef703fe0f7c1f980fb02e9035e6c680d712fe39a40048429082a08e434d80fb09761fd401482bc81ab035446d8ad881ab068c06a8adf15a22b5c08a815b03f605fa0d7ca8310da09a40fd815b08be07840d7803113fa18944a8894910f618f434041af950621b4134845f0c4207842c2894f0061068e1b08ae308122b820b4cee504522b7a06acad715a204541ad8ae302b603541ad81eb15b103565698645125a2b6409e8001094a031406a83810b7504f62078ad8822b0454271853915c610e4292411595ae2b4456f824115a62b6c56c8261019a03241ad85550bda2b8a068c42902d1022673e8429048900fe01f8ad70112068c01f8ad70112190456880d101ae045409e8ad8834727e456a413d8aaa264a08ac0d1007e2b5c044864115a2035c4828ae1007e2b7c42b8ad7153e0344044864115a2200456c89d50c1a0ba41a58645087e07ec2da886f0cba1e0c08a8ad10c82248449641158c1204540f040d78c8a21bc496878301ad034633d803f15ae022456c80f5007e02240688ad881eb2b443208ae30c1a27544008645023e0d2c56f8857153e068c57081fb06b61eec0958ae7114a182433040d18aaa0dac267835708aa0e42044cadb15b200fc56b808915aa2b4c1428ad10ce220440fa824115be2b8c21c83330b41022656d8ad915822b8c56c845308a222f4569405798ea075456881af129a328c650813d0d6a177a01fcad915c6015c5718ad915a22b5c120803f15b62b042298451117a2b4a02bc8c915bd00fe5718ad906762b8456889cb15ae200432281fb06b623242aa8523028a10fc01f88931122010443d860104ca047c43981f3114a230201fcad715a203443228ae315b20cec57081fb035a34040a4826d1a9a355c7528e7d06b6232477285550006344c0eb82530aea1cfc70b81310baa358c6b58e691dee09041ef8f19085207c40da840f1002272c4d98177084a02242f6805701ea262c04c897b09de00fa0f8cd8d12fe358c35f8d6b082a07c40bd426d86762b840fd8ad10c8a200412089cb0d660c34345889911261e0c300892904ca2894111892d023e21cc28b889d12d2259c4a88621034a160457481e1080e2054370832483e313040e882f310b505de1368ad082a312ec738817704761fd2068cae315ae2b4456c8ad305062b8c56c828f15a22b5c1208ad315b22b8c183836104f6054420c81b501a206940f883f504cd05465718ad915a609fc5688ad706c20cb457081fb0c8a20044e5886f0f0601043458a670c7616bc3a385ab0c8614ec0a887410c421e243a4872d0ae215bc21f81e10a462194192428f91922b7a141c89f0482232456f42678556099a13fc307018a0a6c252840f04fb0e0450d427b8a66152c240426784fe099c577426f8a66143a136c5b50d06199c46a424184822b52132cad10c020e9a12ec71f15a9035e06b89210fc9092e28487f2847710a441f42398852178a114c69b02d208a211ac75d0daa1bfc514422b8eba2aba114c2df02ed087e56d80d3072500fe4eb803e81531aac11a409d813a02a20fec41113a507c620681f083f3093c09841f187de0fb20f7c6370cf1063e6898ad51a02075c0c741eb8aaa00ca0bbcae11dee05da0c7c4ef0dfa063a08bc1171ce104fe09f81ca831f31d456881eb09dd00ee56888070dfe16e4537851f0076063c3678aae83d71ab417d82bb01da12e20f2c4630436134209dc13b0635077e0ac85f307be3be20eec5c913c210ca0eac25304d9074e2c6873e838307641888902836711442298adb08ce09720d0c01b15c6068456c4087810e216a0cbc1970291068656d820f0d2d067e087811082ef23341ef817682eb0e9470f83751c6612ec4b785ef020e05d20bbc5ef02ed048673487530eda3a4474983d709d60f6409084e480372b941ad8ae315ca2b6400d8adf0a7210e448641978d9604320c0c10b0569044608582c680c70444365806282ff19141cf417b8bc21a6c25d848c82ef04bc7888177058d05d609787f502ea0b1a0bbc4dd021505d63ec810a82ab3bac0aa41719c5603fc2ed416f8b4a3c3a0b1c2e70be105663d385f082ab1e9c78141399d12179209ace891d3d04c628885cc8017002c2e6412f9e8617da087cf43086d042e7a184ec803b007456f41018d5e0562039c79500e503ee646844a81e710fc24540f18b062b92074c7ff0ecd03760bb8ad68197140420f40bd901a15b2053c0ab0201) (q (ReplayFast.packedGroup 6 0x2cfc1088ae11df20f8c77282df0bde1b1c5718f19088a067c41b8f110de623347348e71011100ee5728ad7010a2b44400803f0076022c4f2864515b22cfc54c890915662b8c0498023111a2b44042864513962b5c400803f042204540bb835b0b62032a049cadf0171022e5728ad906d6022c01f8ae515b2083c01d8ad115ae02144008023007e084432285270b6203ea045cadf0f862b8a01dc02301fe38ac1298ad7010a000c0ea85750262385c01f8ae515b2083c6c683ad0bb61cfc1da8883127a2b441ad8ef915c2200410886f915be3b9401d8ae115ca00fc56c835b0aa22b4c418899105ae022c571403b9d4a272c322888d01ee00ec0028ae31e3211140ba8837024a1c72045c2130c9a09f426b4085807e2b6c572820f15b101ee084818880b3223402c4025991a063c6898d0115aa31d45688025059e0212011c07b00462b5c56a89f915ca00fc56d820f15b101ee572809300462b5c0458ad10c1a00fc04e8ae3063a138421c81a915b221d430784d3069e246429c86dd00f6243204ec09300462b5c045864115a2200430689d5007e084456f8645023e2a7c1894093807e2b945718093063a06a456c80ef15a5024e0458ad715a2200401f82110c8a2b8c57280230c1a275408f864115be2a7c56c8875167e1a540f9823315c20d6c09586f1078e062c3ca809d0e35022e01f8adb15b2083c572402395c6071456d802308f22b4456a85b915ae20044e5813f04ca2362011cae5007e2b6410a802308721f0c1b180c2804707146c68e1704a600fc5728e6900462b646a681f9075a2b4456d864515ae2004108852710ea1a54570824f156a2acc78c8adf1dca07ec64681ad026e03d468080050292387c39f897f0d7e130420a8d6301162b4456b81c500462b9456d8645100200fc108852715b221d434a8ae115be1a2c0fd80f5026e2b4c4e58ab51566045410a8361083626b44d4809303520a8423280ad14b2243441b82890a0213d42998537018a02ac30082650d020c5452b85f906fa016443288b7140e16144ac829c818b2b4c56b8ad103b616bc3a382210ba6050404d812281272b440118ae5038a2b6c56b8801007e2b6443a869515c22b7c56981fb042608544e5809308a2119428e81e900be15ac0628a66812700fc57281c500462b645688ad715b6191440082110a4e21d434a8ae115be1a2c0fd8137135a0d84534883700b20c5454b408b9d4a03543c58025033a2b7c5708ad718ea2b4428284270116133421f87b103c22aa445f890b152a0bec53d8128804b34046468c751a26063c09e83d480472b9401f802306b61f0c56c4023804621d456c402395ca2b5c0e28adb00062b44400803f0c8a1a5477b8ae1085239f47348d8d1c2e094c0ea857502620eb41ad873f12fe1afc20a85e115a6344c78c8adf1dca0f7c0fd80f5035a340400281d71c3e13040b4817b1d0a3a94738878b15b2358c59f80ef0046024c6a681a9019e00940ff85c4838b2b9401f820f15b1068e73e84290d35067e26e819e831339f417640d59cd203520bfc2af0d720a9a0b0c5010141054663a81491aae35ac568897b0586071417d4017991a358c63a81d71a9a13bc56c8ad1002e0dea09fca6f109a12aa01fc03f15c904f66468ad3003204fa06bc0671ad5023e2ae830b060a05e41f4408795b62044343403f807e2b8c21c87e2807f2b5c01f8adf0dae2b8c0438ae114920d6c0478565087e148c2aa8ad8811f11cc2078ad8807f023c01f40c383de2b8a047cae308721f8a01fc0d7007e2e2456b8adf011e030c57081fb026e2b4456b8adf011e035c400803f1712030c57081fb01ea2b640f0813d10ca2b7c4298ad701ae2b444e5803f17122ad4559811515c6200421f8ae900a20544300892904ca289445b89590b01054656f8ad7087e0144532886501ae2b444e5803f17122ad4559811515c62ba4552855f08a2114c4298ad303f61a2c4008a670c7607a43218877060607640418911090a0034578858b10361e3c056413d8aaa101a09bc68b15a2272c40086070c8621ec3e8822314cd03d656889cb0b6a03d40bb40c395c61114561408f95be035c01f80c31e322b8c55a8ab317122b444e58ea515ae200470b82531cfa000c04381d515c215d408a813106b61cfc21485d5011e22340ad8177027a11cc56c85551532101c21f80cb024a21fc43d85590b3e39a2065ca83066a117c0b081e1108e237c235408f9c2e094c56b80d7000607542ba8131007e030c56f8ad115c6021c570835b0e7e17542148d13171207ec0d68d0103ae0f7c1208ef71cfa3b9478c8ea515b21554207827b080e024c29b8d4d08a6355c56984a901361e94165838b07120efc0ff8e690b961afc20a817b098207446c6808f050a069440c80cb060a099a061c0c311b62b62092cad101b603b447940c395b22aec0618adf02a22b645718ad115ae0d841968ae101ae05fc569843f08a6114428e81dd13c210cc2e98189026e105c092418982b62b840fd81af03c2222c3888189006221ec300894b12b215020bfc0d70c8a2b420a8cad915762b7c56b80d715b22b8c01f8ad101860d841968ae103f60c1c569841b1396191422984510e1214745598ab513521a2c08a843f0aaa103c04d8381071e0ef43bd858703d225c443d81e6818b16f4132408b95be066c282808a8187) (ReplayFast.packedGroup 6 0x8c571803305f20d34010842906b639a456c85551ac6340456a82531a9a093c0ea873f03f22b5c73e808b00aa0d7c77b8ad3191a005c0b0829b0f4a05441df83c305ca00d450480491b1a0094216808901962b7c7728ea513be0f7c09d404980462b8c17c81b5034a083c024826681132b8c01184a506b901560118ae300660be456c8ad509d22b6c0248ad315b60694118820f0aaa108408a81610136114c33989d280670084214835b1cd235340ea8d630d0a2b642aa8d131a02075c56a8253049e1cfc56b8e7d15c6022c0198d8d12fe00ac04c842d01f2282456f8ee503460f7c16f8055088a3bdc2f780c5058e042c06788cd011204440124055804239a473e842904a6353412781d50e7e00cc6c6809914122b8c56c855506b62b5c2168ee512fe344c68081d715aa358c342802b01f2068c16f808b15be0f7c01185230426085418c82750d12009477b81110bde022409b403395b200842148e691ac634041298d4d049e075439f81f915ae39f4571808b03922b7c77283df00663a9402a84451dee2b4c646815105ca05c4504801701f2068c083405586b62b6410785550a45005e6b18d4d191a063c0ea86851a022b546898ad713ae0bcc00b403395b215541ad803280430d6c5688ad70192008c56a8801138e191428c8ae300420be456c808b027e08544848ab3156a050421f8451087211941128adf03d223bc54f845d00aa00fc15c4141842a008c57182f904ea0a6c569413f80422b642aa848107161e9456940c986b62b540108ae315b62b64107820708a60454569402186b62b5c0108ad10c1a20044e38645023e146456c855515c6022c064843f08722b7c54f814115a200845718ad9019210e456f8ad311de022c54c8a830aaa04fc1c58797140620f43134141890208441be803f10a904fe571845308a2008c17f835c8193008c56a8a990aaa2b8c27484c30ebe148c1098215121a0c6426980c901162b444e3864515ae1464400860d023e0df44318a8311de0e2c501883d061d032656f853880432b4456c8ae315b62b540d28885041e271c01184e915a60e4c06480cd08ca0dcc26582bf00421b74212835b070e06f209dc1a3021f12ec3fa810e801703ac0054139854a002a075c0eb0b190386070858c821f23340ac810e826f2334087413182361b22097c3531401046e08d8146825b278c24a41298c8a18044948a24824b31d40ea8d6315b22b44342885b0c5e228c27f816a82330464476812d0275048e56d82190192096a03ac9e100e902ae07f80aa821338ac4a2810881af1fa405540479a26075c0ea84750d5a344c63a81d703aa358c568802b08ea011c06b411786de128a08ac29b117904467158116807b23342f980c5056a042c06780d51e161b1c01e86c281a3033c0688180821f033c0688110806f093401b8475054e363c0018d12821303fc2c940a9885202a2083c7f505e217bc06282c7119a03ee067810a81eb0d6c26b40ef86f6072c710822681d7094c0cb81d481c30964371866e81ab3c4c4fa40d19e22043a067cf1113e9032e71086da818b3c6409740c39e321312057c415027102ae49e85e0815312642f1406780ce23da04fc94d11ed007600e8ad680af027c02b40a783ca2b8a047c08f15c1021e3228086802b02bc053400d802a003204fc0370ee5027617281708133095c0b8408b81262b4456b808b0481024e571847881172b645728ae115c6111455880230426085418c836d0075021669380990e4e0042031c551093e07f410640118aa201bc008834508421e5c4754047813213fa01fc02315a227542df403b95c613a431b809e806f018c0ea402995a220342dc89cb04c9008e571803700462b64572803b15a22b5c042861d150621b407580e10dc203cc0ad8adf0dae29241ad8093106e242c18a862480472b8c56c861d1e322b94568803f15ae008c0428ad900761ab477c80ff1c56083c6c68e1704a635340fc83ad0bb6037c400821115be3b9411a86c7013a34040028e690292387c01484151ce212b40238d630152344c11c823b03ae0b7c27785ef117e067c2728f110a12034446640478c3a2b8477c8213042a037c400821115be3b94363809d033639a40048239008e00a4738823b05be17bc78c814b033e3a943d4403b95c6223456b808501162b44011803715ca0d6c01f8ad9167e10b456f8801042200ec0d786070486055c322828c80772b64572835b01162a0c22288370075022e0458ae1007e2b645728b3f15a2008c042835b006e2b8c1f18adf088a14b42398ad71002084444c89cb0c8a278401d80f7024a0d22045c03f15b22b945708b3f15a20d6c57183e315ae1114296847315be090452c8497007700dc5688ad7010a2004011803f042219140928520806f00fc5728ad9167e02ac01f8ae5004603fc70b825315ae021400181d50aea04c401d873f0baa12b435f8e2b110624f45688801042208d40028e1f00520dd4083809d1cd239c404482f1006e2b941b5803f15b22b4456b8023010a000c01d8e171c5603fc12981d5095a15d4098873f0baa1afc441893d100208d4002802901162b8c0fd86e115061b5c07580e102b6191448489a9040a2a5c3008a5701e6066456940379d4a00da055cadf15c602e204eca9f0de5024e00f8445106e1592045c36b1106387c08383750d8e)))) (q (q (ReplayFast.packedGroup 6 0x83c0b28ac10aaa0d6c03e8979087e114422980af036e0acc23381cd11860da2010c1c915c9002e5718ad900e62b64037809f0042002c01b8adf01561a2c0fd879f01ce2b5400a86ff0ffe29bc3e8887b01ba0ca401c85170c960c84193872b0645027e56c8ae100de2b8a01ccad5002a0ca43ff887b0e5e1fea005cae500162b640e48ae280172b8c56c80ab00ca2b7c05e8ae315b20f7c7728e171d4a344c56a8cff0482144c2a18c771cd2363c00583ad04a2043407581d7013e25fc35f806f1dee2b4c64686f50f26353420984c1039600e205ecae115b201bc571407395ca0724571402180422b7c56c8ae503922b8a010cae515b22b8c01087e115a500861ad80bd15b22b8c573820f0aaa05140e483df1cfa385c75280651a262b5467f85130a861b645378251021a39a423080eb0016075c426809f0baa29bc36c85131dca0514571807d0852385c03985ed01923bdc0f480c10372036c2e581cd0796008443d8d8f08e902f656c8ae100de2b8a02cc47510b6287c6bb8d7901be31dc3db805880df2b9422283b68033298c2a8835b0032080c3b5806f0b2a23e442540af95ca083c12f80c10bd902ae57287e115a500de01b8ad515b22b9457187e115a501ce572820f067500de56c80ab1d4a034c01b8ad915ca083c5718439118d00de7728037017a39a4039403781563a9473e8ee501da036c3d887a115ca083c57186d900ca144c70b8d13158225e419d807d085210fc228845308e62b8477b8d4d0cd606dc23383df054a04e473481cd0cca1f9c43f825f07260eb46b18cff0482322c56e8c77006e02ba06ec7d101b901ce5718ae5041e0cec57083df1dee03b406d87b10f421b6470b80651a262b044bc807d08a2114c2398d4d036e119c1528139039a19943f3887f04be0e4c1d68d6319fe09046458add18ee05fc4bf803500e503762598a6681a72b6406980aa80e7144c70b8d1319fe090403989e918ee158414a8413098200e2069cae301932b941078a6f0db22b044bc833b039210fc228845308e62b84330819108ce16dc3b080e9019103364e18605128d032653786d9052e0da42b182a1039902f654f89c310ae182a058c01514cd02be4bf80218d7e0082055cae315be2b640e48ae4810f39f4214848880f303fc4a0407384b2344c56a8cff0a2627a449c406583422b9202ac0ff1cd2250c0904049950607a42e7831100e500365728ae3001a072456c402194121304010400d801a2b4456b824115bd00e608b836f00f1003656c820f15c60194229845100aa022c56f8ad70006008c56881a515a6087c024803903f6119418181ed001a020c4e5864314cd01965688ad70046015456f88350481015656c8055010e008c5718065098e2b4c2288453043e0c641808303001a020c1a7406580ca2b4456b824115bd021e571808b0006008c05582ff00aa2b441078ad5010e114c2288adf15ae01d456988bd03f61452055c06515a901e611d80a9020d0196107805515c6069401184e90caa02ac571805515be000c0d2808b004613a432a807515ae083c0328ad1010e114c228886d0abe01e4001808b00ea27844368ad1023a046444a860103b607ec10f8ad280f32b4c14288bd03f61f4403c871a81572b8c2228003087e022c436857f02fa20cc569408980062784045886d15a2047408c8601112d01e60018ae301162b4409484a10c3203ca032cad104ee20044108ad280ab083c560404984ee2004410400380062b92019ce2b074a02aa012ce7d1106277c05784bb0bde031415a810b019e23343fa869b026a0f5c1e88e8503fe04c44a0401782160554067400395ae009400b800315b6083c56c402595a6005c56b800315b60a2c57181b102461a64066846510420d6c0118ad912ae155404d806504de1eb4116853700f2009426c81fd08e100961ad8ae3002e2b5c0018adb0362008c56c89570aaa026c032826f091e28e427b81fc80431a6c083401795c62b642aa80490042005c56d86ff15a22b5c56c8ae300460d6c01282f900aa0854569829b095200cc12e405595b2005c0108adb06b615545718ad115ae02e436c86ff0116101c0a2843f069e181c2b28a470d9e02f2024cadf017100ce19c8224804b2b8c5688ad700422b642aa801715b602e47728429011607ec1ef82531a9a093c0ea873f1b1a25fc6b18685101a39f40118099049200941088213042a0f9456983191cd228241a7860103b600041ae8ea509760124239879901ea35e477b885b0bde00ca024c0211b1a094c6a6824f03aa1cfc04c8e7d002e2b6c2148ad115ae2034012821107ca39a45048ae315b2155405c8ee50426008c10a831915a6022c0fd824912fe0d3c30081db00020d7475284bb10d218946468a8306b60f7c1058049088a3bdc0b385ef024a00ca024cad70db217a44864033818a03e416381a302161fd446680ce804b2b4400b8249011600845718ad715b2155456d80b906b607ec36c8407081e051421f80b10bd2076a010cad90aaa2b8c107802115be0dfa010c08b15b20d6c573820f0aaa005c56b8ae300462b445418ad301360a1449b822f146e008404186070f6a148c2f6845108a606e4131821f068a1bfc51e86a701e50086142808b1506083c56b81450db22b444068ae30a8a124c06e87b70a460cec22884530e52034c0d38588802f) (q (ReplayFast.packedGroup 6 0x844464803d06b62b7c2408a9d04ba005402580b1009e076c2108ae1086a000416c80e302e605e4542838107120412025c9e100822b543ff86ff002a1b643e881db07ba219c2ab83ae807b1e0c3c0885f0f0a2b7c0588ae0802301fc00885550136108401e835b08ca00be4868611093a0b441c2881c804f056c28a400f801e226a010c7131281007e4468adb02b61914237877c8023004456f85550171005e44689bf046d00460058adb01ce00441ef801b03f6005c77b804b0136155473e80ff1a26009c6c68c8d04b2074c4bf809d1c56358c41182890dea0d6c21482cd003e02e47528ee51a9a1a1442d83a5006612ec2f780c5058e042c06788cd0fea1a6c4ef81091cd222fc4e1816b18ee056c306812b0c4e20141e38a02803f2a0c4468d771af2037c3db80a508be04042e981e2802f005c1ad8adf0aaa0f8a00bc04b06b611142aa8011002e002c56d81fb06b60a2404d80950aaa2234486838b037a01240958012802f0f8c0058adb0036004402585550136007c02980e51dca039c1ef82cd1d4a358c64682591a9a1a14214835b14c601fc1448095088a39f4541888d1a26009c6c681d312fe02744118e69141212ec01787c10fa6243441b8533002e02d40d4802100b2007408085d30b82044c2118133014d005e1ef80ff1c56070407883c71c2e002401881a315161fd442d81590d9203144a08016805f39a40058adb0022012c2aa809b003e014c0728ee501ce0f7c1668ea51a9a0d6c222888d051200bc05a802100b2200432289cb1212023402f402f80960b34752800b15b6006c68980271b1a323412c81d312fe02742148e7d1cd2282425d801107be07ec6b18d4d0d0a298c03f8289013602542aa8e2b005e07640e0842500020db41e3879f1c2e002401886a903462a2c63b87f510b6287c0ac86c900aa02a200bc2c7010e005a02cc1a900162b6c00d8d13004e3634646825903a625fc04e84291cfa282425d8d630d0a208c40d8c7700b6287c01580f903461fd40ac80c5058e042c0678155010e01e470b83010175014e0738a83111a208c40d8b9715aa2a7453786d906521cb43b18a5b020222b40dd404b80162b6c0088a83111a206c35889e110da1d041d788fb11fa012c0298adf0aaa02e2029c0e7037e20ea025c00b15b6206c411801115061ac43a0888d13c221b41d788fb11fa012c56f84450ba60a242e083ab0a722432025c01f01ce0f9c057401185122b8402c809b012a0044438803d061100be144809b012a154c184874d042a02cc02f401195c200bc57086f9002100be37c8ade8023002c56d8ae11df2016402580e51dca039c531835b111a026c2228553051224342998053016a00440174053859a3a941ad8445121a03940058adb0036323412c842900fe344c0138d8d03a625fc04e8e2b0512026c04a80ff1cfa154c411881b03821d3407883c5078e0e2c1c08389084a108c70b8e691106035c4ef84bb03461fd446685f3018a0b1c08580cf00c60b242e8875704e60f3407e4011816a00841ad809b15c211142a9849709e6086c52080a3024e174c029842511d6004416d817300e201b40348194817b06a404d805b0142134426d81aa80972b6c073835b111a11144118b9715aa012c54e8a6f0ffe1b642db83290e5e1cb45358837094e199405281e1030e23c2017c49b14b20c5c017811280b7125c27984f9035608741e181ce80b32b8402c84fb088a2b842a9828908fa108404d89cf05b2016c54240b795b61acc2bb889313f50166570855301820b3403f86f500162b6c00d8ae1016e039c6b18c8d04b225d46a6868508520d6c7348ea5111a278407f8d13004e36340e9897f013a38ac22285531df2208c40d8407085a29ac0268ee51c2e00244418061097603245c480bd008a1b24002851300b103260058d8d15b6006c6898c8d04b2074c4bf8e2b1c2e220c0048d630d0a03fc013809d172e15dc63b8a1f02d600ac03c86c9047601143fa8f091e1600dc2578a6103861422060c0b915bd01665378058817b22344f0829105920ddc4df83af12be26da026c33b0426111402684e9080200ec18c87010c2e240421d40b781ce2234411881b172e2b54025801514de1ffc36c83290e5e1cb42908a870d5e21ec1bb8a950cc901e66b18e2b0d0a00ac3648078812f1304364869b12821fd4742809680fb1a6c3fa8ef9016e233478481df00f9025e3a98096816f3be4570869b0fea23342f980c5058e042c06780d51e161b1c36184b1025d00ee571833b00760c0430740af837e1baa055cae308a611b2054c15500f9027e55a812c812f0bc44c4816300fb0314067810b058d01ce4f480570d9201e2037cae10b4e184a032cae5088a0e0c13a405f95a6026c1448a3b0ef101164ef8941015208ec087403d80be02d4540403980ea189422d4037807a233478481df01a1002e56c800b059a2b4a016c111010d008604d823e8017002c571806f15b1002e5698ae30016008401b8adf15b22b9401c835b00ca2b8454180b70042002c10782850fc2155454c8ae7028a011456a8a370bda174c37f86a7005a06341bc85290e521f5413881530d3d00de572835b15c610e41fc8255006d00860108ae28073086404b403795ca1f8c10b87f68043008456a81a515ca2b64107825f018206cc560402195b2002c0108adf15ca) (ReplayFast.packedGroup 6 0x314163810b019e23340aa8ef7010e044409e8085039500ee0eb8c8d00ae00ba01bc4291cd23b9407f8e2b1cfa002c56d801b1a2636343228c7704d6246c01740159a9a00241668ea51dca10a473e8e691c5603fc446800b15b61df463b826b0bb6282425d8d8d0dea006c00886ff1a02344c0758c8d00ce25fc444835b15be2b54385855500ae03e40d187f5002a0f7c10281590f3e145c3ce8209012207fc0e58111010e055406780c302160b1a00ac009059a3a940058d8d0dea2b6c00d80110dfe3404689888d0efa31dc0758c8d00ce25fc734888915aa015c07c81a30fea3b942148e7d1c5603fc13585db141212ec03f8ae11df223342f9801f002900be0758c8d00ce25fc73480f903461fd42148ee515be38ac73e8ef9119a17cc00a80c500fa0b1c4a2810b027a072c06786b90ded007e1b6803a802b39a47728adf1c56385c03980870d86013a008c02f0012026c2aa801100162b6c03f835b059a007c00a87c315be215c54f81fb03ee00dc23281e90256189c0ed8a03078e033201bc88d06b6155448684070716084c50180490c4d007e56d80e710062b7c056821106fd0056570844500160044004802f002a2234072835b00fe026c2aa8adb003e2ad4486875f0a6a14cc1c580ad037a070440087fd082202f200fc00b005e0b34446835b0136155456d801f04221e0401b8480803f002c0088009059a005400f8ae1088a0d6c03f8555015a09dc04d890d0a6a247c1c583970326070200ac35b0aaa2b6c56a80150ffe2b84056844514d500de1c58a0301b100be446835b0aaa0044005803d002a00bc05c803d15be0f7c0058adb01ce3b9400880090aaa0d6c00a82cd1d4a10a403f8e691cfa1bd400d8d131b1a38ac07f8a83006e2e2455a8d4d054a016421f845108a6197c23287ab1dee07a40298d0100aa02b443d8d63040a21a44cb83af11d623e411e85d3191a2b74374825913d225fc04c8e170d0a2824015809680b3344c1ad85551a9a0a9471584291cfa36343af8407085e084c00281d50e7e25fc04c806b1412068c25d87f502b20314163810b019e23340aa8ef7010e25043648e1706320db4032403780162b6c00d803d150603fc7158adf07be07ec7728011001215541ad8015059a3a942148e691cfa1bd46898d8d06ca19143cf8c8d18ee0814434825901c20b741358d4d133209a439f80570bb60ebc4bf806b141223e40d184bb0f621fd40ac80c5058e042c0678155010e00dc088402f86b601fc04d855507d61084232802e80ab344c15284291cfa200463b81d503ae1cfc4bf8099141212ec2f780c5058e042c06788cd0fea068c07c80571919014e56f86d9085e0ffc10885e90901005656d8ad50ffe02b410887831192120456f80150db2189402e403d86b62b84222803d0a72243201ec00b15b6006c00880090aaa0d6c1668ea515c2111413c80ff1a9a00f468982a51c56298c77c842900fe39a473e86f51b1a2b7c77280e700a62e243af8ac3085e02b400287fd03aa1cfc4bf809900d628240d184bb0fea23342f980c5058e042c06780d502be0084361405380162b6c00d8d13054a38ac2148e7d1b1a0d943228c8d18ee096413582dd00ae1cfc2ed897f141201ac25d81a30fea23342f980c5058e042c06780d51e123c2c3618a61010e2a2c01b8110804301340108086809f035406182c707e23c340b7851b00f500f656d8ad50ffe187c056403981be00de6c688bf1ac605aa004c03700162b6c00d8009059a0d6c04d855500fe00f401c842107d61194017403983f61a2c3cf80e7013e01d444689e110da1f441d783dd1156029405c803900a500de2aa80b915bd00261ad8ae1088a0024570844506b6155403f803d07d6023c27d80e300de0e14486400980b2002c56d80e70036344c5708d4d054a111477c82cd1d4a10a42aa807f007a363471580ff111a27844ba8e6900aa1c3438586ff0fa234040ea83dd0e7e02644df897f03ae00dc55a80b91586013477280051c2e00241d286c900c2250402284bb0476146c39087f5125e23342f980c5058e042c06a86c30496139445f8d6309dd00de0058adb111a278400d870d0e161f441ee89cb18ee36346898d4d054a075439f897f01320a7c20286ff1a0225d47348e2b1d4a10a41ad86f5083a145c646863b0f8a013c42688671c2e002414383af00e6018411d87f505e200dc77285391416283415b85450cca020c19a84430402040a02ac00b15b6006c6898ae11a9a0a94222835b0aaa00446c6805503aa1cfc4bf8c770016363456d801b1a262b846a68139052605c4008803d0aaa0b344ba8e6913c2223407f8e2b088a3be4752842906b601fc37a80b915861d7c0268ee5015a385c00487ff11060184680800509761b2402289410a3608ec3fa88cd0be60314163810b01aa1b0c12584e50396323202ccadf0a72243202acadb10021d7c056404f8cb62784446879f0fa2219c1ee88b5075d00de7158e1700e608ec3fa88cd006e17cc28480c509ca0b1c0e5851b01f500e635885c90e4e1cdc43689e1111a1c2c38687d1007224cc259804f08bd014e44689e110da0ebc47d8a8300ea027c56f81fb01ba1f4422f842b0eb21b5c45888ab0d1e2a54230404d809a0d8c01d404f8c4215ba025c1fb14cd00f604d855500162b6c56a86ff00221ffc05687830f02))) (q (ReplayFast.packedGroup 6 0xab416a87490e820e6c41d400f8006022c568874714cd00260068ad1000a001c3c0801101250016002800d15b50016002808b1712024c0fd8ad11002181c001808b1396190c06e4005802a2b645c480930012003c5728ae3000a004a00ac00d15b5004e568860d1002271c08f8a9f0006022c01f86a5079100260068e6915a22004001808b0012004c38689cb0029004e568808b1712200400189cb0b560052004c08b15a22004007802315ca0d7c57184e905f2000c00482a10e1a18e403b831d121607844e580510096232c1324009811632346c683df15a631d4007802315ca191c68980eb06be3bdc0ea8ae305f202ac274834d04a62b646b1873f0dde00144bf8ee50012037c356801315a2200411540139a02011c01a8017087e296426584f50a0206a4181890d0a6614dc6a68143007203bc065804500263a9200bc00f00462b94045835f00062a0c485400995c62b94007802315a2022c0fd8b8915a60be40558003001210fc00980268013022c00181e110ca2b8c572800f00462b4456c800503f62e244008ad306be0be405580091396014446588a711720d2c13282c1053a07a44a583c7129e0c0c17183dd048e0ab400540158b6a0994025401380460204005400588720012008cad50006022c01480b0801f2b44120809280170d8417b400980061b9c045400195b22b8c00040058cf206a4007400195a60024008800504222324000800b15b61bfc56a83eb0842026c2aa807f07661194009400180162b6c008870b000a1e0c020870d10f61f743ef821115be00044e1812b03ee26c4570844505d100067728adf01fe38ac0058adb00360044386800510f6000438587830082358c3ef82110dfe340456a8009013615546898d8d1cd2005403f835b059a060c2408ea51a9a0a9400b8453088a119448e87ab15c23bdc02183df191a09644f481d30d0a00ac4bf8099004200945018e1707020e1427483190dd20cac48083a2802f002c56d801b1a2600240028d4d054a08442aa835b090211cc00887dd0fbe0b3400b8ea50e1a21ec00a81850dfe2b5407284291cd22b7c42680e71dca000438587830082358c680809b1cfa1bd46c6854f00322a0c1ef814f191a09644f481d30d0a00ac4bf809901f200cc0d184bb0fea00f40ac8c77018a279435482c7125e280c104810b0406033c2778155117e00b200cc00b15b6006c6898ea506b601fc73486ff1a022b5438785551b1a2b84531801d1df22b841528ea508523b94128809b1cfa05743dc80190502043403181d312fe026450484bb0bde0314163810b019e23343fa81a301f2046c64689e8803b076477c800b15b6006c68982a5085239a47728adf1ac639f437a8d8d191a09644f481d30d0a00ac4bf809901f200cc0d184bb0fea00ec4668c770be6272c062808d058e0244017810a800b00242aa809b0022002c56d86ff15aa001421083b307d601fc2328013867a0cbc34e4005800a10e41ad85391219001e05f8ada800b002c56d80110e161c340048adf000a04ac42b8a9f0026001c0fb863b019a0d6c1e381bc800f0014570844500162b6c00480110e161c34095801306b606f41c5890c800b007c0058adb1b1a006c37a8009002239a41668b89156a1f1c0038031132e2a0c56f83df1a2635341528ea508520d6c03f80e71dca223437f8d0115aa026c2aa8e7d191a09644f4873f12fe026450484bb007a31dc01080050236101c0a28d27087e1c9c00e8100804310a473e800b15b6006c6898d4d054a363439f8099141212ec4bf80ff1c5603e40d187f502b20314163810b019e23340aa80211ded00c65418adf07be344c6a682a51d4a10a4772888d0dfe340456a809b1cfa00dc102863b15060d6c073888d0aaa272c340860107ba090c2128a03029a02941d983c702020b6c01887370b9203cc0f08837062900de63b81d50e7e25fc04c8a09097600f2003c00b15b6006c004801f00221f1c55a82cd1d4a1bfc56a80e506b601fc56f80e7111a340437a8d8d15c211145618837000a00dc0248997132a013477284291cfa39a471580ff1a26353409c8e17075a176c50484bb1df22b841528adf0136323401d825918ee1cfc07b897f012e3c24785829100c629840b6800706ee071a024c00915c2002c56d80110dfe1114561800506b614d46a682cd15aa34045708a631df2002c56d801b1a260a94752842906b601fc7348ee515be223404d85551cfa1bd46c68c8d04b21cfc4bf809901f200cc0d184bb0fea00ec4668c770be6272c06283dd058e10940858091005e1d3201bc4f9014100be22787ed019d007e0058adb0036344c00480110e1600546a682a5059a3a9403f8e691dca2b7c07f8e2b0dfe340456a85550dea363401783df150600dc0058adb0036344c00480111a9a0a941668ea5085201fc73480ff1c561bfc56a8e7d1b1a00140ea873f12fe026407c8033034612ec3fa8159018a0b1c08580cf119a055477b808712821b2400f8e16806f0cec2038ef708a2114c23287ab00aa149c322879f133231dc646888904d6060c0ea80670bb60d444bf80250ba61ba470b402f80162b6c00d8d13001200446a682a5059a3a942148ee50dfe340456a8e7d0dea363457084451586001401b886f18ee075439f897f013200cc25d802e807b075c1ad8c8d00ae03e40d187f502b2) (q (ReplayFast.packedGroup 3 0xc322800d15b5000e572800d15b20024002800b15a22b6c400808b150607ec044800300ea1f440118ae3000e21b400881ed018e180425987830c42003c0798325080e084c18c827506c6295c36b85208023001456d808b000601d4025400980122b7a007c7370e8202b2005c00501161ac4001400795b22b94571800706b61f0a004cae306b61f0a003cad104822b7a002c005001a2b6a002cad9000e0034001802315c60be400482a115ca15e456f808b0e1a2b4432280050d1624b2003c009001a001456888010c8a2b944848003000e14ec04987810f062b4c05b802306be2b8c17c80ab06c2002c020800f08a2) (ReplayFast.packedGroup 0 0x2b9456b800115a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a00000408000400000000400000000a000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a00000408000400000000400000000a000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a00000408000400000000400000000a000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 85, 87, 122, 158, 175, 182, 205, 207, 219, 234, 242] 0x404000800a00000408000400000000400000000a000000010000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)

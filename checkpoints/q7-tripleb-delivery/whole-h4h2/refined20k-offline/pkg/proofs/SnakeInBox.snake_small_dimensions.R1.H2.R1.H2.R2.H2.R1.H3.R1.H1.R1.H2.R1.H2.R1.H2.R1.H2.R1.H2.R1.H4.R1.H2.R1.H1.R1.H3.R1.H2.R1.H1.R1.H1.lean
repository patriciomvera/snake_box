import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0xd619c32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcd593242)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234466891)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f42e83d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e634c59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdbdb035e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ca1b432863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb5563234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x114a27)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c5586b)) (.fork (leaf 0x19224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d439865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619431823) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744a88d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb155b2b4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61ec35863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1111a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd159b244)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239454869)) (.fork (leaf 0x12622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11e88c)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdedb624c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb956b236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd85a9248)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19623c45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x120890)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1de3ac738e3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61bc35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda19416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcf597242)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc05792f0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b45288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdcdb2362)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4d897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11b806)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd65a5348)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc758730c)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0xea1cc32855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc568ab)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e42c839) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb355f2bc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e23c4580f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdfdb836e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x5a034)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbc5712e0)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62bc558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1a625449883) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcb58f240)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x128820)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0xce19431843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x112a23)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1d239c728e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c69857)) (.fork (leaf 0x1d61b43584b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xce595242)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x73066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3785f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbf57723a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd5da4246)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba334658c5)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ba2744a81d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43a839) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb255d2b8)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x131832))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x15e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc357f23c)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x5602c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c72869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba56d236)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd95ab248)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c69857)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19626c45883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xca58d240)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc33857) (leaf 0x13683c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ba354668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xd619431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63cc758e3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x122894)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1bc33863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043e879) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc157b2f4)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021c437831) (leaf 0x134838))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45288d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b3364)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3344684d)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x85)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb8569236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x124898)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19623445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc8589310)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de3ac578ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb4561234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba354698c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e2344668c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x6704e)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x16626c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121812)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xe619c32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61b435863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcdd94242)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234466851)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c64869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11d88a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374668c5)) (.fork (leaf 0xea19431825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb5d64234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235462895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227448821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d639471863)) (.fork (leaf 0xf21d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x117197) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a859) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x620bc1682b)) (.fork (leaf 0x15229c52889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2444788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc2d7e23c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x4f01e)) (.fork (leaf 0x17e2844f81f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb9d6c236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd8daa248)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15626c45883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc9d8c240)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d6334658c3)) (.fork (leaf 0xd619431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc738e3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122814)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1a433863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043f841) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437869) (leaf 0x10e615428))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b324a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5)) (.fork (leaf 0x14227c4b88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc3585b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb7d68236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x124818)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x15629451883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d432855) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac568ab)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11a804)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4780f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x123816)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x18628c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10215d) (leaf 0xe05b924c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5b036)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbcd722e2)) (leaf 0x1121b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc5588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d21e434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c6b8c7)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2744d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1288a0)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xce19431823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da3ac728e3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xced96242)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3346288d)) (.fork (leaf 0xca18c22825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6d66234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b43282d) (leaf 0x132834))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63d479873)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd5da4346)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc758723e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c578a7)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da334658c5)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17a2744681d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434839) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd259d338)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda19422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5702e)) (.fork (leaf 0x1be27c4d88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbbd702de)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762bc558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc71873)) (.fork (leaf 0x12e25449883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd9dac248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1111b9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1da394668c5)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe45c1380)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xe619431843) (leaf 0x129822))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd0d9a244)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31847) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e841) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c428831) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12681c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1a432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x14227c4781f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a844))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb8d6a236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd7da8248)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1662ac51883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x120810)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f63ac5d8ab)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb4d62234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11318f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea35469855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x1822844e891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x15224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc558a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021f43a83d) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbdd742e6)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c69873)) (.fork (leaf 0x1a626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x121892)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1b235c6a8d3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28f2169ca350f3e1acc16943638fba20c2169ca350b16261c36942cd85a60b341134361847e1d0c33a867086bf1d0c4f089c486bb28dc345870c86b706d451b435991de23c411743578806137a1a9c89906a50d560fc886d06a7227411b43518d1623c4338434f946e1c54573870e869b04140838232868b212c427822e86770d1c1a2822683f328fc43481f910d90c66189831904650ce676a8ee4853f0a7c6964337853e34aa19ac29f1a510cce14f8d2686630a7c692427584ea311a197c27518890cb613a8c42865709d4620432984ea30fa0a8c15118710c960a88c368647054461a432182a230ca18ec15118610a0e1418c1a862f0a0c60c43158506305a185c28318290bee1418c1285f3002c605429185222ed217bc29117650bd61488bb085df0a445d7428185022e4a143c28717050b261438b8085130a245ba427b85122dca13bcb6504ee09ec5ab42c784ee2d4a162ca310d1d0b0e519809305830fc407b42bf90ae29041f483b2857b0d0411342bb8d121c4a15cca3d096e0ade1598304856b1c5c33c86d8812f025c11342af81f628ca151cd3f1a820a8615a8a3c853f34840008d22853b30743408c1e853706c451b402d946603dc01680fc8533266451b805714790a5e47988f5045d0a4e51a86d9159a1b5a145cb8b171a0a162ec8a38812b025451d4283981e08fc6084151985a30bc0a7c14f0d1a28ec0a88a44829f28dc0a78a3a84ff30745458c1e84f33124625817782ee060c51a86af146d09d661d8257187909ce5fd8bf9150a2f3a005cbb900160a341488bf504e62e945da8bc700160a441408bf504e62fdc5ed8bdd179e2f0c5d98293174509ce5f28be3173629c45ce400b852e0a641488bb7051a2ea41458b99050e2e24142827504f209fc141827300163b8c7708b188017002c593427384e62cd2141c283167d09fe13f8b4c84f309e45ae427584ea2db2142c28516f50a665e58bb8852f0a44146828117be2f845e78bb9178e2ed45d3829397262e2c5358b8c84ef09dc5a08239168509de13b8b4485232eac1218bac851b0a041458b9685030a34148828104f609dc5b38b6916c22d545ab8b51168a03bc5a1429185122dda146c28717090a2e1458289050a2de2145c287170d0a265b7800316e10a1e5be823b16fd0a1613a828116d509d613c827516b509e613f8279169509fe141827f16790a0e14182851dc23b7c58b428580162c92141c27316650a0613a827b16b109d613c8275169109e613f8279167509fe13f82811dbe3b7458a428180162c8a13fc273166109ee13a8277168d09d613c8275167109e613c827b1dba3b6c589427b80162c8213cc273165d09de13a8b3704ee09e476c8ed7161d09e60058b1c84ef09cc595427584ea09dc76d8ed9162109de0058b1e84eb2cb4139ca2f1651002e5158b1a80130024565800a84df0024564800a84d70024563800a84bf0024562800a84bb002455f800a800f0024551800a800b0014530800684af001452f80068487001452e80068007001452d80068003000452c8002847f000452b80028477000452a8002847300045298002846f28c45168a4c846728bc5158a4a845f28b45188a48844f28ac5178a46844b289400542239446002a110ca0f0015087e505800a843b28240054217900e001a108c805000d080e401800683ff200400341f98ffe001a0fbc7fd000d07763fd800683a31fe400341cf8fee001a0e5c7f5000d07263e98002835f1f3400141ad8f96000a0d4c6a5000d06963518006833f1a8400341918d3e001a0c7c69d000d063634d800683171a6400341858d2e001a0bec695000d058e349800682c319bc001415f8cda000a0aec6690005056e2fb800682b317d400341578be6001a0aac5f1000d054e2f78006827f17ac00341378bd2001a099c5e7000d04be2f28006825b16fc001412b8b7a000a094c5b3000d049e2d88006824b16bc00341238b5a001a08bc5ab000d04562d48006821f168c003410d8b42001a07cc575000503d62b9800281e715bc00140f18ada000a077c5690005038e00385670009037e00385650009037600385630009035e00385610009034e003855f00090346003855d0009033e001855b0001033600185570001032e00185550001032600185510001031e2a08008818b146400440c38a2e0022060c4cf001102fe1fd8008817b0b2400240bb858e001205cc2c5000902de1618004816b0b0400240b3857e0012058c2bb000902be15c8004815b0adc00240ab851a0002054c28b0001029e1438000814b09dc00440a384ea0022050c15f0009027e0ae8004813b0554002409b82a6001204cc12f0001025e0968000810704ac00040818252000203fc125000101e6091800080ef02a40024075814e0012039c0a5000901be051800480db0284002406b813a0012034c09b0009019e04c800480cb025c002406380ea0002030c06f0009017e036800480bb01a4002404580ce0012019c065000900c60318004805f0184002402d80be0012015c033000100a60178000804f00ac000402580520002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x66c51a42dd85ba0b94113453f948a1424522814d05f114f63cd85d70c410f561ea83808767287c1d9453b946609b402880f68a4f31fc38f8c8086d70dac5214525881a089a07ec0fd14650aee51b87170575148e51b834f02fa1c6c11b451f916222dc5284309947a0c1418482a500be08ca28ec9990a3725c457e896889af135c5b140fb81f63aa228cc0fb1d4d0bd617a8bee85170a2c5c744b389662e7a28bca3b012609b41024515947e1fa446388688a0f3a147438507098a2912289c4c10962293a288ca3f07aa1fa443845079d0a266c743431b9b220c6c6c944fd9bc6227c6f244fb805a08ca27cc72b03c208dc27bc005046513ce68382671a0913be66e8cbb198513b60488a3a897f29041d9407f897e28f203cc07f00f20a6a275ca3b041a081422f8069089106e60dc8a3689d3276c4ea8a5089cf0ee455683b289c7226c44b8a5089bb28ec04984db8a1208120b5c4bd02d6125a26cc6b10d6a08ba133c267147507c612a824683df07c40f7822688b7227c51f44558d861b14117432788b6291217cc4c308a90a3611c857885071afc35c822e850328e43b08ae50eb909fe51c89df04eb19dc3ac4099813202a411341519b220c9c6c9400b84fe136413a8151050e30ac141800b17720a045e182f904e62f5a005c2f904e60a345ed8bf30016303226cc27918a909fe6348c6709b2315c13f8c5889b30a1c6138325065e0c5e13c8c52850f0c5c26c82f517e60a1c1468bdc89b3302417a8bed17c62f946038bfb150e2fe217ac28717b22ee4144c277177d0a1e13b8281178909de17a84d909b60a1c14484d704ed136e1458b9089b312cc5d044d7947a136426b8a3316c2166c5af44d9946e2d8402d8b5e89af2d7c01e8b6089ab344c0038d1489a735340028d4e89a328f46ad8a4105c635721f9ce1707e63862267ce7b131239f217bcec504de3b1a148cecd00123b3a146c28117920a44259828d17490a0617b84cf05160a02267c4b3174508161028a3a899b28e44ef84cb8cfe1d6225dc143037e06e2259cb9b012a2e720dac6630cba08da0d8ca370362026c0da44af848608ca256c5850db5129e34487108947230c45e8a50893b000416a8295051d126e2e8876289331d7c51c44958bfa15fc2bc449390aa17342e144918bf617f4117435d86ba08ba0c2ca3913c21d6a0b1ca39030a058c3ad448590ce28fa241c757147105f651b81cf02fa1c3a23dc08b04650b1651b81cf0e1e053c0be82c488f3270c58089ca857b0cf415e420f841e28ea23bc96b15da25ca238c9fd11d2270a237c37301620de222ac2b308ad114e46f88e1045d114636a8a34826728cc3208133089f192c11b43b794820fb41db444d948214cc1db444b82960812224c46908d608ca222c83f109208da062c005018a030c165413394661904099863c8883091c1288aa10f25108e4348a3e877b23fc52143b18cbe19845284371926624bc4968931046e196432d8a5086cf397c49a8e6085530d4c1ba821b916a22ec11b41cf8e1a28da09cca4308d604e4221405d856628f202cca3b028a0854103403d80b228f201dc2a907260dd201ccccd0436333a01bc6650cce2942013c5cd0c390096398873514a1008e1b88039146a017401380230846009401b83b106e100de51e83690612261c3568a1d148a267c1b340339d56143c7564025804a00dc01c8a350472008c0138003007a011402e803b06e2108c019844106ee287451a8987146e28f418683690612291426488e905420e841de897110161ac4117836d070a171411b81cf1476053c13081ba88830ec41b840fb9d463a944f18a3e8067008c019842301fe28cc07d8a6d1475109625b8424887b1c4c56987108877202c479896a8847108c51e4439951a06da21bc937127a294221ac5d3147d10ce47688eb045d10c66428c9a8857193432783f6884b0acc18843718046009c01b803d007228d4212803306e203fc1c18377070a28e42eb8a3e81ff03fc519442990e228fa212ca3d07ca29020cfc19f1469108e1f28a4088431a2c48f441f9d1e097c748441d953a091a20dc261073d0f8e72f8e611286251411b4101820228ca1b8c02707c60174011830d06e20e1a209c2370fc621c21ffca3314da03ea1fecdb51b950fee711825d1c490fbe75783fa87cf28cc13480fa87a3290419f83b2877b0f441de83ee839f073c1f383ee84d709ac75c43fb84d63ada1f9c3f314790fe6353868b06c10fde4fc89f314a10fbe4928a4487cf07fc108882e839f072c0e7882e87c728f41f28a40831b28d436a818d0da50f461e88a3487c329144908b0b1249067e0cf818f0da10f7e3598a1b12e10ef61de8a3487bb0f9451e43d78bf6170a1e8c1a503221b421dac3b514810f2e39e8670879325bc586896c878f1c6438e8a508783397c2368e6084d73acc1358eb487530ea451943bd82c605f436843b18a6629021cdc85b07350eb650b8a26875318f456e863e874f2adc1da43a1943a23a44b9412d825a08ba1cfc1e704890e7635689748737216411741bb837628da1c4c157031e08da1c3c3b314810e1630e8add0c350e0e4668381876e29021bbc7a914710dbe51a86d315d21b42109cccd0426333a1b6c8c5147d0dae3f489dd11fd0d561aa8a3e86d328f41868aa906110d9e4748970861b0c3451e436587da)) (q (ReplayFast.packedGroup 6 0x19164988933046d190e4ef89c4841f28ec1068a73041d10e651b843906b5149620585248c8300fc0b485648c7f0ac414741ed83ce28ea0f5c1ed03d6089a31ec1470ad106660cc8a93033518e60df81c3046518de130825502ce094231ac9dd11ba2712174c6070a910b9e17382e9044d18ce47288e7045d18c66f98dd70c5f36e46e14629948a119c27a855e8c332914284814b08ad178e71f8e50866738cc70783328bbb37a46fd45c59b7e374a2e1cd971b5917061518d808b7f35b46c044d59ada361a268c4d509a116f66698ce48a73334c67544f9995632fa279ccab19890c7618e8c9a84f309e463b44d398ba31da198c27918e10c8662e8c7085930b242798d9885930a8c2698d8285470a8c1648321066234da151c2a31add0b2626b82c90b8a33f226bc3290b86339a194c3290b823352194c3290b7e3302194c3290b7a32b2194c31d09ae327218ec2cd0652321a166c279063a31ca13cc2fb04f2317a01ac00f001a08e402982cd0069133e39281d909f10f2e35b88db047e1a2c33b83ca87af216c2e5823b0e8a177c1eb426f8f5609bc461899113d6288220fc7c10bc50f6e5028690867314e41ed427784ee1772145c27717d20a2c2678c0085f709dc17d833917d503ee20f80fa8b93172407d46179cba39b2309ce5b1cd9184672e8e6a8c1f396c735460d9c72392a305ce391c91180670383368bf337846fb45f79bbe37da2facde11be917ce6ef8df48be336d46e645ef9b1a368a2f6cd8f1b4917ae1968d78853f33c414f45e999e60a7a2f3cccb19bd17966528cb88017002c64945e1801632422eecbe905f509de2ee8277178117765de8bd485233af4148432f9d760a42192cebd1d810c5e75d8ec0850f0a1c63d42c7850e31e2005c287001631f2144c2c718c10a1e2ee8317065e0c941448287185117761638c648bb30b1c63142919d7e0a42135ceb104d503ee74f80fa8a333a6c28c441f9cf2107a2e4ce77083d12ce73a84b287f739cc25943379c2a0cda19ace1306690fce70883fb07e638721fdc3fb1c5113ce6bf84d3854635aa196cd3d06590cae69d832a864734e419144d19a6a0c82151c33109a2134c69982a31a85134e2698d5089a313446af429f9a060a7a185cd0106150bbe67f82ee89ab33ec16443318b8a0cc426a8cf909e6342226ac4d51a2d171667185c399a2170665e85bf995216f664c84d799060ca6637831d84f2316a17dcbff051509e6267827906520c746108bfd05f509e613c8c4c899f2f9c19ccbbd17a109ee5a8827a85ef2d3c13d429186720a4417b8eca85230a4476943398672133c17b8ec8899f0a44768441f883e3a342678e82883f107c74b44b389663a2c2678e808967107c74a4337866e0fcc710433787f638b219ac33507e6387a19ac3fb1c550cce19983f31c350cce1fd8e26865b0cb419982a31a950cce2698d58865b13446b3432b86560cb41518d48865b134c6ab432b89a23592191c32306560a8c6a3432b89a63552191c4d11ac50c86190832305463512191c4d31aa50c862688d60853f0a7c19084f31a210c8626a8d1e86170cdc18584f31a1d0c2e26a8d1c85df0cd417784f31a190bbe26a8d1a85930ccc16484f31a150b2626a8d18858f0b1c1968289184a0c8a163c27918a10a2e145832b06420c2c611428b84f2313a13dc2ef09660a2c164827b058e135a2ddc683147116e647386770e86157221ac43507090d964078365070d16de11d85c90b85129e51b8717094d16d6520834307d2139a256c26f1426288224ac971098a28f2098c23f080e04d40984493946a1c6c25644618476124a1d8c1e304c614cc0c38250875b08e424a405d933229144cf805d08c101ee11d809100f50dc6496892f07620dc212ec25d1162234a004c0090759009e30180268b6708ec1eb45b192f6264c4b742b5856a28d21a8c23f06a116be5fd865117f116b61bc8aab06f516ae1238a970495110e51c876115b21d7a059ca43016602ec22143ff87fe03fa1fcc8f107f116a63878a368b4f1c5451b445788ae29122d2c75d1471168e3ad8a388b431c4451b459f8e2628da2cec6db1469166600087d484bf097c4d245919202290a2c7c929148915ee4918a448af3247c5224577924e29122a1c26f0a850eee1dd8a4087730ee4520457590de28fa2b9c86b147d0a3e000828e8ae3025451885e08adf21b451f456d800616d22b5c25d11a510fe21f8a428ad308fc0984567847601ea2b2c239006906de0db8a36859700141654447888e290a2b1c4431485158622c8a448abf1184522445f88be291222ec45d148906ce0d98a368347068c51a419d833a28d2038c00300e106660cc8a348343068451a455d847e19c2104c2091475082e1058a3a840f081c51d427d800e09f2106c20d14750c1e1838a3c8ab7241452145598dae28d22abc6d9146915563698a348aa7241c521455184de2882187c30f14790c161828a3c8a9f1d6451c454d91fa290a07bc0f71465152e3218a328a9308ec2e145478c8e28ca2a2c63d1465150631f8a32862b00242a442f5946a1ab44c386d6808f011c2c78a3485130c5417a8c0304e62fe45fd8c050ca22f945f48bd305122ee217ac2f50a820bd45dc828917aa2ef417784b305160b2413d84d7058e2d3c5318b508a832f3c5e98bb905110b9613182508337) (q (ReplayFast.packedGroup 6 0x185c3e286b6853b0bdc3bd85071b4236cc6cd873085130a746368a37146a31640e3828918ea322235dc2f70ef6141c35d460185ee1ada2ecc77b0c010cce283877b06650fce3bd83f289a30a742ec42a38d5e134213dc29d0d5e09ec1518d8686471abc1914329853a09ec1948cea86571abc19545eb8d5e17aa163c29d058d203e14e828884f309ec14e8278850f0a7414345c184f60a7435785c0859309ec14e86af059236b2198c27b053a0cc226bc29d04f6135a404c27b053a0ca4672431d853a09ec18e42cd853a09ec16642fb853a09ec17d4273853a09ec13945e5801617922e4c2f70b9103ee17b80fa89670bdc25943fb85ee0fea306c5070c19182e283860a866b1dec19a43378ef6382419b48078a0e38d2402c5071c6d200e3018605045d200646585508fd71fac51f47ff8c06181414b4487890e26241e447fd844e0af415883728ff71e6c3ed47f982f605fc11347f7948a053410647f5947e08bc3eb87dd08451fc62fe86bf0cc91fb60c38189044d1f9e2778ca7195d04ce51980d70b2a04ca3eaca350926161438d87d48edb1dc43b682368fcb0f941c347db8f6e1af43c947d98ae62bd42b747d790a6215411747d595c611421cac26704150e361c68395149d125624a8971133229123e9c537143616aa16ac2d505b2089a3e8c16f03e1139e2738a408ca32fec3288bf88f9f28ec284814d040d1f3651b87b70b4d191646b86450ab51f2e319822f0fc224223e4c6330eee08ba3e3c26104991f167338e6906ce393c72947c3946a15fc3e0c7a90aa91efe13d829d059a10c418e852718d91ef651b8261029a06e23d5c741147607a4130824e8f4f35f451e8d9f1b421e8e18d8d850f4335a46b8479d9b36367418d8d690b7d1de6135851907de1de23c6c9870d951e1629b852f08f111d649a847514891e0e1e783a7874e0e023bfc97f12e51dde52189dd0bc31f841de400b853a17843bf8c6b0efa1ddc005477f858e002a3bec1c718ad141e71788f71c610a7660e8507183a307c3be829d14711df609d8a348a0f290c2dd8c1e85ef141c51e427b84f6163417b46af8d5e28fa3bdce0d119a382a3bccec305211dde14482868d331a6451f464b82e6192a3bac1750ee712dc24b476f8a4e31623b5ca45056612dc22b47698e4a167a025ca3f0baa22ec24240238096008c2b242f985f229123b3cd7d1b091d864a8894f046d1d7e0c0818312d51d763eb87ef0b3107760ee85768eb70acc1f2837c8db71b6c51f4657946a1c6c17ac6ad05e9192e029854b807e15922a2c54b021e1512108ca43046e195c3f282111071187e32585870d362b5430f4757947e1fac2eb84228eab2b5c2144049804601242b244b98972125a1cec98707391d4651a898f0cfe0dba256c98309591d2e41981f710611d262c6858b0aca1d1e0b98a348e7328dc02a8a37098605340bf829a8daf28d435680848d0b08bc14186850dad063e2a7818f0b491a9651c87a90d4913c6156828e824f01042b24123824e048c30d41dd83ba15e226fc4f109c2137a39bca4105be1cd61f284be8e6336c435dcdc91bb61aea18fc31f04651cbe28084de810b28d438b8679056a2b442ce407d810a01f2369c2610da51cb638b82368e4f396430b86b70e3f399c73483c11c9a394a38ac2d905aa1ba2389c7d90b31074e63f81d319010a2e2938c6d064109de51c85a315c21692139c27704e60a2a388cd711b091c3e4b389611389071e63f81c719011c366f183991bc91c2e09284508e1314241598373157a0dfa382c9e114711b5e14b86d68e07053c22fca45064e2aa422f47019c82394a37fca330dfb024c07b46fb947228fc0a985d503091be636285588def31fc3958c808deb142c27f86e0843723cc377413f9bc6086c6f2412f827e04bc2b7415382b6054c2b746f3930e25aa378c42902aa108a377c7dd0b311bb617082db044d1ba60f181e5044d1b9e33a822e8dcb09540b382488a1b27f42868a448d5f34bc3f58d3088cf119c35746e3948623744bf867d06d51b864e48b0d138d1aee2fc86310c02380c30583350d751b6e3f18839040610a236cc19109311b5636a8a328daf08bc339855c8dab09a407b45679bb637c203ec07d0acd1b4e0c082448c83015432046d184c60e7a08bc555022e155a367c97b130a2942365c4d912d50bd617a86c595c2114235dc60f1c6e1adc7228e571ccd1ade2e483fb04d6146418b83ef065d1abe2328a4e83df0b8416d81ee877329041dc8aaf07691a9e6578cc28d4b19e42a746a38b961522350c3bd0322154a2bec245152a092a094c589106604a4228428d8afa0a3234fc97f0fd21a7641881231071104e51f835506a61754209469b8b0e192c311469986a608dc3f185748cdb290c4bf88d50cd91a5e250816a8d2b28fc3f489ed08451a4e462858b0d1d1a4632583888d1f175c3d4861c8d1b28d400181e10e6d145e51d8509029a145a341ca3304c603da338c9f1147d19be2a78153093119b652186450cad145651f89ed0a2908261048a8d041519ae479829708aa0a32334c1e70c6d068e3cc86a90f25067651a819d1512068a333c18703120af2332c5810519198635d86b7045d05c60b882268cb3101c20282268caf290c2a9855b0fca19f411b46558ab607fc1de46538f321acc3c94647947e17542d2815b0add) (ReplayFast.packedGroup 6 0xbec5dc41ff9962330c2cf41cb839607fc2bd48d981262362487c4c91b11243651f88c50bae1212485c80b101a08ba483c2270ae302441b9455d948625fc2a942fb85f609cc3288be48a8b0d4c43b887f0a89107e361855c826f04dc10f85711406107c50343cd87860f322d6c0890b591cc651a803f0e61185e1c988b50c2d1dee284877a920b0acc28487c492070bbc66b8ce88b5b0e642d64901813e08ca47fc3f31c811ade35b89c291fb014c51e48f1947e175c4774131829604c2177c6af05dd0a8e35782a286171abc18545e98d5e17a214fc6af053d170635785c085931abc16448ef947e278421146b795e22732225c44b03c628ea30bc6b70465180635e87b70b510bde7268a45065a395c17b86171c82180471e83671ccd21be51c85d710dd239e130824480a301442b248e59466218e049883a8c7f164432a81a9046d118e0a6846280d70df403583728a1713fc28589ca85cf0af411382e70c7d21864f0884d138d1db66c587a68dab28cc02b86d48b1f17fc3cd879282ab05544318861040511d62c7847504651cce3b68a388b4f31fc3998c808b3f336465384f888db397c730894508d90c7e6c88d9302a20c7a03fc5a70b3e00f403f83048b3b1674568855691c710fc09dc13b14711a6606b80df0d3120ce4198a3e91b71d040d1409d9476098c105809d040920ce419835491b3098c10247178e2e1562039c0730415234e0438100892b12dc24a48cf8e861d1411744459b2211146c948cb947a130c461c057060923062618a3c8cb7024c1f4837284bb196c12e46af99ee1ebc67a42878d5e0a1c45e8c74850f0a1c64648bd98fe32046368a9b18d522de6d488471b4d11b672f846d1cc113162628a3c916328e44ef854e8ccb1814332454d94721d044f085d702761e6c2a74161948619fc3f4854d160a0ef2095c12b02c208ba304c8dd14851646521859115ee156a303c6070c1208ba0e0c1c50382293a456c5cd0a9122ae4b98aeb12d122a651983e90059229e52282f909860acc452cac10ac121be51c89e10f521d0c43748a398b2134c51a8c891916071c63583209143095420ec41d0491227e51b8283039d19ee6f68def09fa373c2e2405b946a1c5c33d8556807b016c01e8a3291330a6414d4847868629020acc1590c350f361e68a4e8c93174c32486228d97260436545e78bce32ec66348059486277c1de40118022005c15e82ab07ca0dca306c6070c120a5a305ca41067a1f9227dcd91108e364a0d0ca33057a0fa423784fa808b290c2b181a10336011422444eb89d6291219bc3370c190c8e19b860a85df0bbc19142c7858e3232357c287191d1836402860c865b2014723432b86561abc1968d7a912b0cac6bb44c9865635d2262c4c5148a26642648a36898b131451e47af8f5e28e23e5c9dd0f951f263e48a428ff717fc3fd46478c8e28e2438c3e514811fde46288708013267400447278a6e1c9a286ca3b13fa14343fb413381a604ca449c999148a28f415984c508ad1fc652083e5059e0eea3a3c79b0f5e1ea43a382488437202c10d46698a5e19a2174c73f0b9e0ba23ecc80d0fe10eb62cb83ac88db11fc236449d8fb228fa22cc1e5068201ea05dc405067a0ac424e40af948a02bc05d84588f1307a40bb87890489134e26884d2911f28cc04380fc911b1f84439488b84c628ea444c9fd1399221e4c3874a90631fa44bf8830910b27844e4487d882a105c11348758e822712438c5d70fd227b4439486f8cea153a266ca390bae1ea426643359c060cd2436c8f506bd21ae0bf886980aa1592433c8dd13ba2732432ca350afe155242fc6770ab91e1647487848fe3165c3f8485d8b9a16ca2b5c8bf0ad515464f585508e5f049408785a68823079c397440f881e104411340ff946603f453280fe8bb317643054857856629122cdc36714890b36166831d0862071c635405b80b6166c51b4101946603f45338100900f37b41f9c8071bfe0fca1f3ca3300ae0f9a104c209147521263108acd0c451cb638d872c908b2fec5fc81130ca228ca2eec9e70aa10cce2ee83329083293c25a81c506b514c62988a408ce319c451c483f948a11ac0a2845e907728cc13180fc907305bc0b9822685c72664141896882430b8c51e411d88ce04740908448906f02e411947c19986335a3ddca350b161f0225dc4bb146d00263dd8008903726544ce84e28c8b290c4ef86448d0328e44f085d509050eb635583ac889728ec284844a83bf33343b68cce83b7076c0ef8a4e827704ec3408a3488db11b423e8a450466250c40d4835900a3912419c5d3046d163e2398935148915ee522858f15ce15ea417c09306f116de02683fe825f28fc09785b6905b1e6c2eb861c90471d044f089ce9043000c1c98232903f27842a7481b800608da3f9c7f30b3116ee136829a83930abc03380f6827704ec2dd8a42825b03e40e4812c902b28cc07e83ff010e0134224469d8d7a28da101c8390d3a080a408c7e912fe20e434f8203840608da0f4c1e9147507864628a3e83b331fc64081d903c208ca3e2c3f10ef7024c1b9444f8c92113a3abc1090216293a3aac0bd0465155651a867f130215520d1c7b70345016e02d8a3c8e6305cc0cd47278a5e18d235bc257046d15ce51f89e10ead141e51f87550ae50bde28382f70e4d141e52182f71cb2)))) (q (q (ReplayFast.packedGroup 6 0x1c2e2df85c28ac71f743f94277947217540a982768997227424e448f93c221d2245c6db046d04de51c89ed099504be6668753199d04960978137146a12342458a3910de278409287ff143618142ff87410fae28cc17389c4824b049425b8a3c85ef07a44458244824b28e44f08137146a1ea42eb848d091e122c52288e90ac60afc42482e705ee07e451d841d04c603ac12281e90e1e271424489530b0a1144092861a8ac704dc51a886f025e28cc2fe8a410bf628e44f085d7091a122c1d687f4891328e43d486a50903191c11b44438bae27840fc43b59436236a097c8c5025d0eb61da8ab712c10e764f989cc825f04dc51a812f0f5228e2097c137146a1d7424484811472175c22189e10d4a1234245870b147a0eb4247848b091212342408773148a23a42b1875d147227842eb8137146a1ab4262812f073a254c4b1858b0c4e23fa385ca33057e0b9c38588e9148a12dc51e43ad826e28d4437856310aa1f5c4b283ac825f04dc51a875d147227842eb86a50ac61ab44aa896512c604bc49d475d947a28e451d874103d2123c245897b091e122c244848d09021dcc52288e914721d142eb8137146a21bc2b186ad12ca0eb43eb88cf0b1606343ae894892f728cc4bbc2630489259e56984a692cb04dc51a886f1215236646c8a3a8e271fbc389470b93c2175c4e2870f12a61c2c3df493b83f208da2b1ca37097a28f20c6ca350b16261c0c6405b946a1ab44c0805a8a470aec51b82370b2a148a223c4470ac619c449d44858fd21212385ca350b0a1c2c3134963946a1c6c2c2845092af31ac4ab8a36822b0454310427f9472175c13f42758bae27b413a43b5919a0ed24abc33112ad258646683808ef312cc3bc45758bae15d24afc70d0466256e6f183931bc9255e218876f03b91e766be8a3d1ae636143ce48219bc637943868821027d251e3f4842292830e641194939829e251a395c7250e5608da2a3c50f0a022732099c44f0266165456d85469223333466b443f889e18820b5c1f9089d04de520816b026e10fc51e48fd8c8e08dc471c58711c51bf61f486fc887f28cc21f8a3b00a62a7416148b792be25944e2443f8916123451d860b0dd104de51e8a390bae27840b581e9026e1224240848d091e122c3f28a3b114210743d783e50886063c1c0849d119a056c21f838482d705ac51e4849919a0bda28cc2bd070d05ae09b848b0afa123c1238a3913c2122424684810fca28ec1318a330bae1ebc0f8816b0bfa2124221818f07ca0e0424e88cd02b60e140fc8587046d05ae09b848b0afa123c1238a3913c212343f28a3b04c628cc2eb87af03e214642458a390e8a1d0c244848d090205ac51b85d713c223143ec87f48a33231430f85189093122c24685d713c20f941c088cd09c11f9642387e48f7f07e40a982368f1723143fa47499092188c2c6819a8a3307e449344e18e861d143fa44b9919e16043ec8385146e1ebc3d5424d84a6096c12644418c3a23f43a4410f821e186a21fc1f907df161c11b42258a320fba0f6c4e109ca293a09bc481091215340f6848d026e122c2ff8a33057e1ffc50d8225138a0b9e49c8a40844b1e2c09b41ed8ce2277421f4137947204dc423848b0e6e28f209bc79b0e82120424485d7088627842a788c5026e09544a041378f361d0450d84810912175c22189e10f7e1e4c520848d091e122c09b879b0e82286c247848b147611040f38471148a12dc51e4137888207b44e289c911d212e41128a3b148a28dc28781e503c60b9c3fd8239026e118414b47bf8d7a28dc25e8a3c85ef29041f4844c859b14244888a44806700cc17b41dd83ba2ee4166429d916e00cc14e46bb83ba2ee43df46af80661aea2e1c8b70b8509ee0ee8bb90d5e09ea194cbb903ba0ca22f8c8b70be10ff645b83fc84f32ee413c45c1977207742e0433197720cc226bcbb903ba135a404cbb903ba202218ecbb903ba0c72139cbb904e510c60ee8430801707740058ca3197109ae019826a87df00cc1f74951916e36c24a7c1dd194125360ee8c9e8d2b22dc6d94575918a1a52221c281088507de0918353046e07dc2ba494b8bfe2526227862691ff07e447f4947946e1edc2cb889e928307e41c4493f87da0e1a471c6630c350106020803488871694221867111c524f60208050927704ec2a7493987d20f42164c1dd116e2ee46be82c88ef300cc07d8778897323dc47484b914891d8623a82430ec124de33b8804926b23a428e45398a720bba499c14f039d011609a8044925f277c43a492b92fe23744b5405f80ea017c41b49298b1208da019c033147517960ee8ca10bc913be66484ee924f23fc3124911943623a44e546618cc21edc3c946258c422b3c31246d983521b623a9c21914750e263a9853d0c3a04541c4416d8d8205b451b46e78afe1b9a47fc54f0712169231ec1350c791f9e51f87e31219077664a81e9192d072e65d8cc70fcd057e51f8a41148a26640ee815f1222072c42389b90fae1afc28e8a3d05be141e5208533070d085e6f688fe8397085c0e58506924b072c10b88c510e5248e1f48a32924314dc29789cc923f20d472b41798d7a14720b8c17902e124662de82a286f70dec539837c922b333410a8cce9227059c12a87aa8f8308646538ccf195e1f022bdc2630af9085e0e882170af524461f28a3c85f7) (ReplayFast.packedGroup 6 0x1e44302878f0c060612053ca4511d228e401488c50f36175c30e8a41146a1314019833f014e14bc5198365132e209c47841858866146a053ca39148a231429e83710e8228e43cd88c513c2286c41184ad138a10ac4bc8997032100ce50d848e8053291447480291472175c4628a41146a131405380291472290451a84c506e200cc0f489e114762a740f281e3147a28e42eb88c507ca1bb41c381f9057a1d1c1c2818f0c8e0fba019c5fb0bfa131451a8a3906e2329c5e782fb114625346578ce10bae23142be826713c228ec131826117c628242798a3d00660f9419f896507a21bb411f87f4806732ec2cf84f919d20bbc2708dcf1472329c6708a35148a0dc451e83e51d3232ec0c28a3713c2175c46289c70a1e00cc2c38595070a0d743d780010fba166420e82a113ad00ce62c880f050e17944a78ca71966179c5e782fb1146253465784ef0bd233b4185832b112a35f46c485ed0f4e1a542f88a3913c219446fc8dcf1cde0a741ee8032814f28cc1f480a70bae231429b83e10a3603d44f084e0814f06a40f489e11476079c54e81e30126271c341883b0a1e029c15e81f90e8e063c47e41a9946615ec51d418598b2203c14385e5129e32cc2f38bcf05f6228c4a68caf09de17a4676830b065622545228d7d1b1217b43d386950be228dc4f086511bf2175c4628e6f1016242c467835d05060d440ae85950b7207e40ef8033948638f40194029948a23a451c85d7118a29040148a41098a28ec0c281e9153a07940f18a39146a0dc4462861f147a28e44f085d7118a0f94376838703f20af43a38926830b131451a8a4114720dc451d8cbb03a2061474c8a17142633846538bcf05f6228c4a68caf198615ec504859f19d20bbc27c8be31b9e15f41308a39148a097c32888c50c3e338465381a91c7a278462c880f050e253c6598bcf05f6228c4a68caf09de33b418588951bf217942f385e9065639bc14e85bd054635cc3b68d8b0d2a17b42f88032805328cc1f483a103d20f844f08a3b04c6024c0f381e30d06271c28780a7057a00a43a38440874328cc51c8a45146a13141d0857b1475029e1f4865b070e029c01486e887c314dc29789e113890e8651983e90bae14dc297851b134a0d7c0b6890b13c20e8451d8921130625e4131809313e627e4127883b0f5e00dc31243dd9472175c4628946853b175c46281df03f106a62eb88c5128d06165098a1714722784462861f0bae26bc4de81850afa098451b8925124e08dc3d787a50c92091c0b6819112de25e4413851f10e5064609083dc830b28e44f081630aee06440d4818484bf290c4bf829c83a328d42628a3906e2175c462851b02da27842888a3913c2175c46281d10e8a12e43a180cb0fe9074651c84c5148a278428d88c50c3e175c4e789f90836091c51b87af0c4a249c256864f0c9a10ac3f1843712f220f4439825f03a21b7c1f04511938a12e406584e0895f0f940f783d086e3175c46285370a5e146c4d2835f02da27844e284b901961fd214ec5d7118a290c3f489ed0fee154c49683710c4a188c3d285870a3e144212bc257063d05464d18a3280671e9c34a8d7d147a31ac51b8e4d148a16f41518d730f3a00cc4a8815107c61aba019ce4d148a316451a8d851b360a744a88e5f1cc237244a1847d1bb624ec01943e39cbe39841f1847f08fa12ba019c5c10bf218c42ec803294132f3c62c8a3514662f8c32881dc940f0fa44174a0384da03da19dc16f02e60cec41c42199976335c2cf8a0303bd08566668ccf03be086410a84f6940b0cb472b43bf87ca0b3c1df49238bfe248c27345c38b862902019c33500650cee19d868694071bdc2184115822a18724d6c945135928062848a3d107e0ffe519809307d2142451e82b30022241c02982e1061a0ffa4ffc509024228f41f289aa93ef23142e6842293e3048439a8a3c9183286c26288dd0a361af4460499b87d2266a4f7cde31bca27ae1c78397149d047e08f811c8c970b8432549e9852e279e141851a93cb33b418549e387d20af427343dd87ba0f424ebc17302de241a30bc3990c2d23064608a3693a3018441b49b599122532229c453050625c24d9c16f0261241e15e8906935b208440349ab85660af427889068ae3133c6404347868e15c24d4cd9b12a126964f087451389268e13682c28f070b3c3c149a1864210c24cfca41067e1cd639a8a408243048452043139bc637944af8397071e076a165c3130595266e0478372932f25bc57789728ce719cc730499187d2139a4c5c4311961210e21884f889f736446c984fb108629424becde31bca1c3430b45c387d2139a019c0330b8619b41f9497b9ae6361230bc8bb0c2d25962818a410a5e0f9404883d105fa0dca1aeca3705060d724aacd9b12a2370a4a9c79d12a1251e4ee894692931fa42ae430d861a017c1ba493b98fe32040ec82430e5511ee1be8379054a11ea46dcce905dd222e2188cb119851d561be806b0ea921d6049809c8d0f0aac14744d789ae0a8a33dc08f01ed19ce23e847f04650e9e1d38a408cdb37146eb867b1b7103fe04480fe8a23144452145158ce61a1c20f451193da19b21dfc33f079e0efa0aac3cf12fe27b428a85110b9e242c0aa45df845e177c174484994861fa44bf89ed07791fce2e082c90b861d7618d8d688ea723a450d89fd1045)) (q (ReplayFast.packedGroup 6 0x33bc185448999162532240c50f147511060fc848883ef07dc51f443394022912218c99114810d461a88a4087df2bc4270427784ee28fa1edc8cf0d0908c61188a40877b0fbc520435d86ba28fa1dbc947147d0eae33d8a3285ef1d0417b430381c61a620f9c1e903e50a8e1d58a40851b15d451f425d917e097210dc853043504ae3368a3e81eb03d4095404182e6010209cc139054509462198250820f28cc08385b6836b164c14641198c361a640da404d809a046415742d985b20c0a1c4c8c90bb90ca640482a2860705a449e43018ce6397a106c20500d20832177ccd70a7107fe65d81fe826728cc06b8132858b22fc528428986520bba12fca4312fe1fa41de425b8d1616e207bc301060603da128c90b0ac608ba09ac8c5130604d2120c43109e508c616783b682c7098c0f3857c8273329c40441358f5a1542053ca1313b22732023c8cf10c1011629781e70af500ee09083ba805300a401d84c3147900ee014803b056628f201dca41008a0cf451a83411072029c12a84c5005204e41288a39006623045218ab7007628cc51b86bd11d223dc3a089e10dea011c51d809310760b941ba8683020a041c374835d007a112401f8327033a053c26785a0808f28cc55b874113c21bd4118823d14761374049883b028a0dd41a683930087175c24e403b946e1af447488f714721d044f086f5146a1edc12a8839008e173c174849d1476025401d82b3147900ee01d83750732010c2248233028a0c9a021ca37146a000c02182a9033a058c3b440478c1a1af447a8a1b146a242c14b896d0472165c4c482270cd604d4023819a808b00a402284c3147901160148045056628f2022ca3d147204e412887410052278437a8a41014e23045218241098a28dc35e8a1b13e225b412d8a3307d201ac4cd8989006623dc51a8a4304aa1cd4376816f0089096e51e8a39143628dc3a080330c1a1f6c3ca88f311ea1edc4bc86bd13c223a447b86f5098a0f940358373012a0ba414b8597088218040be84490d1a1cec1ed82c4848300a412082b314790906014813914722904120874113c21bd4519865b1475090609c8a37005209444608a43147200cc47988f7148228d42628241047a28ec0988a3d0e82278437a8a1b07ca10dc1b98239012a0ba44f4425985122532128ca39005204e452080a7090212a42eb8a351486096419f8389147228ec4f0825503ce137c24e8a3d03ce0cfc27f875b071e144c12d825f04a112e61f28708895b228c4a644a98a5e2902243cd9d12a1120601488c10271110626284c31272117a1c4c4c511ee100c521897f132e27c451e853109861a7428d40a7827228e42eb879b118a0e2451c81390e82290419f8a39005204e44608a4303da23143cd85d71476029c19f89051479029e51985ff0d36189429780a708210e2601989e10e821ffc2a785a50c3a0e242c087e3052e27da1f7c2cf0e690f761508906877f14bc1df43ab867e14bc2e142b1852e00ca116c44908bd07b647b8403006504e60148139146e130c51e4139947200a451d8a35148207b40f281e3027205cc2ba8a430cb210dc51e4139947607b40f181e5153a28e40148a41027223142eb850913c228d4450822d0fb228e451d8139146a22844f088c50bae10743d783850b0e0682116ca3301260fa420e80fd0ffa1ebc11c88e3034107b652081ed07ca28f20f6ca35005228ec09c81ed1472290451e816f02e61424159843713ae15d42028a4283db15ec450841d0f5e28e44f085d7118a28cc3ec83850b0e068651c81f909c2063c2404139805204e451b84c3147904e651c8029147604e40f481e314820f8439388f711d2290c500813903d207b451c8a410e4e290c11a8a3b03c607940148a3d0a6e1bb41f741399472175c0148a3b0a1207b44f08a35098a290429b886d07ba0eac0b6816f02e608b428d82bd11ee27fc2438139034223cc47b816f02e60af43ec8491052e233c2a4823b012a0ac441c41a19466024c1f4849d0b5a06821d5ca39005207b451d84c5148214dc1ee8a43146a04c422042b18ffa0ac41d5828e886f142415983e5086e26aa220c509147a0acc1f284a908820fba254c509146621d41ff444185c210de16d890687df0f941598509086e008c11c83e5056621b446285d70a12278424e87f509c2269442e88f711d2025441f83ef06e910de4d58405120d0fbe01d894087bb21b446e877f134a242a164ca3718da071c16443a18f0629021b8ca1313061eb440042d585aa049a19dc44f0922188a0f6c029147228d45208a3b03da100c2ba8a4283db28f415981ec853b10c400287c103b109365fd811917f107b627f833f0cb628cc29789e10822130c25884c107ca1d6c51b834706e6025429781e70bae23142ba87d9093a290c270838f0b6607b43fa824d047e1bb419d41d183b608ca014ca39148a074401488e9006500a60e88a1b147629140e88029148228d414e8669146d0d762ea88bb09390d46376899e853b23a40bc4259895213941e982590a8505960b2863c84bf05bc0b982bd07ca1cd417e82db13ad074652288e9098a28d451c8a410052074412a8a3b083a05bc0b982bd147a0ee439a80e708b21bb20e8c5d7118a14dc29783e10a3626941af89e1122628dc35f87f483531b0c22a890b0ddd029e33888fe805300a452284c5014e) (q (ReplayFast.packedGroup 6 0x28fa0ddc8eb0ac506e651b81b914d206ea442c6b30d5a05dc4738a3690bb1ab4474899912e1212e0b988a0900b237440246f9946a1ab439686f8902f28e44f085d70b4915ae457856a900b277c27847ad931e1eb23feca4105be0f423e0ca430cfe260432a47b1948a1404201883e8f5b1f04521479f93fa222457889c280eb01d411945db8a12241a024c049044d171e3eb848e8a93171c2ed85488ef3291415986188d770bec40241dd8d76077451a476985661ef2218ca41057a10c239ec58b0f3e189a302c7af0f36091a163c2c718fe0a1c4078c5918ae2a6464043d9947e231c1ec43cf8e7a1812101c3cf040505560aa8a3e8d2b205c3f188190d291abe3578a3685130a2418ec31d0ed11db618e87fc81af034c06b4129825228d2332c7410ef1116e067845a81930324332432f865e290a103c9fd040d1d863b08a368ea71eb451b451185be1db2231c4c308c5132e2658a3e85230a4451f40df81be14422b1c84b0ac51906426875289e3272c58189c4895b0b8432043898f620e221b8c9db06e1106620c84f086b70d6c6f1428b851612b200ec01d00320732010c021003e07323dec50906e9069e0a781a70b41193651b81670f7916e632685b88e9318843d78748907b1ba4369483b85b60b8437482db0dda20e40984809930e1ab41e4409791ba2022015c0a90056025a018c30f00620c12419ca33012622a2417c8dd125d06660cc8a34905b259c2914823898a25c2402c95710091fee0dc802f1201092e3d7879f04951de650d87fa8d2f398c74c877888bb29142af8a9108b916de29985b68b47149434b445b946a13644c3882288432b542d1435b9bca116a172c4211489047e37482e4823b013c1ad411b823a047c08d84488aab28d43d48554904719d43dd481f948214cc40f41c994660fb402b81c88dbf100429982df0dbd207e16f809c8ccb203422a86648f4f098c37482448d5f10e40dc804f0d5d00be0dc802f05351bce3d3896c8cb72a4c0d9432f8cfe277c2ad40b18d661bca04ec93f148100b651983e9067e28ec131865b065e024c01680b1013a08ca404c97f08ed20166358a37146a315c29389a0884323b44cc8420900314ac520472b948a1cac11947fd8ed2236a3edcdef07e5082651d809304111f1e40f8a388f8319fc4024397927604e20e8c39703a11eb60df814103711b6651e83f1118519be33786d9046d1e9e584896a8f3b1ebc12a861c80eb01d403383788f2f053c10242b9807a0ae23cac5d7118a21ca3c7c50906fd1dee15e877a8f1328cc11380530391018e03183868f070f943bfc2b300d51dd64a48a428edb048449546098eaa1124304850a8ed30bec2688c75136a07fa39fc73f0a911b5651983ed0da91d9e142849c8b3323142cc4203918e080a003c8b313d622e4003410584fe1f5a06bc0d70b0e252a07fca33020a03fa194ccbb06511d8e519808d1405174e3f5842883b3231401341d38ba61ca20e6cc7f1902076451a8527146e074c0e64207890228ec049846e813f07a44738a3a8137026c04f82068ec3070c02784388e771ba447345a39472277c2d1472184c61ba42be44a5894a1dd236fc4a10ee91a1e34382df148105860b08a428d0f286c36f8a390e4223dc247868714811c8636f8a3914361cec34287208e7714fc51d472b88920a9c2af4729918a162c30d472387ca013c02a82bd0ea9136e51d814d09b50d162c5845084a30d1412847218bca19aa378c8d714891bbe4e289cd03d214322e6c33d0b9917ce1fe85f2871326341c446df948214ac4cf46af828208ca34ec2a70ac11a662ea87628d2b1cb422845598e361562346c9e1082505864f68160822f045c3b0436b931e19fc1b541619486263c0b0468b87ca015c049826d02051a1e2f287e48d0b1d044f0863c88c714241598462839b073411940b7816e02b42b0467b87da2902339c741110919c6217855e8bbf0d142ef4143828606f2145c4d3136a0a2c244466d94660414469466b908e1cd231ec9c916162712302c9ed0cee175c3cd8758830b11540c245718c0a15c2301c85510a6115430045f990aa214c22a85f88c0326fc4dd89688bf326fc4dd851a8be32bfc48645eb9b3e137a2f4c2690f1117962998a408bbb12bc2be45cd85b61a1a233c3c508cd170645a87e689c70d4c39484e289e30b6c27845bf92e60f2435f829685232314478426b84d60a42154c2a90939167e2cf8a38865f0cfc19745bd99760a22197c3e9065d132e2ea84ca84071bc410184288267034c09941d1872607422dcc7970c4116de0ba88a08b5b22546c4425784ae11122cfc5d70f36063a003c00714a116662e9889d10e50cbe281882e862f0c5c19743478a060d1a2c9c5cd0845086610c89108aeb1c843918a508ae323142c0882c84eb28e439e879b04e9154e13983208aa3367c254438f82ce1f1a0e8c399071e07422a1cd69053902f605e82a506e914566ee8df0890f1d9c4d4429d89aa121c6be85be843332ec51d8219053a167a288c0dd01a220ca287c57118fd13ce63f872b19010f4652083e507a113c61a484f08323064452044af94822a7c25744e591da1cf428a432b8bd20caa14fc29f065513862f485ea864b0a7c2f5426b84d60c9218bc26b062d137e34a85f089bb1a546e444a98d2a371a163c2c7129d0a1e143894e8617) (ReplayFast.packedGroup 6 0x106e6d084dc8823368426f43f5912a17b21d5c8951b150d5e26485ec86173364185431d99b2236a163c2c71969002e163800a850f0a1c6594313850e32d2184c287001507760ee84f8860f077465842fb85f6134a17fc2fb09a109ce13984d283ab03740ea42fd863a22ea179c69514690ade5478a3d056e052437642cd8a5e0fd2157c83912990a7e18e85bc81ff03fc52040798a0601e214cc485147d0886299888684131eb452141f1890208220ddc1210821032e40581ba8193032c06441eb819a116a0ebc0d309e9075639686790db906c63eb83e082f314dc5204169943620ba0a0c60d076904f64f2829e81ff0b5c22640e184e6134206ac14d114d02ce097801d0b4e13da041c287001632d42f34081862607540eb89ee80fb23f428486f080f31204166407180e201e44598a3c80f301f40d88a3d00f2290429785dc80f328f403e884d148201c451983e9036226fc4dd885510a6211c22a85f9098a038414c851d061228dc06a823f0102020c03c813d0fae242c480811d12d62624059823301fe15c451c40e1947a29144828a3a816728f415280b3060d035651b8a3307d20eac51e86ed0db20aac3c48169055d01f60388a3304c628ea038c84d00e2290451e807d0a5e035203ec1f110a6215422a884d00e2291427f8a41056626ec3eb823900fa14bc25783d1024214443018a43098a100c1ab855f085e28ec30c843681ab08fc52282b314820f9427f893907a20b844838a3a80e307c40d88a4100e21f5c51c8a3d0a5e29041e88929146e15c43348a3a80fb20043fe4071947221544dd89c103e21414429845509ca26fc5208b0101aa07c451d81b1137e213442380e1047e01c4281823f148228f41f282db05c20a94483407180e228f400f850314820f940bc82db05c2241c51b82fd05fe098431c807c80e328f411f8a4102f228dc038852f077103864978a3c81ab175c46283710a5e1e6c2c785b90a7a06443dc864f089e252c40b8a5104421f9a03ec141036501c637682db095a0f94281890703d601ec03e82f305fe0354070807083e306c40f88a410a5e059c20d8a3a83e307c4520852f147a1ff20f8ca3703e229044dd884d10aa214c42382830b3a13fc2768a410a5e0642276c601147a0f943c182b306e618dc51e82b307ca131427f823f08060174224803109da1bb231bc0971485167651b8283126a29120f8c1f11475131e46285810f3907c6520852f03e228f43fe41f18362290442689bb03e2079c3eb852f098e1f643eb44c7946e0e3c3d78a390bae231446b448d9472175c3e341f183ce290429781f10c6e1f440b68a37147a0f941a88347126a215a0d8ca3510a621544dd89bf147a06c43c6886f12151046262848d07910fd619f8410860b167451a410f94660fb4182410d821a043a184c299098a28dc0d98a93113105c62508171092d09c613883f5098d0c1651980570ec506c6520833f10021cda0bcca41067e0f9449483b3133e20040bc4169947a0c1418482ab036205a411340718c7201c41194505947a17fc51d8151146e141440087fc8a0b23a450d817882a328cc02b815080d301a411943158a0a0c52336ca3304c619b232dca37098605342dd826d00ae196a242c9ed09090d5e19f8356851f19c414745bb946e015c26185ba92a324dc485494f947e21342b94327948a05142358326929b1ba409882268a6b0c5c29a826a9297264c4bc897481ff28cc1f480fe89eb038c399438d909a19ca088c089071a040c1ba811109ea293a149ca3513020a4a4a4c8c506890a6e32d829a8ebb35f451e85ed0bde1d742644837806220dc1874423947e108c09242b7947a0f9415b494790961c82211c7eb0845232e51e83ed119502d605a8029147d23b651b8c6b0a4e24b20d2ca3702ce23b20c5c1a5031616824a0c7f911cd1aee46683b884171aec27c40699476022c034820a927f23b451b48d98902236249ec05f06211d563aa855e9273290416d860a926f24dc5214469948a0a9c234845c8bdb17b46be8d88925f2904297899e86430bec19048e3829a238a2ddca37029a16ea10cc21911b502b605680b506f924b663a89b490eb21d451d492985be249e50d892591d205e2488c9fd109a273a443c17505ee28e215fc533057d119e1e9846690c70e443c7437994660fa443143458b16221a145c2d1051501de4c3834480d301a403b837892031154485892a91ff175c31348fd8902140c4e548ed828206fc0dc48eb809e070c0de48cb947a0ab446548e3946e130c14d48d78b020e12469c90b12d5131e26383149187242c04b48c18cfe1b7245dcca70b7922662628898841f1fec10744f7922a13dc0ef47bb93aa27d43704363918a0d8a3b9c98f0cfe1eea29cc129046d0a2e24f8772823b28dc0e1811c8513127c092849683ff077465384f905f60a2c0ff8a390a720a2409781df000a073245cc581106113ae51d814d09d5133e6408c7f199a333c0978771099d22ce5198847103d11b63b8846c91531fac2e6455d825e22a223ac44908ea15721abc4ff06ad136e04884da8d971fa414885e58bca214c42a88dd11661b2c4dc84cc9167214c266880d119d17962f288470e6e28f2457c6930f52175c56e87288ea328d42c587509153077c51d8003122a08ca451ca370b2a1c6c1a7489d946a24a437c4563909a))))) (q (q (q (ReplayFast.packedGroup 6 0x28fc16f8497024a1f941d685731471030e333853307ca0b7c1c3409b85be026c29987e5081223dc51c8033147d026e20580c708b21fb429982df00da28fc061852501b2026c51b8999119a1f9408882670292051c2218a38829328dc35682ba828f107407587af00da28fc0a38a370d5a228a0a3c237086a16342b2803d147227840a986810d921b1c1a74111947e28e42eb85330816031c22c87ed048a07a451f82df0fca28e44f080d9119a10743d78647018607e40c7823701b71ebc07585850709026e466853305be21a4343841d14721ebc074809a81b314cc16f83a6818f0b7c29983a701ce030c466828506ee162c1c240c3881a14cc1f282df017e0af41c340c1846e1cb42c281230cc615b205fc3e51466024c0298682815f14cc1f282df015e199c1c340af815e01b451983e501261a0c0298379094228d416f8533147e1f9451c89e105ee14cc1f282df07020f441c3860b0c7a0af43d383b10f22036c34940af894228d429983e505be0e041c3860b0cce28fc0578687107a10744348a3901d222ba057c2df07ca14cc51f83870cce0d0c1e88381119a182c2508a35131201b451b8999015e07a43748a390472278413b80bf094228d451f806d146e0fe44f08999068626242e78359045e1c3c06088b70e25030651a8a37105a227205fc1f9017e10743d7818f113902fe51b87b70d52148a057c53307ca0b7c1c3866700da28dc4cc834106860e04466860b094228d45618a39015e02fc2508a3705be0f942998a3f1472278424f83870cce0d0c1c088cd07a226242ea85cf018228e416f83e50a6628fc1c3806d06860f4450d86848183091413380c1094228d40368a3707f228fc4f089990b0608bc06182df07ca14cc24f838706860e04466898910161b6a061c6ad0a4503061b7874f116e1d2c37c40bf817e28fc51c89e1146e034413b815303421d0424182390b2e1aac122813b044e099c4998568817f14cc16f83e5070e199c51b80a500da266451f8343070223342508a35147227840fc86ad0a4502be3d78799048d029613387b7048901b652282b3096e0294200838b00da112452083e50061029616f8a4080ff1c243b3406d8116291428484010ed6053c06a8a3f14820f94052806f0ed214cc52083e505be28dc15c82b300de0dfc19f8341067a21440368285015e090c20084b702e228d41c088c706061cb403f85a1072a25644ae81e90e0a2712052ca450a12035451b8a41015e0f9404584b708021de40528a330d06207c02982bc815f1ab436f8a34814b29041f282df147e29140578a4107ca291416f850901aa28dc15c8a3f08021dac0a782b3071612dc50d87b7039e256429980a50fca123c51c40af8dbe14cc22c8a350c16290429987ed083a0e0407588af14710296299808b148a1004284833f059a1e3c216828f00de125c22c87ec80c3262c3b78306802f14b42048496802b28f400b80150dda232a028c33f147e0184522826900a207a4052833d06821fe4276853711d20d0c51c89e10e8a1d0c35b85d7147623640a382bd04721212052c33f147e018452288e9068600cc51c40a1824202c2028c341067a1fe40308a45067e23a451f834300a214dc4e289e11471014619f8061148a23a451f834300a200cc51c4051947e0cf402b84ed049228e43d78a3b0dd21a2c16182e100a203641d388cd0137175c2c6838480c328fc19f834306820cf402b83f10566130c15b82690ff2026c521851703d218d43938061029a052437682bd06220e9c0f9805080c309a419e83410ff228fc04d8a4306860cfc46e89dd0a2e07a451c86e10dea130c1598057037a018405081bf0ac228d448b81f480c3130c19e8341056e1fe402b8269037a28fc19f809b1486277446e83430e4e1b84122824900c20b8404c8775122e0be2030c0a504e2130c159805707e20c441d38061018202fc0638a4f015e03044fe8a3b0222024c4e887bc815f158405780c3046602243e741f593020cba04dc33d06820adc3fc826909860acc51f833f0686015c1f883d90912026c2448339147e0d0c1f08a38813728e44f086e103ea06f445389fd14761e9c049868b0f7a0b8404d893c891307a428b43d986720cf41a082b70ff209a451f833f068612041ec85370d6e28e21ecc24503d228e44f086f4867323dc474853f14750ade15b8a3f067e0d0c19c833f143628fc1a188f711d20be4240867314710ce60198a38856f0d0402b82b683eb053451d41f385d602fc29b83a7048a092407480c703e60f6419c81f485f70bec4da8489117a0c82276c26904890a6e14d8a36863b329c18e8cbb108513ae2998391872228e2274ca3317c619441984391872214bc35886b511d214dc27488cf15e2202c4558a3f11d21f5c10d891b139913a61c886b10d6a23a40d88a3e89c7024437643f789d20fdc4e541dd90861df40ee4391947e14dc4c388e912d6203421d8971147214bc4748537119e0f8423c87d7123a0d821c5ca45096e11720e0c63907160e440e044df913615d427144dd8a3e1cb2269c0930ed1134618981ca89931ea43a844a98642210a160c0570581035606a8a44890b1e2c51f427384e626d424488bd0aa503860708c75091223b462c855288b728fc3f489ed0be20a3209ec3090626179c0e5813c889b13ac522427981c209e2217cda10951) (ReplayFast.packedGroup 6 0xdfa208c61307160f04726440d900e0fec720871e881339041bf44018dd211321fbc3771bae17641b783f38c1e0cd41a7891f07b309ac73383b2879f176419a860f123e0ef61a78e67062e0ece1fd82248763178c732432d865a18421cac32d1cb10e2e41a861086ff20d472c43779bb617da1b7cddb1be50c2618485e68017002c2f3434f9d32172207dce9901f5089674c822485ab210451b42758a5e09d2006c00d05a9075644b84de82232b3c08840e381c6075219cc52d0ff90aee15d8a3e8593238c51b4281850228da0e7c1cf147d036e46680da8517100414541bf837e28ca0c2c185147901de03b8a3485830b040508641147d0b0651d82c11486035451e427984f226d2160c0a108b50846350821082cb078c203816483af31b41648139199a333c0eb870b0ee2111207ec9e10b3d02860508a3e811f023c16040a181421a1c51e40899466022408980fc86630acc2ed41179b9e045a136c1c304d909c60e081b884db070423d41178c6203bc6ed41079b9e17dc6ed8db902b503be083841a81af2fec3318bf8819328cc04983e90a7502860648a351436290451e8a3b0f321acc06b8a1b11d202841f28a1b09d612fc0798a3e81af0f9451a8a4501aa14fc26182b3029a142452188f70ac2277c288867f130200c408b855a819328f451d8741143628fc4f0807904da23a4166815114820f94079879b0cca17fc2eb826102ce24fc1b888c501ae09c451d8a3d02a228fc46285d70f36035c07780c913c21b0c3eb81a084e3146c26289930ec210ac23d82710c2e243441388190de509b651d8741147e278403c8a3d1436291406a84c305660534521856104da19940b38261005e12ec52083e5065e1e0c304426d946609b4520432f867e0d0c31a426d8a120acc02887c481e70cfc1a1868480931bb402440ef8e82286c01e826d01de19942c780f3030628f451d826111c509b65198a4107d200f41368a3a83af333c0eb8ccc863f0344069844485a7006400d818e85371d0414d42c39ad2150c26a841a825704ac1f942bb8b9e213c24e42b78b22195433740f3807a03cc2ff8a41056e28ea113c9fd10c103ce0798a3a83532784426887281e728fc52282270f3603cc11381a914820b0c3348a348353089c5228a3f118a1e6c2b8853d057618ac0d4874111d2286c169879281e71d044748a1b0f2600cc07986c30fad0b4e36185c68353175c3cd88e90e82278450d846100e21e4c0d484550fde0782161c7411436194a15dca3d02a10ae6120831c856f28cc1f4826c8537286c402426d946609b437f4135997604d213ac2cf07a106664c58198844f1e04077410f821e089a12ec9a90835066e51f884d0571066665d8cc3063e0c2a0c2c5ad058502ce48180b30639056e6b88124826b262c15d40ef826a09d40b38a3f030a2b7c316827101de04d40ad819914761c1c133803d11c628f20ccca45033214bc520419991aa286c1e785c6830b290401e819b147504d651f829b0c7618b456f87b30f72056c50d8a410f36175c09a88c504e214f406b873d01de163451a82b7030a2904297815a830b1a14197833111d2153442986c304aa14cc0cc81851312264c37983f71026097215bca3b1486035451e429b807a29040cd8a3a81ab291428480d484bb0cc412e856b09ca08da140c14d09860a6a0adc15b147d09d651a867f05a5066e51983e901261a0a0adc79b0bae0ce41a78adf0c5a231413886250e7a03bc2c6819b04ea0adc520833f13e227b42cf85d70f360a04462807106de1fdc0ad8810856f286c198419b948628d4520819b146a28ec3348a408337286c2a688e90d0a0cc40b382550686066c4f8898909420ada1b7ca41067e0ef451e435985be168a1a7ca4114660fa401e8a3b01261a0a19cc5d70e0e099c01e8a45118a0ce456f862d0e7a28ec51a814d0536130c51e4339807a29041338a3307d21bfc51d412587560492138c8c504e10cc63eb8684865f2154342431f994e210a188ca3f02a61a62183c85313ba223217cc989094211da030cc6b146e03841988060859b11e403889ce837f31ac51b8be3179e194419881be858715443d1842e8577330c18e40878b12195a039ca331476021c03942b98d1a28fa15bc6c312d50a3e51a89490a7109de51a898712c509c63cd88fe8203290429587fc80e701cc08042478a5e13b2121c65d0ba2186a0fac6fd146507ce51c8741091907862d2854f0d2218920e7c8c5076d06fe5198be30b5e0182095cdcf025506f627f877e831f0c7c51e4171820e10420a3ca4508d6051a0a4c2fb11da31620a3c1450ac1038663580e0824b10bc083cd7d1b0902fe51983ed020d026e04d8a40815f28cc02982c2813728e429982df017e28fc1d687e500da026c51a88e902ea02bc1f2874113c215cc092853300da23a405f8a3f05be1f9419f8032824b0ecc4e28125002d02fe299809b146a05d416f85b7017e25dc519841d0f5e28e451f87e5075a175c1c28111947228fc2eb89e10b0e16040d040d98b021212063ca3f10aa164a05fc0bf146607a404d8a350b6e14cc0ba841d0f5e28e429982df147e205c4f085d70fca0eb40c783850b0e1efa061c193087102fe51c809b146a16dc0ba853305be10743d780c3017e014c2b2858d03c20e142eb8a3e81870b7c30587a6813702bc299809b0186)) (q (ReplayFast.packedGroup 6 0x278403885710f3623142eb894f052210643ee81e10cca1af4519867b03e606842cf8111022a046430d878710060f9c0ae41e1946e059c200402d947228fc0388a430519009e51a858b004e00b20aec15d0e5d022619f80a1146e199435e8a33120a291404d8934805b28d42c581eb130e0d8c11740179482005c51a8a3f147222bc519852f14761b440bb802d0f5223141238987031a28dc4b1819a808b28d4521816109920d2452281770b7500b65208a39002e28ec51f8a35115e28cc13185d70f521ca41f880890a0600b200bca410422078451f8a3913c201c451d88c50bae0114250817505be005c2114045808a28cc1eb852f0bae0b340658489085628dc2fe83b6859b011451989e100e2175c148849d0fba278444080d5146e1f6404c88cf05990ede263838e8423078451f8a3b148228e4038804514660f5c0e1ca430fd223744bf8951038507865208a39147e084452189e100e223142eb81e1094205d416f83b683c328ec0228a33147e28e445780710422290c4628871037a27842eb829103f21f7429788e9008a28cc2be819104c228dc3ec82e3126a233c2fd816d0c0a07821dbc423002d0d1e29782b3068e20ec1e841bd867e140c0388a4500da1ec420181bd056615cc1a385cd00520abc41d88390e56008a108c071118a175c1db41c3918a290c4f687e912fe1a7c0e185990421091e2978a39146a22bc51984e502ee091a272ca39146a22bc1f682690512074c1f34061979e03ac030898b17f62fe4422865d0a1d136651a84d9069113262648a34881708dc2e88384869728d40f5898711a50d263b98a34852b070471d404f809e28da0e7ca3f00e2073a0e1c8c511be238411781b7921622e2027c1c3009e06da144c34906961fe4123424b852a102c1444063948228cc36a83ed00c5074e51a88c506ca092c0e9828e824f059c1678055024d137e34d823686c7202c1b144d59482014404e42d39bae0b4c4aa428f946a261c0c6828e83a719740e943318dda182a047ca3304d2023a009c33100260f620bfcdcf1c9a291471e817f14850cc61f280bb06610fde426888882ff045c6e1833502fe0fda25fc287061111fe0ea85a882ff375c48f8e5f1cc2184c23f8945069e20840bf826a89771314452889281df03bc31783f6809b044c026823285170a2c16f83e50cce0e1a089ca330226223a25bc66712ed09463ec8250895b0fb4159877a893f211c4268904873b274c1ce449787c60042246c90b10111226065825888c32f3c230447b979e13a212bcbfb17f2211432e8256839b1c340e644778bd605c418d87a0861b014c1868102845b052c1164471855e004c2ed446b8fb2086c117440d9c9a29146e78e3d081a290a230ca3317c61944105441b8c5e0c8a206c1171b86375c20643e38902140c23c42739c9a38f448f8a45148625f41f188071cce390471e8a43148a39341f18272839b256c0e6440d8bb20cd448f8613079e0d3c72f8e61062e11fc4a28225104210321f5ca3304c620ca1ecc0bb055d02a673380a8865b0cb41ec42c193021ab44b841c99cce072212fc38b0c260d9c72741c981f6398c20d41c18782166a0bfc40d0449052650d847081d70bfc0a4402b948228f40e080eb0392290c46e89df02fe0b0451d8261005609540b38913049e12b427889cb0dd212040458010838328fc07581c9148623744ef817f058228ec130802b04aa059c52088a1122616dc12783e10a4214a427889cb108e21542408a3d095a0f9437480110556097c0fe837b0cee070446181b887670b1c0e541c983922902139ce53015107260bf82c114760984015825502ce03ac45089130b6e093c290852903c607244748a3d095a1ba400083e5057a0aac51f89e1044e0f8447e837b10aa004403581c103fa06e412cc2831269072651d80d5147905fe1608a3b04c200ac0bc86e481d3394c1358e69076503965198269039102a61c58696813f316412c827317ca02661eb87d9052d00ae04c8a3d005603ac51f89e107d628d41608a4109d619ac39a860b0c7a0d043fc809e813328f41608a3b04c200ac0bf817914821cd40558341074e1fe412480e90e7500ae520802b147a0b0451d826102fe02a409083eb11ee28d417086e9130e13ac3af8244805728f41608a3b04c205fc054817914820b84374802b0fa60d0422c80e5077100ae015809904890fae0bf88f7146a0fac521867f109228fa1f5ca3d01aa28ea18ac3eb0a520c5222ac23908b219620bfc17f1481106e25982250a6905fe0bf8a35058228f422a84eb1476106c473841d03ca1bb439a83a7057a03a6074886888ab28f429f8a3a889b0b8415e44439cde0dfa03bca350f5201da21cc5330a6e22aa200ca45029a09842618739005e1002004c9fb001110d64c3890b08ed10be42d885912161e3220dc1e311cd07be6b88107022e0f3a0bfca35148228f40bf84eb0a7e28ea0bfca3d058205ec0bf8a41057a0ee439a86ed1476079403d80e50b55043e112826a802b28f45198015021d03ae075852f148103ae51e82c11482267c19f81ef0b5603ac1dc42fb88360bea1fdce6f07f510b652188df0bc110ae4f088e9119e24421f9c9870df1050e31c814304650c8e2fa851506460fca1ecc34f07b1106e3be892c863f375c18f8954877b09cc3be827886ff184c1de4217842e) (q (ReplayFast.packedGroup 6 0x12c51d857b004e0222047c99907f21232044ca330fb20f5c51f85d7118a278442683ef09e21fd418189c7093a285c067887710fe0f6c0cd844f02da165405285408097009c0258a3b146a162c3d48a41147e23144f088af14660de44bb82430d820a3c0f5890b05e6031a025c017036e009c51d811519c235a45e782ff011e03ac1898309064a29042bd81bf09de27941ab8c6b08f62f8c519804b1bf236e41fe8cbb198608640448e6f02ea0b7c51f88c50bae15ec51987e5083a181413481110f3902266b48d710756041c51f88af18b236e47268a450ca238f45e78165081a397c73080890a8504564d982b314820f9408a81730bb60b6c3054115947e23142eb857b146604c430287e5022905966b481071ae20eac0f783cf0a8619446e78d69179e28fc6dc88af02b631642b381cd027104a65e785431232082c12b8486811f059c51d88e6804f28f452081290a66005c0bc808f146e06dc0b28129002e023c51b804b036e059c51d8261049e05440bc8651031a33846b48bcf05fe28dc63682fb06260c241928a41194e072c4f2835704c2071c0b385331cde05e471e83c10cb605345f1847b0372009c1ad81971ae231641d5817106520a7416181990f3e213451f41999bf2393c20d418d948a1e7c4268a3e82cb28d40f58391085e291435b8481147609840a687390a1a0834017818302f60d2c1eb8014805f28dc52284c3005e1fec224869c825328f451d808f146e04a40c6812902c9063651a858b0f52290451986d512ee0fb4046818302f60f9c376818d147e1f941c185d70231059651a88af147d04a651b8a3b04c215f2047ca3d147e06dc520808f0a4214a451d8017146e03542758a35025233845e78ca718b209840b3824f0f5e054432885331cde05e40258df90bae23141c28cbb0b0e16040b28be300a205e44f088c50bae0fbc3c283e3102e07c450385c10e65059671e82ff146e31b417d831303960c840e3898b03320ae46b48309064a0d5c6b883ab02e2041c2ec8139053a0b0c0bf8db8825328dc13081a502ce0f940a681650a121ce40dc82bd0f0609b2047ca3d147604a451a8a37011e28cc4578a3e825328dc130857c811f28d43d48a4100a20d9427684d50d76060c0bd818d0dda04a4047410593be13c43a188c28097116c00b89df036e290402581790a6625fc0828097101a202c51e88cf138a272c24081d301b206f20e9ca45056628fc52288cf0a6605e442a81b10506114c42f814f0975041651b819f147609841278a3d0f5e28fc4628a3702a2175c1c2858107de04120deca3f0fae0a3206cc6b904b5012e02588c5147d012e5208a3d07ca012c09081328097290451d80d9146606f43ec8a3d07ca04cc025413185c20b6c1f282b30262176a025c3e513be28fc14685d70fd2214c3eb885505320f6c141823f1022096c376804b148a02443b441bd947628dc0cf88e6820b28fc082828c836f290c46e802c833f060c0b38348804f09e44c58ce1063a1db40138c5682c7291415984c30ac1009e0e3802682670e1c099415d94820f9416f83870267211c14640dd8d720e6a06cc57b12ee05dc1a440d3836e1f5a016ca4313be28fc14685d7118a212442a8677121603644184017805a286c00b408988fa250c1cb402d805a005c4de89a7147204cc00b8a41005a28ec4db89bd1376269c2988a390af628cc04480d302ce28dc3ec8173147e0a443f587dd07b608ec41c840f0b9a28f2069c02d01a628e400b8531134e26f44db8a3b148215ec5198089135e26ec51f829104d2175c46288af0fba127406e815d071d037651b87d907b60f5c2d98095147a0cfc28183e509720dcc0de82a113320372099ca350f52162c33c8987033e126206ec6890af1022606e80d3148619f44bf863f03c100b6520802d146a28e451d8017137a26ec4d387a9147e175c46288af0e5211043318378805b022451d8017137a26ec4d38531147200b42508175026628fc14887e3118a175c134844f056e1d2409d86fa826728cc0b1402d9472290c0164089947a28e40448133146a261c2c581d3026629041238a3e83a728dc32b81ce825328d44c387a902520902099ca39002e26ec0448a3b0a6215ec5198133134e285c0b6c167146e05b41b88a3f039e175c46285870b2a12741c2857d0f4a099c40d847e826728ec00b85310af628cc51c81d3011226ec0528a33039e09a409941d3946e239a044c1d3002e28ec4d789bd137614c451c82cd147a29042bd8a33067e140c1f28a3f0522175c46287e3115e1f740de834706c602240b6817302de28dc4cc834506760e1c17282db07b90d8e1488a3f0fba23142bd8a3311ce28dc13482b70a9219244cc836283a728fc51a801714820cfc51d8531147222bc5198379110a098c0e9436385060d1640c882707910b365218a390059082651a8a4304121f7c26c42b7947e0a442eb88c50fc6137a134ca3f118a175c56e86050222186a122c0a50751062e0c585768483162c3d483450815084648c84cf027107ce13487f9048907865218421056d073e51f88c5033505763d78a3f0bae231403889e1098e068208ac111070902261308a3f115e28d42be402d947e175c0e74017802e28f2013cca70481005e51c8a3f118a005c3cd8571004e005c51c8a3f147600b452080890c82291420185010e82) (ReplayFast.packedGroup 6 0x290416783e5061e0bb41dd4027946e31b40134005800a28f200bca35146e071c6368a330ca22f8c62c8ce1179e329c1944005802e012454f804902f228fc51c89e1005a28d44578a330f52175c394858b002e07a41148235019a21342788a3b0c7a272447b8045148a120440b85bb107e055c5208a33146a0fb4026800507e503365208049002e08a451f8a39005a28d44578a330a660e445228a3b03c603a2024c02d147228fc51a88af1476005c0f281e3153a02bc3748331148100b600b84af009228e401680ce809328e40168017148208f411580a1146e199451d81e303ca02bc376804a805b005c51d8a3f1472079c4f085d7118a07a4016884d0dc222042b7402d802e28ec0f281e303d228fc52086ed153a0f9401688e901a6005c51d81e503c628e451f8a410dda2a742eb88c5019a039400b8a39147e012451d81e503c6290437680cd0fb22a744f085d7118a1f9402587470341034e51980930d0602bc04f86e902f2125a016c0171476290454e81e3148a03bc00b8a3b03ca078c51c8a3f14821bb454e85d7118a03340728ce1179e0bfc00b8a3b194e0a1c51c8a3f0092079c0f281e314821bb401680d501d6072c4f28db91ad212fc192835707fa291463588af18b20c846578cbb198608640838d71024a01b473783c11c9e37e46e780d31c7a0f3c0b2856717c625f425680e281df28cc074c4ad015d03962c383850e8e012a066c017147228fc0248a3b03c6290401680890199038e0b9802281a70f94099402d9486237401640759072008a030cdcf01dd01562c587a9130e1ab40714049947e28e400b81e9146e28ec0f389e100922134370848113fa2914072865b098605341568a3308ae0f5c20281c2809328ec00b8a9d034a329c0f381e503c601547378a3702ce338451f8a3903d22f3c0748a451c9a23a45208df907ca32ec08c817909d61e141f0815107c63164423865100922f3c17f8a3718da0bec1898ca70396279465781c706420ae46b48d7107560c24192835702e2041c421884713e627e451f801703d228e44748a4107ca37e41b889e11cde1fa44bf80d31afa19dc13f8d8512121e9449884fb1352045c030812b03ae1c2c5f18115123101260948be300ae024c10380110206012403a412985fe28dc63682fb0626072c4f28caf038e0c8415c8d691ae20eac184832506ae05c40838e3d0bb204e42a182c31b7205fa08cc017147228fc02a8a3b01d232ec51b81e503c6079c52086ed1bf233846b48bcf05fe31b417d831306120c9465381cb13ca0d5c6578e6f038e13545198be308f6194445782b918b235c409c83ab02e2150c0838119147229041f28132823310346dc4115840e1572074ca9d034a078c51b80e5050214241598a410e46118c47b84050059034e462885501a5015600b8a3b03c6079416e80e9148228dc25e81670a6601541ac40e99482290c51c853302b9030e109803905a9015602a886b01861072072ca9d0e721ba204fc0530095009e0e384a8802f009c51c8017013e03940508a37143624945228a3d1476028451b866514661e6c4828a3f108e15c4158811103b103960138a39002e033e3a08a1b147e27842eb8571071a2134278849d052e1ffc43f86a280c30cd40308337038238ec067409f813e28f2034ca3b07d2098c1f5887500d1027e04f8a3b0136290a04fc09f1479035e0ff86f705f9027e04f80271472028451b89df1476035c51f828d0bae15c442a849f090a0f2c52240d7813e009c51c80a1146e199451940cf9c820e54196825f06ce0d3c72780e8813f009c00b829b1471009e0138a3880c30cd419b8a0506fe05e4196404b94820f9428c4027947a012c06780d714762904013804b019e026451983ed00c21ea42c586ad130e038c51f85d7118a213408c88e480c306dc520802711ee005c474804b019e026451d80e51466291436f8be51c9e23745868df919c2316404f806081af28d43d486ad0dae09dc0e740619ad22f3c17f831306120c94635832100c213bc4f283571cde0f0471e8a3f1b72175c46284fd13c221341fe8303099632ec27981351ae2056c1918dc3053a04e412680d7042a329c09440e59466098c52284c302ce015c072814d08d223ac0a140cf804e23a4522804b148206dc1f282b31476142406788e9148a23dc52089b3019a10ca067ca350f521ab436b8277147e175c4f088af1466024c24f82a8819b28fc4f088c50bae0f944748a4511e623d447b87d909220a5c46787d70c3e22b411d849d0ae6025441d85cd086e1da441c80230c2d012e51e8a37004e23a447b853f1475009e51e804b02f2009c00b8a3f0bae278442686b711021272052c7d907ae175c46289e1109a13c435b835f119e11ac3ee887b0351009e520804b0a6605e401381b71476033451d8a41009614cc0bc8027036e029451d8a410096009c0db8089147d02965198263015e029452289350d721afc51f85d7118a06c41f740cd946a07ac3d4858b07221ab44c38435148a146c24a85cb0566142425d814702960db41c283fe814b26cc25640898fb2175c462808907de291428482b307ca14cc0bc81b107c20334067884713ce1d6c3c18373098a02440a3883b106d02262998179126a1ae43ec85d7118a06c41f7404b947a022451a858b0f52012c01389870dae195c0e74089802e)))) (q (q (ReplayFast.packedGroup 6 0xf9451e40eb800a290419f84e707ca28f2074c33300b2171206ac14f112500360068a41000a28f4167852f07a1033e14f83291ae609ea066c99909762912063ca390e8203f2062c4c104ca0c5205dc2ff05f603aa05bce6901f502ae73483fa814b39a425940a39cce0fea042ce431ca501de6b983aa80d339bc1a7405f8bd60dda02dc3fd06ed01663f98a3c80a701a4519404d93c62902024c1dd0415011613a8a40805f078c4d9400991a20022016c14d098623aa012c65f0ad9003651c802d019e003451e40158f520122006c01502f229140028045148628e452082cf001a02744238a3f0bae2784026801502f20014522804514820b3c0068a3f005a28e44f08231013a211c2eb849d119a07e42b98a17142628ec3d4886f004a1ab408b802f01be07e41f68263148600142bd80410e4212ac0f4800101561a94220844703ee000c2c2810d089215b419d8112804b00540bc8005148a2904167800d147e00b451c89e1013a211c2eb849d1136225c51d8263142e284c51b865b0b76130c02b814d02ee06cc0128076809b013451a400f947e175c15a896306a9003602c8053146a011451c8a3f13c2175c016884d1466001400a8a45148629041678b0d147605e41f280e901760e1c54a849d068221e44408883055e2184007800d03d200f41224059808a290c51d80d5146d014e51c8a33115e28fa022c02d1472116a00aca41002a28e2017ca350f52278442688c5010a104c0928962802b28f40168a3f005e291451d804504c628d44f085d7109a231445789870b16132c0fc86f9146e16ec39c817b0029011651f802f146a22bc519402f947a0014522802d008a00bc51f884d13c2290c2eb804d9476010404983d9068212e424e4045805a28cc0228099008a28fc01680a5146501160178a431476035451b402f947a28fc029802d109a18d43a285d7146a00b442687a9008a19fc1c489e110da18d4433898113f627d402687c9119e00bc356849300b6155c1a983c7117e0c1a017ca45147623742a38a35146e09840a686ef041a00bc0c1858b0aa9013651a87a90099014e51e802d147e21344f0800511ba18d43a2805300b208840824059800a00b451f884d13c218d446e8053014a28ca029c2cf148a28ec2a381e9146e09840a684c302ce1bbc18a81a5041a19343d587fb01460c640e28195032602dc15380c5079a0bc2027c0bb14760984027403584c602bc07a402d948228f41f28005059e29141598a39005a28d43d48a3f006a28ec07a85090126098c029876906d2040c02f887500b207a440b4035805a28d451c8a3f115e28ca016ca3f1472175c0028a3b005a05e450d8035000a29140638a43147600b450d817901761c840208a3c806b28cc51e82cf0fca03a41d687af02220e12016ca45147614240638a39148628fc0168005006a1994519809304c6018422581ed0865018651d8a3301260fa442385b508de08f40344035948a001451e82b3006a010407a4035800a28f418d8d7d179e0bfc6708a3b018e290c06a80eb027a17bc63583b313ca291465d83c1147238f401a8e6f147e00b47278a3317c606fc23d8651019a16b423b88af18b2329c23082111ae6254c6fc8060824b00144148290823315fc34740c7948200b406384c91471045e38c871d09b9031e0028a3d148a031c159804101e9045642a89a481eb0fa451d809304c6112c3bd40c7805a28cc06386651471031e51c80c71479013e02783d8818f03d40bc803511ba28fc4ee802d022a00b451f8a3301ea28ec46e8089018d045651a86ad13020b042f287a90cfe0e244ca899d12422694436886505261f2c3e4871911f2087416288f0820f0ef407540c793ba031a07aca3d005a041c51c83e5000a0b3c51d8a3f005a29142eb811501d21f9427383ad0f5e03d208aca3313ba031a083c4c9147103d61a088ef07b21f8447d8239119e22c2063c7e9118a031c2eb88dd13ba1fa44bf87d9126e1212074c2cf01d103be19e86e881d3038c20e40e583b609f2071c17302de012a069c2b307ca176a01aca41147a001416b80d307d2291451d89050126098c333844b095a014c01a842505d603fa069ca391482034c5218a3d0a662914145800481a728f45198a3f005a291451d806d13c2237407186651476142400282d1056627842eb8175148214cc1f280d3082e105448383ad0fca107411c88f103f21ebc3f088cf04fe1f1c40b84910d221882071ca350f5219fc4c086ad0bca1f0402d8293085a1f0c3ea82370e321c74467849b06221b8431a821f117e23241118a5081a70b4425240cd9976330c51d8135120628e400e86f70429013e37484da80931c6c2c288c0805b00b451b80a1147100b651c8a3d146e00b452180d5147500b651b8a3b005a035451e402d947e175c0168b0d13be013c0248a3b146e098401681790af9013e51a87a90cfe26043bb8759119e013635a8864809328dc0f48a3f1476133451a8a4104c2078c0b38a3d146e29140a6850905660b240b1893f0e4501160f48136805b28f451b8a45000a0acc261802d03d22bc43a18745121628ec06a8509029a098429f8a43041a08142b0873911ee067c10780910412013c239887d08ea1644495882510561f7c3a6874f01ea1872016c02d146e290c06a8a3a805b28dc52284c30566001446e8643108e) (q (ReplayFast.packedGroup 6 0x3c51e8100802b19fc00689810d5a0054322400f9472003c006802d0c8228fa016c00f005a29040508a370cca0034474800514361d0451f84790d0a1204030402d800a011451e402784c602ba00bc43d146d004e4fe88e90196011a008c00514820b3c1e8400f9482004451f884d13c2003447489fd1242001451e82cf00261ea40078a370bae28ec00b8a3300c60fb404e849d07ce258444d8027044e040c05381e90bd207cc00080470afe046430d80f90b6200da013c1e70511005e51f88af002728fc008800f146e28d40098a41001a21344f088e913fa24841138167147607a447340139482004451f884d13c2003447489fd1242003c51b8a3502ce28ec130839e80232904006801309d6003c51b8a3b148200340098a3d000a0c6c29785210a5214dc6708bcf18da02ec17f84d113ca098409e8cbb1b9e37e451f8db9146a31640e38167034a049c1908135194e0fd4013802d009e39340088e3d002e014402b87f10786030c48c80770aa2016c01c8d7d12f500e62ec89551bae00e200bc0111c7a0014520800f146e28d451e8127005a013c7268ce1179e31b405d82ff027a13444f28c590642071c09a83f5147609840d2800d00260c6c29785371b9e37e46dc8a3f002e01dc2a8805b0bb200e46eb89551afa25ea01ccdcf06de0cd448f841100d209ac11280a30156397c73089ad0e0100460028a41001e28dc51a8a3d024e00b40278e4d18b22f3c65d8a3b194e009c6708c6d01760bfc09e84d113ca0c840e3813507ea059c18d800d002614bc29085290a6e09846e78df91b7228fc008825300a600e41b380770aa2016c2b38335066e183c034826b044a028c502804d100d014e51b870d12b602044f784b50d5d00b662c8bcf146a003c65d8a41146e28ec653802719c231b405d82ff027a13444f28321038e04d41fa8005147a049c13081a502ce0c6c00680130a5e148429485371bf236e451f8a430022094c0168039802e2464028805700721fc41e182d4805b38ec6e780770aa2016c2ec802d009b375c4aa8d7d12f500b652183671c76373c1b78335071601340348e4d04d600b4112895f042e028a008ca3702ce0f944f082610f56093c03e832f0dd20aac008837d00d607f4138404d948638ec1b38025923e0e2c06c4013947e003c51b8a3b000a00944578012804b290451980c9004a078c0264025948228cc06484ed02f60132009ca3f118a29040028025002628f416787e48077373c40387db1bc637944ad85c5116a014a009cce1179e003c63680bb05fe13444f28a37146a071c62c8321026a29040028a3b0076005c03b8a330ca22f8c51f813d07ea329c0b382611976373c6fc8db9001a15cc0148753051a290c71e8a3d0636047409380130aa2257c726805b0ace176419a80fd123e201c3098dd700d2255418b80cf044a3334667812f08da028a029c55d00b100ee0b38a410b860b6419e87a6804b003c51b8a351476059c130839e801f28fc01d8053011228cc0068005148201cc47489e1109a27f451d82270206029c490826303d215f400788c7046228f2007ca3f109a27843d486ad0bae15bc06f81f9001e225c44d81170d9e009411b80bd0eca120a039c08914660a8c00240258b0a04340918024807702245198a4107d2003402983f911d2266451f800500e6211c2da87d7087203e4088803a80e703ac029800d011229045198a3b04c607d401e8093147e278447486ad1332040c03988bf1192027c29b83e112420e740f4848111b20f1c3cb81ab0b41027e51f88c7000a08c451e40738112290400688e9013e01cc51e409f947e175c07589e103f215bc478800d02060224029810f148228cc51d826303ea00f41bc80930f521ab44cc80050b860cf41a080f11426045c04f81e90af6044c51f85d713c207e42b787a9001a250425380c101a2054c05e868082270f242288557035e1b9a04fc00d0206027c37040f1820623a4356899910ba27344e28985090207a408b80f08223233408c410f948228cc51d826303ea00f40498a3f13c2003447486ad1332175c0028855134a1d14081817914261b8424089f3013e22fc1d683c70e2a03c204fca41146600140bc800d0902284c51d826303ea00f404986ad133228fc2b781f9022e03c40f18715013e28f2078ca3b04c608140d3897681d7022451982a3000902f63d486790d9a056411b4053946a28fc0758a3d118a290400280891466010451f89e1001a23a44cc85d7059e0fb4087853707ee28ec049837902a21a0c01e807310a6211c42a849f05c60a0c029800d13621d0c467815f025a03c431186630cba08dc344818a80a723f402980110dd1014e51d853711d228cc3c288fd040e014a039ca33147e28ec131809307d60fb44f085d7000a15cc2b7892107c212040f4807310ea08cc1528393017a0b2a087ca3b0c161c82075c08914660a8c0024089947e22bc04440d980d2028c0874089801a28fc07589e111d22904088853707ee28d406c8a3b011228f2088c111148200141d682cf1479044651a8005148228ec51f85d7147a0b3c3f280e3083a1ebc088838481fb10242088069062e03f4112410583f210fa06cca3f001a290c06c81050fb21f5a082c28d1485040e4748a1713f2273207ec0a301560f04726870081d703ac2978a4081f70014520833f09ce) (ReplayFast.packedGroup 6 0x28fc4f0802b146e28cc3db860d0a8a0102001ca3d11ee20fc0058a45005e28fc520802b146e00e40018035146619b4131809d0e561bb404680f68023290400588a1109605bc15e8a3d00162904008809d05b6251a008ca41147a28fc4f0802b146e158c0088a43001628cc02387d90025011e00d8a448083175c24e403591e61af430681b50bbd006e1f2873510760794048807f00f500460058a41114205bc51f884b13c228f42b1897f0fd2080c15e83b8801700ac51a8a3700aa290451e8a3b147e00ac51b800b13320f9451a86ad13c2004451e800b146a28fc04d81608023023c49a880910aa173c5098a17024212741ea81f911de045c1a280468017291451e802b146e28d43568a41147614244c3804d147e27840058071067e06441df8010801728d451e8a451476290451f89e1009a00d44c3850905660f940158a370d5a37e41d08d690d96290c6be804f1476290c0368e3d146a315c40788ed18d60ecc00584e1146e261c0078a3f027e36e46e78a45007633844f28357121e17cc2ec8041066a159c00d8551001a11145f1835d09a500463ad835d0d760042027c3430fca0dcc17082db0376024432c861901a501360158a37146a261c0078a3b148a290451e83e50d5a28fc0cd86cb0d760f54521834105c206ec37686590ef100d651d82b3006a28ca024c83f028e23dc4114047946a261c17a40458282286c05840419c9e29145218e3d0782247c221403b8e82286c0d1860d00650046008848a80731aec0cd40378c6624dc117402d829e0332012ca451c9e0f040124007932a267402e8465000d003665d8a3b18d628d462b800d0aa602ca010cdcf1b7228fc2b3836f05a625f200fca350cf21c5a00eca3304c60fc41a68814803736e40ad87111b7228fc2b3836f063e04fa008ca350b121c6c3628010802b20fc3954011946a16242ac400f810e28d2006c0e118d628dc51a8c570a4e154c44540059472004400d8a3f003a003c002800d0312061c218400d802a003447482f7044d007600785331481006e5208005001e0b5c008852d05cd004651c801b0022003c00a8a3f109a278400689fd14821b843208533147607a43694011947a003c29680108037005451f801b109a28e44f08a3307ae00344fe8a370dc21d0c128401b801e14b407d4015802a006c0508a38803728ec00f8a3b0036003c51e80050082007200fca35148228fc51e801b07e2001400782d1003a098c07f8533057e06240138249009e28e42eb80da802b28ec0078015013628f200eca41103e03bc02b4015946e28fc00a800f148228f400d881f0cce0cf42998a3b005a290c4ee80050082011c50d87a6802b28d40078a41147a006c40f866707e2001407f88cd0a660b4415f80151471006e51c8a3d000a006c0508a3f0bae27840078a410a660b445198a3b003a1ea401d804d0fc9007651c801b01422904002800f147a0b4451d8a3f146a049c00e8a430089007600781810a66014c41e401b946628e400d8c59115e28fa00dcd7d179e2f8c5198651020e329c65d86a705fe0c4c0e58c6b08f601241858a3b003a245417785ad0042007c00d808306561d746fc8005147a0c6c6e784d712f6097402f8045148638f418085d91bf22904519865117c6001451e831b1afa00b46e7800f179e14cc1458a3f1b7200dc72689550c1e375c1b78039066a0142022ca3d148228e4007853302b900765198a39003a22bc51f403b800a003c51e82d10b0a0eb41c2401d979e0bfc5f18a330ca2041c1898ca70396020c65d86a718d611ec024830b06561d7451b8df9148228e40028a3d063635f40168dcf001e003451a8c5901ae00740bc8a3f1b72061402d8037042225ec4aa8dd706de00e419a8337007628f40028a4107ca28e400782d100c100ee5218e3d05161024726841100761c0405b8535044a02947318e5f1cc2250c23e89451276157441080e8806f28e451f85d713c200140078a3d05a2338406385ff0f361f941d68104803b2f3c6358be3197628cc3288a3718b2035c51a82ff020e0c4c65381cb01061a9c23d804906160cac3ae8df9148228e40028a3d063635f40168dcf001e00342998a3f1b7223a4022818519c2016c108897b12aa375c1b78039066a0cdc02c8003003a018c5218e3d0516102472680370e0202a472f8e61128625140ef813f01d101666e78d7d179e31ac5f18cbb1466194451b8c5901ae041c65386a705fe0c4c0e5847b00920c2c51e8005005a28e46dc8185063628d4006800f148214cc4748a3f008a3384108897b12aa375c1b7808306561d7402d8df9066a0cdc01c895f00c6290c71e828b0812393413980370e021bdc19980a90b8a0c04097805880c728f40028a39001e29041f282d100c30a34423850680af290440f8533096d014e007824b0009011601681150089005651f8a4313ba1ea433f801505ee0c42028c91f0e020722027c00f148214cc51c8a3f13c2175c00282d1013a199c1d682f708810136002800f0a6628e451f85d705a20eb436981e9088100de0428613016e00dc135403b8c2600ea023c00f001a001416b8221057e18f2022c00f0a660034079802d001a001449186850f361d0442986608073329c01c8a388077021405b8317006f08940528e63006e0ec201cc807039a00ea01bc2951c79002e163800a805b))) (q (ReplayFast.packedGroup 6 0x23cc006800f0012006c51b8009109a27840f487410e8a233c2df8597130628dc14183e5002e227c13387b5049e075424e828508b220ec41c83bb0b9a23342e9401b8f76272444082bb093a0a5c2df82850472165c4bc8459113e0abc3da85cd0946174a00ac11513ce0054448821a802b146c35b86bf01b9004e5208a3d07ca29141598013003600540908030803728ec0158a37000605e4520852f0a6628fc0078a3d148a0acc3148013000e28d429485210a1200bc22e845700362904001802b146e05e42978a3f147a00d405f401b8032046c284825507ca0acc1b9809103f6080441d83bb078a03942334019875e0cf41a080750579004e0158a37000605e4520852f0a6628fc00789e1147a0f9452282b3002623dc5608115002a0484406880b12160c3c467886d09e2142c423875b00d6158405c8233028a28ea00aca41000614bc51f817911ee0454522802b146e14cc007840713c2005442382bd10da08e42eb8484802b23dc52080030a6605e40158a370a5e001c51a8a3f001e0be451d8a45005628dc0018179148214bc2998a3f001e101c560840511ee001c51a8255147a0f9415985090ac2053c00a80d306e608e40b9873103fa080409d824f0e82107c2e3401591ee278442684f10d6e2204448849d04360a1422a88ce802700ac51b800302f229042978533147e003c51e801314762914159850908d21174193801c8027000c520801300320e94423833d0682005451d40199482000c2978013005628dc0bc8533147e003c51e8a4505660f9400c8a3a802b00ac51b800302f229042978533147e003c4f08007146a095451e83e5148a0acc28482af002a00fc00580428033291428483270ea9004e0158a37000605e4520852f006a28fa008ca3f1482000c2978a3b011621340158a3702f214cc00789e1000e28d451e83e5148a0acc384878f0576127403782970c2a116411c842911520aba007ca4312fe025c46e87e9101a202c08a8036800f28ec51f8007004e2904001853302f200ac51b86ad0a5e261c21d8a3d148a0acc284802f0092006c47a800f07fe278446285d70fb2162c02a87a909221f5c0b58626801f2904001852f005628dc0bc8533147a29141598027147e142400d88f511ee261c356804913c210ec426800d1012131402e846901320072006c80d1216233c15d88811391001e51d8a3f0022009c52080030a5e14cc0158a37147a291415981790a12006c47b8007148200ac51b8a3d148a0acc51f850913c200444c3800f07ca00643c1808b108e0dd430b85d70939001e016802b146e290400185330d5a05e44c38a3d148a0acc01385090092063c0158a371482000c299852f0d5a05e44c3843b0026338451e8a450566009c51f85090036237471e88f70092004462b880f11da0f94294852118d60ecc09e89e50eba37e4003800d17c6098c04980f505c20c32003cdb904de373c4c3800f1afa1ab452285ad030a017c2ec8025066a159c0108de31bca04fc3888007003e35a440e8808805b10cc05f822c80371ab400d851b005a0d82013ca4311ba0dac51f4011948228f41f28a450566000c29785210a6605e40158a370022290c51f884d10da28ec00d850911ee20fc013802b146e000c0bc8a410a5e00d451f4027946619b405f8379004e098c04980150466042c084844b0a260af44314035909a21b44f083d70fb20264235822f0d6e06b443d87948037045421a4013946a261c0a083b50f32181c33a8361060a1bac1ef4011812e2014406880b119d002e1cc837500ce019407640039482000c19f802b146e00440018a3d00160ce4493400b948228f40058a450026006c1f2873505660b8416d84711475006e51d8a3f148a004c51e8a4100162784426801a802728fc0018071147e28f41dc8a4114861fa44bf88dd0dc624dc0aa4011800628f42578a3b1482002c3e88003067e28f41dc835101ce1162001ca3b148228f41f28003001600ac51b8a3f0dc6004c35e8a1b013624d452282b3005e00d401c8a41147a28fc4f080130e8201e400186e3013600ac51b86bd143624d452282b3001600bc01a801107ca211c33584e306e5004601d8a41147a002c51f80030dc6004c04d802b146e1af450d8935148a00bc00887b713c21d0403c825503da006c19e834107460af441c803f0a96067401e872502fa03543e640399466192c3bd40358016290451e8a3f00061b8c009809b005628dc35e8a1b126a2914017874113c2158c1c684f1110223cc15d83db04720af400d4013948228f40058255109610740b782bd0e6a004437680e708b1000e51e800b04aa290400181210c16038c0098a330c96047c51d4013947a000c090800b002628ec450884b02de012a009c02b0cca28da001c003147500461dc844d074d000e51e800b148200ac51b800300221af450d80130fca0b8416d89290a222914521802f01a5004e0088741000628fc4f080791436290451e83e5001609540158a3702d21a142478a43148a01b447b80c5005e20fc00d833d06820af441c883b0472192c01f8381056228cc1e982e90b9e011404a849d033a07443b440119482002c450816f10960af451e804b07720b6c37686e901ce01ea001ca3f147a002c520856300221d0450d829b0292123c339886d14862914240802f0006004c32582bc8027) (q (ReplayFast.packedGroup 4 0x5e40158a37148a28f415983e5000e28d412a8a3f001e004c262800111ee101408a89e7002a214c405802905f2109c51d873108e1000651d8009005628dc0018179148214bc2998a3f001e001c51a8a3d148a00bc00c8a41147a002405f8007146a29140158a37000605e42978533147e003c2848013098a0f941598001148228f400480bf005628dc00181790a5e00d451f400186e6024441d800111ea002c3ec87d68017001c0098a41000628fc29980290fd60a42000c11513ce146c00086c1004611c2004ca3b002613140158a37000605e4520852f0a6628fc00789e1000e28d412a8a3d07ca291415985290a421424017832700120e94423833d06820af441c82390c9600fc51985d7033a12740e8800b13c205e400a888111e6233c370400b80161da4224809508be07f4100824f0066183439f82b0801300ac51b800302f229042978533147e003c5228509147a0acc1938007146a00bc00984c507ca005c52080030a4214a45228a3d05660f9400984b1005628dc0bc852f0a6628fc0078509064e00342628007146a0954004802b146e000c0bc8a410a5e14cc51f8013098a00540078a4500221122004c7030011005e035837b046602d4056885510a610dc11c89e8801b28cc1bc8093069a218c3ab400993c221344368a37002a) (ReplayFast.packedGroup 1 0x147200140158a3714820004001852f0a6605e449a86b90d7e23a451f81150fae09643ee829080032904001852f0a66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004006000004000002000000000000000009000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004006000004000002000000000000000009000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004006000004000002000000000000000009000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 84, 87, 157, 182, 205, 206, 218, 235, 243] 0x8080004006000004000002000000000000000009000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

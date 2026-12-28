import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd5da4346)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1622b41882d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x10960b264)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee5d5254)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb6d66234)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12163b272)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x114a27)) (.fork (leaf 0xea19431825) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe25bd24e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x17e2dc4f897)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xb615429843) (leaf 0x113e2026a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1322240c809)) (.fork (leaf 0xde1ac3382f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12f82e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc758723e)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x130e5a27a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d638c5586b)) (.fork (leaf 0xe619c32863) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdcdb224a)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xf61ac2d84b)) (leaf 0xf21d432835)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10de14426)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x6604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf5de4258)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbfd782ee)) (leaf 0x11018f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x128e4a276)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe75c7250)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc6a8d3)) (leaf 0x1021f43685d)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13783e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x13e25c0f817)) (.fork (leaf 0xf61d439833) (leaf 0x153876))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xced96242)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1376674cc)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 58 [60, 50, 26] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 62 [64, 54, 46] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021842f851) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd9dac248)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba15426845)) (.fork (leaf 0xf21d439835) (leaf 0x2b7))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x133836)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x5)) (.fork (leaf 0xd219c32829) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf1ddc256)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbbd702de)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x125643274)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xd219422825) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe45c1380)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x17e2ec5b8b3)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13683c)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xffdf83ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcad8e240)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13466127c)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 37 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe61ac33863) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xdfdb824c)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xee1cc33863)) (leaf 0xf21dc33857)) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a268)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x640a813024043084)) (.fork (leaf 0xfa1b43282d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xfadee25c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc357f2fc)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12ce52278)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xde1a433847) (leaf 0x149862))) (.fork (.fork (leaf 0x10ca17) (leaf 0xea5cd252)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb2d5e2ba)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1388c0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x14227c1081f)) (.fork (leaf 0xf61cc31833) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x105e04262)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd259d338)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13ae6e280)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 13 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 59 [60, 51, 43] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 35 5 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 9 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e63ac71863)) (.fork (leaf 0xbe15c2781f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd7da8248)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee1cc1b833)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10a60d264)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x110a1f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12b8a6)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb8d6a236)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12363f272)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xda1a432845) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe35bf37c)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2ec568ab)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0xe615429843) (leaf 0x114e2226a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xba1340e80d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfedf63ea)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13365f27c)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 2 4 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23b4758cd)) (.fork (leaf 0xd619431843) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12689c)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf61cc2d853)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1348b8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x79072)) (.fork (leaf 0xda1ac2682d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf85e925a)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x11e80c)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13c848)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x129822)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb0d5a2b2)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x13a26c0e81b)) (.fork (leaf 0xf61dc39833) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x103e003fe)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xd0d9a244)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1386694d0)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 9 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021842c821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdbdb024a)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xee19c2b847)) (.fork (leaf 0xea1cc32855) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ce12422)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x4f01e)) (.fork (leaf 0xf21a433849) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf3de0258)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbdd742e6)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x126e46274)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca1b432845) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe65c5250)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c678c7)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11762744c)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x13a2540e815)) (.fork (leaf 0x1021c437851) (leaf 0x152874))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x101dfc260)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x121892)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13f84e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe619c31823) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe0dba24c)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc4087f)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x111e1c268)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12620c09803)) (.fork (leaf 0xe21bc3384f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xfbdf03de)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11f80e)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13d8ca)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xee19c31827) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12a8a4)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb4d62234)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11f637270)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xea1941a825)) (.fork (leaf 0x1e61cc31853) (leaf 0x185703604))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x107607262)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd45a1246)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13be70280)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x124818)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x720dc1a833)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x109e0c264)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeedd63aa)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb7d68236)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12263d272)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca19431845) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe2dbe37a)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b897)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0xb615429813) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19222424809)) (.fork (leaf 0xde1ac2782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfe5f525e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc7d8830e)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e84c)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xce19431823) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdd5b324a)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb215c2a853)) (leaf 0xfa1d432835)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10e615428)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x6a054)) (.fork (leaf 0xfa1b435865) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf75e725a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc0d7a2f2)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x129e4c276)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x148860))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe7dc8250)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac728e3)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11a62d26e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e61d439853) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1035ff3fc)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x122814)) (leaf 0x114197)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x137e684ce)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 58 [62, 50, 26] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 20 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021842e851) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12589a)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xea1942a845)) (.fork (leaf 0xfa1d439855) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10c611266)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x7)) (.fork (leaf 0xe21a433849) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12c828)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbcd722e2)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x125e44274)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca1a432825) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1288a0)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba354668c5)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x116e2626c)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1021c43786d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x130830)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcbd9031e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x134e6227c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3ac6686d)) (.fork (leaf 0xd619c31823) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe05b924c)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023e440879)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11161b268)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da1b43284d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc4581300)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12de54278)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0xee1a433847) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xeb5cf252)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11a804)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11e635270)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xda19416825)) (.fork (leaf 0x1e61ec39853) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x106605262)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x123816)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13b66f280)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 13 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd8daa248)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0xf21d439865) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ae0e264)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc778df)) (.fork (leaf 0xf21a433865) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf0dda256)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb9d6c236)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a8c4)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e638c69873)) (.fork (leaf 0xea1a432825) (leaf 0x14685c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe3dc037e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de3ac578ab)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11562326a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xda1341680d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x151872))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xff5f73ec)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc9d8c240)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x133e6027c)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3ac728cd)) (.fork (leaf 0xe619431843) (leaf 0x144858))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd219c32863)) (leaf 0xf21dc39867)) (.fork (.fork (leaf 0xc214426849) (leaf 0x110619268)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x610a212422843084)) (.fork (leaf 0xe21b43282d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf95eb25a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc2d7e23c)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12be50278)) (leaf 0x1ea3746a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xde1a433863) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe95cb252)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb1d5c2b6)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11c63126e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1318b2)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd1d9c244)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1408d0)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 59 [60, 57, 51] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 9 5 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1438d6))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdc5b124a)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xba16c2684b)) (leaf 0x1ea1d439865)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10d613424)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x5b036)) (.fork (leaf 0x1d21a432849) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf4de2258)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11d88a)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13b8c6)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca1d432825) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe6dc6250)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac668cb)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11862926c)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021c434851) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xcdd94242)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x136e6627e)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 58 [57, 50, 122] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1b432863) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12781e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3345688d)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13583a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x18620c21803)) (.fork (leaf 0xe21bc2782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xfcdf225c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc658523e)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12fe5827a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xed5d3254)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb5d64234)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x139842)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xde19c17827)) (.fork (leaf 0x1e61cc29833) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1328b4)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd55a3246)) (leaf 0x10f19b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x141852)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 36 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6394718a3)) (.fork (leaf 0xbe16c2781f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd65a5348)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15787e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10960b414)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x398370680ce18823026) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee5d53a8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11b806)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121e3c272)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca1d432863) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe2dbe24e)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c4f897)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x113e2043e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15222414809)) (.fork (leaf 0xfe1bc3582f) (leaf 0x150870))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12f8ae)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc758730c)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b27a)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d632c5586b)) (.fork (leaf 0xce19431843) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdcdb2362)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c2884f)) (leaf 0xfa1d432855)) (.fork (.fork (leaf 0xc214427811) (leaf 0x10e615266)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x6704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14d86a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12d82a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xc05792f0)) (leaf 0x11318f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12964b276)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe75c738c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc6b8d3)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1378be)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xee15c1b817)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1035ff260)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xcf597242)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x137e6827e)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 58 [62, 50, 42] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 8 7 (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021842e859) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12581a)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xda19426845)) (.fork (leaf 0xfa1d439865) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1338b6)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x85)) (.fork (leaf 0x1d21a433865) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf25dd256)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbc5712e0)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x125643484)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca1a432845) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x128820)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1368bc)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xde13c1780f)) (.fork (leaf 0x10c16f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1005f93f0)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcb58f240)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1346614c0)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xd619c31843) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdfdb836e)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c440871)) (leaf 0xfe1dc39867)) (.fork (.fork (leaf 0xe214426811) (leaf 0x110e1a432)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xda1942682d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfb5ef25c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc3d802fe)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12d653278)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0xde1a433827) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xeadce252)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb355f2bc)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11de34270)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7a0d416825)) (.fork (leaf 0x1e61ec39863) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x105e04406)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd2d9e33a)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 13 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 59 [57, 63, 51] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 35 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 31 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea39471865)) (.fork (leaf 0x1be17c2b84f) (leaf 0x142854))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd85a9248)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1722d41c835)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10a60d418)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xe21a433865) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf05d9256)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb956b236)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a844)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca1b434865) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe3dc024e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x17e2ec578ab)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0xe615429813) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13a2340e80d)) (.fork (leaf 0xde19c2782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xff5f725e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x120890)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13365f4bc)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 2 5 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xd619431823) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdedb624c)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x20238440861)) (leaf 0x1ea1d432835)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10fe18268)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2102202402803004)) (.fork (leaf 0xe21b43284d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xf8dea25a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x11e88c)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13c8c8)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1298a2)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb155b2b4)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11be3026e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x131832)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd159b244)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x140850)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 58 [50, 26, 122] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x10218428821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb035e)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xa213c2684b)) (.fork (leaf 0xea1cc32835) (leaf 0x63e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10d613266)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x5702e)) (.fork (leaf 0xf21a433829) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf45e1258)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11d80a)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13b846)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca1d432845) (leaf 0x1478de))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe65c5388)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c668cb)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x117e2826c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xea1541a815)) (.fork (leaf 0x1021c437831) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1025fd260)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xcd593242)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13f8ce)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 26 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c61cc33863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe0dba372)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3344e88d)) (leaf 0x1ee1dc39867)) (.fork (.fork (leaf 0xae15429843) (leaf 0x111e1c436)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14620c11803)) (.fork (leaf 0xe21bc3382f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd212422809) (leaf 0xfc5f13e0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11f88e)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12f65727a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xee1bc33847) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xecdd2254)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb5563234)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11fe38270)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e61cc31833) (leaf 0x15687c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10760740c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xd4da2246)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13be704de)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 59 [57, 51, 123] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 36 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x124898)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x109e0c416)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x10ea1b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12b826)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb8569236)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122e3e272)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1b434865) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe35bf24e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2ec4f89b)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x114621440)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xfedf625e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc8589310)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e8cc)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xe61ac32863) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdd5b3364)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbe16c2b853)) (leaf 0xea1942a835)) (.fork (.fork (leaf 0xe214427811) (leaf 0x134838)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf7de825a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc157b2f4)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a64d276)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe7dc838e)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728e3)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e61d439833) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x103e00260)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x122894)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13866927e)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(up h 58 [50, 42, 26] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021842c851) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdb5af24a)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xde19c27847)) (.fork (leaf 0xfa1d439835) (leaf 0x2bd))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ce12266)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x87)) (.fork (leaf 0xe21a433829) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12c8a8)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbd5732e4)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x126645274)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca1d436865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe5dc4250)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3946a8c5)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11762726c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xba1540e815)) (.fork (leaf 0x1021c437869) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1308b0)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x121812)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x134e624c2)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe619c31843) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe05b9370)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023f44087d)) (leaf 0xee1cc33857)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11161b434)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11620c05803)) (.fork (leaf 0xfa1b42682d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfbdf025c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc4d82302)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13d84a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xee1bc33863) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12a824)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4561234)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11ee36270)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x15a29416825)) (.fork (leaf 0x1e61ec39833) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x106e06262)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x123896)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 13 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 59 [57, 51, 43] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 5 7 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 2 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0x1be17c2b81f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xd95ab248)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x20230440841)) (.fork (leaf 0xf21d439855) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10ae0e41a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xd219c32849) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf15db256)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xba56d236)) (leaf 0x3182b04e09011a2284200c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124e42274)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca1d434865) (leaf 0x1468dc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe45c124e)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1722dc5a8b3)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x115623444)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xffdf825e)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xca58d240)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133e604be)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 11 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(low h 70 [69, 72, 66, 78, 86, 6] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 14 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe619431823) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1cc32863)) (leaf 0xf21dc39857)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110619430)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1b43284d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12e8ac)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc357f23c)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c651278)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe9dcc252)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb255d2b8)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x138840)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1422741081d)) (.fork (leaf 0x1e61dc39833) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x105603262)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd1d9c336)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13a66d280)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 59 [60, 57, 43] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d638c658ab)) (.fork (leaf 0xd619c32863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdc5b1360)) (leaf 0x13e26c4781f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xbe16c2784b)) (leaf 0xea1cc2a835)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10de14266)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x5d03a)) (.fork (leaf 0x1d21a432829) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf55e3258)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xbf57723a)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x128649276)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe6dc638a)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a8d3)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x118e2a26c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e61dc3a873) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x102dfe260)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xce595242)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13766727e)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 58 [57, 42, 26] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 4 3 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0xda19431845) (leaf 0x1458da))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12789e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c4f88f)) (leaf 0xfe1dc33857)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11361f26a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12222408809)) (.fork (leaf 0xde1ac3384f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc6d8623e)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13065927a)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x9611421803) (leaf 0xeddd4254)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb6565234)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1398c2)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x620bc1682b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x108e0a264)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd5da4246)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1418d2)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 59 [63, 51, 43] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 36 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a40378371846a05ca1b5c08501c90d8e3ef87e302e90d7625a883511410d6e0a382ee86b312440a3846486af0a9c2478355890e23f4240405380a61674451430399b2336c181886911490d3e44f86ef0d1e1b521a5c52706cd0d2647d81b8868b1ccc3a1434395b62bc219fcb2704722ca2085c10b113105ae450816902d61d0a19ec89b037a23f415a41a599860694662433b985a0e5c6174331821a2262083c87510f60bca050c89911ba041a04fc09f01422262196cc0718310c9e63281a318cd0c966728324834f069c6774325834e33b2188c31111490c8e3fc840b11450c762f785b6862f0f24453431186d624541b64307992a124c64b430399b214a466d41a799d2069c67543018d321a5c0b842f98f460be217ec6950d2605c217dc92707910be63d08170837b06f444d42f5913a1ae44a986b085e71ddc3bc88b485e30f2c45342ef88ca245423342ed91461dac4ad876885d70ce41e742e58cba227a170c4831232121216fc31111450b6e34788a885871c2c3a142bf88c211a4040848f02e50af644d815f0982077215dc89d10fa1aba15cc15f08f90ade1ca839102e50ad60db889a85671dec3ba817485630444089817285471dbc45142a1862e0c740b9429f9a16346a0f0c1e117110a660f08b86851707845c2428983c22e0a143c1e1170104be0978aa0850704bc54f4281825e2a7213fc12f153509f60978a9882c7058c549427982c62a4213bc163151d09d60b18a8c84e7058c54541cd839a29d212bc1cd14e509560e68a70849707345374247839a29b2122c00b14c908fe0fb8a0e846f07dc506422f83ee282a10fc1f71411086e0ef89ec83d307a44ee421983d2276a0f7c1ef139d07f60f789cc83b726fc0fe81db1361085e0fe89ac842b224c38c4213912e193a108c8970b3d08361f288a6840b1e7c4538401078d07ee1a8816e83e30ab4185406b80d605ba0f2c107113107865be800116fd07760d9889a83af226408180210211073e402880702e102862f080a111390736534818d14d5058e5438a8902c305843268163113905860b0889a837f29dc47b8a78825f2a540cf8a9681f3295452988ef145103ce51e80f3147d002e0058a4f147a28fc097800b03ea07dc52780f913fe283c510800b03ee077c52780f914a228d451b8a29143a283410289fc825f284c4768a1481f328fc51e89f511c227da005c20d01f207dc50881f5140607c44f981e913c604bc0e681cf03ae07740df800b1a32345c4b9400b801626020dfc1bf131d07760f0899883af07744d341cf83ae26da0e6c1cd138d04be0f289d481f307dc0fa81df03d207bc5128a271426285450789ff140227d44fb89ef13ba273c07c81db039e26bc4d889ab133e04bc4ce40f9937e26e44dd80f903f508360fb81f503be28e451d8a2903fe28845078a01040b27b44f288d913cd07fe5148a1311d228520fec1fd1336061c4ce41fd839e267a0fdc61d113107de502818f140d07d60ef81f113e1077e0fa81f703be076c0e789c1138626ec4d789b11356267c090899c83ef07bc4e841f583d2277a0f8c1f103de07944e941f183d227820f7c9c90006272a0f4c9d7031627620f2c1cd03be27120e6c1d7039a26d20ebc1dd03ae26920eec1e103ba265a0f0c1e103ca345c68a897083cb002c4bf41e1837e26320efc1cd03b626ca0e6c1d7039a268a0ebc1dd03ae26520eec1dd03be3454689896e83bf002c4be41dd837e262a0edc1cd039e26820e6c1d7039a264a0ebc1d703b6344c688896c83b7002c4bd41d7837e26220e7c1cd1322073c0eb8d0f1a1a25a20ebc00b12ed073e0df8984839b07340e78d111a1e25aa0e7c00b12f107364c381bf912a260a005c89112e900260048939001506be00489370015069e00489350015069600489330015068e004892b0015001e004890f0015001600288c5000d067e00288c3000d063e00288c1000d000e00288bf000d000600088bd0005063600088bb0005062e00088b90005061e00088b7000505d644b8893116105ce44a8891115d05c64498897115905be4488895115505b6392800682d71c1400141698e06000a0b3c70100050596329800682a3190c001413d8bce001a09cc5b5000504de2d98002826b16ac00341338b4e001a098c583000504be2c08002824315fc001411f800e15e4002411d800e15dc0024101800615d400040ff800615cc00040fd800615bc00040fb800615b400040f78ad2002207ac5670011036e2b2800881a3153400440cd89ba002205cc4db001102d626b80088167135400440b188360022057c2bf000902b615e800481570aec00240a985660012053c2b1000902961418000814709f4000408f84ee0022046c2750011022e0ba8004811305cc002408182de001203ac16b000901ce0b4800480df059c002406d82ca0012035c1390001019e09b800080cb02d4002406381660012030c0b10009017e056800480bb02ac002405b8152001202cc0a50009015e0368000809701ac000403980ce0012016c065000900ae031800480530184002402780be0012012c05d0009008e02d800480430164002401f80ae001200ec02d0001006e0028023000d00660028021000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e00080150005003600080130005) (ReplayFast.packedGroup 6 0x9f41398a7b14ae091a1d9c3b315490eee52083b9942e28aa0dbc9ab036d0a7e4d481b6847f0a7c11f83bb1a0108fe11f8d08853f0a7c1dc83bb19fd0ee611f8d06834b069466083c9196d06960d28cca86470c8c65f83c919690c8e0d28cc885330a6465e83c919650a660d28cc685170a2c1e58c6285170c9c637428985120f2c6304289864e31b2140c28105120ec45d3428987ae2ed2140c3d3178509fe13f828107622e92140c3d7176509fe1e98bc084ef09dc13f83b1174509fe1eb8bb084ef0f4c5df427584ea09dc1d88ba084ef0f5c5d7427587a62ef20f0c1e104ea0fbc5b6427587c22dea125c29904960fbc5b5424b87c22de210fc28b043e0fbc5b4421f87c22dda10cc28904320fbc5b3421987c22dd210bc217050202fc53f8276842f0ecc55441fd83fa09fc13a824b14f907f61d98aa6836f087c0db83b9043207f410b83e4841b313c1068c4c851b0c8c2078898843714ac293821a830b0004396873b051a228209dc18d030a056409d44d7831616f42db44d58316171c2db44c7831a10940a0813a866f062c19b44c5831617bc19b40538316014a1adc49106b512e60c5831c896f21f443f82b9113909b60fa826c896b0e1c48c838889430e2c46f838482ef067c24881550382051c0bb418f832a23cc0cb40a18142042a05bc18f016d126e35b889c89331ad444e44978d6222721b3c36711491256000870889271da445141af835e158a1e8c3d1114d0f3e1e788a6879b0f34453447b8daa227a23ac7b91149084e0b08212850b0004142446b813e225c2f1445d8f76229222dc74b114111563a488a088a71dcc451444f8ee2228a226c76d114510760c6813a86cb0d94452436986d222921b7c36f1149068e0d1841c86db0db44524071831601c2174c2e9114100be0c3802e837306e444d42e785ce2282160c005058109ee0cf8176836b06d444d4069800601a2113c22711390896112889c800f001c13d422b84562272186c30d1145112e3a188a0888f06bc445443b8e8e2282189c31311450c2e18588a28873215c454443790a222a2218c859115110be42a88a8885b214c4544105820a2262081c1031131109e31888988843062c2db441b8c6a2262203c62b11310956319889883df18bc44c4009801215aa05fc255017e297452f8a5514a603e408c8a3d148628b40f7822f94262854062c0c5114d02fe1178a3d0836101c05f81ef145e285c10f81b7077208640fe83e5042e26a446589aa883708bc51e8407145228b40f780bf942602fc50a4419913e252c36a44178192031c0b744159136054c0e081bc8827226413280490205104656a867b15ad1036215816e8213042444c43e587ca26f2117c22f148d0c0e1818cde88170c0c66e4407845e29221dcc3b913d106de0db89f8880b227404e826504450fe63a288a0863f32e42668cba840f081c47c820a842b2fac18f8bec82db2c9c3618b2882cf229414e816702da08521fbcc2d0fb630ba1f9c00502e50fbe5b181f516c10fae59a8b37164e2ca458d890d16250fa65f5877d17d90f1e357889c875b039447280e2873301442cd88988657229419c83db06dd0c3e15983ad02e906ee0dd889a857705740ad889d0dda226a149c339079909ae1e6891d078d091614b852708c108de149848f08c908c607688c901d1086e42a8797114907fe44e8231045507de44e85df057507d644f81f504d61bd444d41f58df222620efc0330325073618788a2837f19b4337817082c7132c1cc412f891a0bba086c8a10e5a20b43a540f39132079446f810c81e30e4c1c788b281972fac1958bec801706fc1f4812f02c607a454281cd046e086c00581df03ea07dc5328a5314ce284c0ff80f11426294c06589e481e327b450080f3142a284c52a8a5313ea27dc0788615113103ce50789fd141a288c51a80f31495086e10d8a1d048a03e45184237848a03e411b8a35149a002c53343e987662ab20dfcabf157a0fa40df8aae87d307a454082790506095e1d98aaa83d3095c1f4822f149a07a411b8a3687d3298c1178a47147a28fc5308a5511e2294a117c1e9146628c40ff81ef83b628620f4c1db0436287a0edc22f07d20fac0f481ef07ca076a1f5c3b913d50fa60db89fa87cb0fa41f288991372166c4dd43e991460fa41f28899137616644dc43e9913626ec02a89b887cb26e402889ba87c32dbc0038b7087af2ea40028baa87a72edc1e98bb717720b3445343d391420f4c5db88a705aa2ee21e9c8a30e622ee21e5c3cb1132316c2078c58879731641918c5a879332bc1ae8cb086070c0c45443bb99f606bc67e423f9a06002468242378436288c11f81b703ea27fa10dc23707760ee410d43bb836e27f21dcc9e5010e279a1d9caa30ce2227a1d8cb9d055e2e6a111c223113906de4fa809f13ed06ce5f28bf517ee2fac5f68bdf12462f62036c89b036601b40db43af915221943408856875b1c443a543ab8d7e1af415943a980020b1c146c28d05090cde3ce85c10b6d0cd619a877d11410cbe19b832f02e508a644e8229012a05ca1d2c8a910a2258442b41fb869a07ea116c22d11390e7e4a6882481530e04054838687330ab423e41d583a607540b74397828a07040cc405383aa01c2028c05300a2226a1bfc46306ef123c248817286eb1e343c9817486e71edc45242298446)) (q (ReplayFast.packedGroup 6 0x2294606833b03b5187e44e854302be089230ec89f12920d3a30bc25301c90c6e18c831b1165179e07388d501d5082e03e823504150dae01e83ed06d516c629385b08b3f2f6c4518bf517ee166e10a8bdf178a2f32175c8a707be0baa24bc1a707de0c9430a43c7892e253c1e342fb8e561cbc0b842f1914e0b241f182fb05e11396416882480170534272800b03922b02005c21700150c7e638855f18e5053653b814d14f10a0e18f88a319760a0c2f345918b22167c452420d841a166c450461599f208fa308c2ad0c1b12fc23e460b8066129c303c14b0325152e0e0854a8c0b17241158172899f133c260882489430a9c1c884a08bff295408c8a528bdf0ab41fe838a8bdb00cc01745eb915221f421745d590fa15141c54573913a17542b945e98062010401744a38982128a2c6c8a108aa116c2c6835d032512e62ec84b88bcf20f444d444f904210da154c8a30bce226c0af844f08a60e6426781dc851f0a3c15445e7914620f42cb849285530aa414245e3806a00ba2f0c37705c1121623e8485054e02240b9457d9806305c612857c8b1f163c22d4321864205ca2d8c0850b61175e6468c98853f055424882e083fb2c9c3628b2883b730446108c3281f3076c07c81fc836f0a7c01f81b68b9f2f345ef45cb904210b2013c0e9004e03922e4c8a500fe0e5418841c995aa072456b45c7985a0e9c61745c582e614d401b85668903120448b84848b7b31fc64645bb9132027408145b780fa0dda2dac545085d16ce57e8b048b63052c10145a9900a16a22d7cb270d8e2ca21b1cc2d06c630ba2d6c14b08cd059624c8165078d16ae155847c8b531c2c24a45a7899e226a2d2c2d3059e05ba2d1c5930899168664583070a1a323c64d82568b3f2e2c14e8b8c8b3b0ddc241459b989a0b64627459197160a6c5c6448b891a122a2bec5050a3a141c6228509051215f22c7c93d08a9043645087150219043e158810e824f29545298127025a05ca2c5c2ab06a9160e60a8581984a30da2bfcc371889153e026854e816b02d4459457d8a1a31e412b857b9906323c64d42839972133c65d425787ae0f2c0d383ef04ae0c94141448b891622ca2bccb05163515de1fc8955087515d62e184208ae71afc24c4571891612ec242456f8b7e108224dc89d0c961af424d4135889604d422d456d8bb61082202c89d0a86057c20240c18182030c0b7456b8aa606ea2b4c545086d159e0ca88f5033508ae452829507220dba0a9c89d0466054c1154181830205ba2b2c8a50a4e052c1b38203051e07522b1c425084605ba2b0c16f03aa15722afc8091151014e1a880c100a5157609f855982f21072113c89d046a02541134555854e14d2187c30f114114a6294842e885307d423d422d838a00ec0c7422b913a08ac471822c8693226c1a482b4881b10a4206436b84a60daa2a9c26104ce22ca2a8c8a50a8e14d403f83108a9f00cc061817b005d153615582848a97051c0cc4549862206642a3c1c1038a0ada12fc25f08f514f60ac841c8a7712cc0a58539832223fc0c94537833614d60e081c502e514ce042836685d3228414b84b305d1014e04d807700a514be01d81c5032d14b645488630ff610b21f8c5f708410b661f887eb11490b5e16b82d902dd147e400880302e10a6e14d87171141147661b8c39067630846058c108a37196444f451981da235c0734517981e307a28acbef1801144e5e48bdc87c32f245f043d387c20f4a271cb2d168113765968b4689b70eec58b44d996022c5a207cb0116390ece1d98af0848f091c56643b195662b32143c247158d09d65598ac684330ec410c8275050e2e4a1d8c3b117950866207821909ba2d62207c3e509b62d0a1f2c3c909b22cba1e4c3bb081e2c621ddc3bb07ca2c0a1ddc3b307922bca1d9c27d07662b7213ec24704fa2b22123c273048e2ad218ec7a30b7e062c34485db06390ee642085a2860722242d04271910e1c6a137c27104dd076e0ed84e283fb076c52181fd0776296a139c1db04e60ee452241a5834a0c0a26fc1a509bd0f5e1eb84de8a23324c650450f9926327a286cc91193d142e63d8c888a1331ec643450798920a2a282cc2b1879140e6148c3c8a0330ac61d44ff985230ea27ecc07183513ee6048c1889f32f9c5fc44f797d22fe227acbe917f513ce1408bd483c32d340f044f1969e0782277cb25167113b65918b3889d72c9459d44e995f22c32273cafb161d002e0058ae889cb002c57344e3948609ca0edc4e303b6286a271ca17145d08fe679823e850733c411f427999e633da12bccf119ed02fe05f8ad0842f02fc567400b817e002c56941e9842e2ada05fc4e304ae0a0c13c80bf03d22a0a271c2171575138610b8ab8847f33d411f41a799ce069a181ccd70605137e66a83028817334c20543ef99a2102a0d2ccad03490f5e65581a4864732a419143cb994e0c8a14ccca505310a2e62b828a85133154144432798a60c9c1e58c5e864f0c9c635428197320a0213fcb9704fd09de5ca827687a72e4413a43b1850e0f4c1eb8b8f07622e7a1ebc3d717590f4e1e98bba83c32d7c0f0424b96ba092a10fcb5b043d0f865ab8218850f137414383e116aa0fbc5b243e187c22dca26ecb3f09b72cac26ccb15081f2bfc1f2caef07932b641d9cac504fb091c558427394b207f2123c3bb0766) (ReplayFast.packedGroup 6 0xbee17d81728093158c1bb82ee805f0324024802e8deb00dc28c459f8b0e2c2c2758b1f03c216cc2cf448982be122202dc38b00b60e022bdc5450871119e5e68be5036613d460284fb182a13fc61285ed186e1434340857b04ad06ce5f281b28293052424884668c2b304461385050bda14341eb81a70c2a0c941f783cb1936323c34b8681186e1474379c3f7183916ce59a83eb02da16ca101c52704051bc65f5878717d90c8619f8b3081972fac5f680cb06411ba600281748c1b183425f869380e6121a198c15f0d250246048833086eb2fac1ba8bec8dc7228c265804f06151ac608886b08dc3132c45146df8b4e10da2c3cb5304b62d4205fc587017e1b6c56540bf817e2b8a36dcad515ae2b0c4818ac08daf2ffc2d38bfc8dab17c444c46d18a5610e2367c08504a6080c366c90504011b2e01f825303351b26390859502e10eb61f6803d07591b06451804f08060c2a35fc1c7038622ca35ec5c10841194e0b184cb055a24b423f4617982a326c6128c8f186e17e634086968a2f229c19c83fd0a2d164655783b115be2b840e48ac104e9145e45382c50b21109e37785f1084d01566198c3507ee307428b405180aa014444c45a786a6229a2c8c3db07a115ae64c83228a1714ac218436f964e0924594436d914a0db446d836e89df218c21844eb89de13ac5938b29163e2c4c4868b10886322a42168953086114262fb85f9039d08be51e822f01f10e3e44d8393071e151c2b5402988ca06640c9802906ed1386270850a85170a2c28542778516142210fc21f04ed085e10b8ae28b0f02fc572450b8ca6142a140c653190909fe13f859105022f5a266c27f17a50d0613f8bd08513311c14442cf899a228c41f85a6851f0b3c1a0828e8a67229429385328b0b16142c386168d0b229c1fe82c5079d16a639985a88b871a142e183f08177012405d445d88ba22922bbc57711410ea6211834d05560ea21d8c3d307611aee19c83fd055a0e221e3c3c7113912be38a882d089512ae25784ab11651ae6433842e8d6f1a1c2164285850a05ba35ac86311511ace38a88a08d531aa46414681988a0a222f5c8a90f2e219c34085ea8cf31e5c0e788670d0219e2084c8990212233c08545ed89c2142205dc0bb02f617b22ccc27d07660d0c0e48ac080ab01542cc889a8663226408488d106611ac603e82308cab30cc193c65518860c9a345c68d0d1605c2357c019002e049a356c6ef11311aa632986a7984a15fe2bf82888d4b228c1f488a0866b2fac4918bec86530cd419488a28cb3196444f456f913e1ba436c847a85ab1cb41ae8824859b19fc2ee856e82570b5416688a30e622282092c48b024a04ac1bb4209815a05ca02fc20300be082234fc89d162205b434dcb1b1661125651484948b3f13cc5a484f904960cb413f84ff17a213845f1850917ea143460283d7182a069c6128615186e0c9462283ef05120f2c2bdc6530af506ce0d9859e833b00dc0e2819c86e308cc1b843eb966e0fac5888b1a8b5f07f42d7817488eb2c9c23a8b2880e3026403846999936311464782890d2f194c6414693898211f2344c8a5052a0da2341c10311ca041233dc68f0cf321f442d4369914a0dbc46b83688ceb0a540b940a1808a0282338c003074205ca334c03d0325198e44d804304c606f2330c89b0372233c0dd465f84a6080a046c08d01e10e6636d86e10329095604e810483af079402c8102815307440eb80a902e507be5ec88a317e22fcc1f48bc70a25074644c81110126042202ec0e500ba039a0e5cad515ae072c0e8817280eb064c03a8194822f22640f7894104a9045608a8117116502be057817280ab01541cc88a28c67322c28683d7034e323c64d83cb07de0c9430a45a180c20174100449581f209cc2ff8a3c86cb229424a83648afb229404286330a4e12564928366863f226c0aa81c103710bee0cf81748507229c17589210525083614d82fb092907a6141820d063e2fdc6028bf10af905360a68ac311362abc0e481e915962b7a283c2830b41095e141825689c30834283429985060a62193c20d064d0f4e0a684e0843316441e941b7829a16440db821917c109de2c8827687cb05340db83e5168d09fe2c8827e89e716442794217829a085a32dc14d03d1091e0db814d048d02fe0a680be89b705340db84da879305340db83c8850f06dc0a682868caf06dc0a683e516810ece0a681b7076509f60a681b704f909ce0a681b704e503e60a681b701f10eee0a681b707762c72274c00b09d1139e00584e687af0a0c1eb41a58506069226fc28309bd0c8e141832287970a0c1e5450b863e142a284c31f0a110a26106828885170834625828a8cab0c7c63b4653863e31e2327c5f30bea05c2223c7ef088d0a7605e83d901d10a6e14d829d11491936089803701d9192e2f985f5039d19260ae841c8c8f05bc0fd82ab07011916332889e8c8705cc1bb829508c519060c98029033118fe19f8b3488eb1b34365817481d703ac46380e888bb11d44aa845c8c771e6c3ce81708c73226405e81088c6f00f4129853a8c6b229419c82b706210e8e593824d16510e6e1cd83a311650b1e16382cb02dd18ce45280850a4e0d92318c8a90d1e21f421b45698ad2150c317c68f11390a4e45383df052518b645283df062109ae13588a68c57295431e8a5283b7))) (q (q (ReplayFast.packedGroup 6 0xdfe200875c84db100419c837e8363228c5ec83e909a503de01e8458811f06c407b8b11183a2abc32d80bf0e86139c1678ca308020ff411788a317b2164413a83e90e822c2c2758b1f0dfe16cc2798b4909f21c041a08be317ea137c27e81e917be2f3410f8b4504de0d0c56a81c9011e09b42684757867203c41c541b1958606c4560473d96221cf2094c12902491c1e01b819a8a17201417e841d039d127e285875688df0b3c2af849f0ed50f4623787070a56118a1c1c47108de1244057437f8296149c37a870906fd07fe44e826103fd0d665a4870083d7228444f86650c6e226a0c9c899075210040a586650cd6226c25d88fd099208b41278193080a076401a419382961da4454868f0ed61dc41ac872708c205cc238852501260e6c1c1403582961da43b987710abe0d64230803502e607ac1134035913a052c3b4819307a200d40ea4773829622a421684730dae11b422f4771846e123c2af847308bd19f633e86dd08f51dbe1d382fa8dc31b8444d403980b600e4104476d95be1d0204dc1fb01351dae2af846d086214ac22f476988ee11bc39344ef91521fec277476797e21d1226bc5d109ad1d9644c85c505621caa345c65b017e1d0c585863f07d61a2c58384950ec709d41a1449581f2125420e8a3e8ebf00fc01e844a825704ac453475d81320e0213dc7e904f51d6e4828224893b127464b4071882e01c20f0cb3d03c11d661a18b068eaf1394412835d08c11d561a184d88ea730b461785c705f51d4620583248e9f2f3c5ef42fb8fc60bea2d7cbf10e8a304205cc4fd0e8a1d22059c0b301720662002c30f000a16ba39ecc1d163e16cc5a4870106822c6c59884f717c62d145fa821f09be2f3427e84d397be07a2137cb070e7909b6136826f09a51cf6588869f16361cf23a4cc1d182e1d223a6cc210ca91d2e5a2821e815f0e2c02d80ae8aff12e42bf4749984a141428e85ed0d02143434b8c8f19361a461e58496893f0d7441240c7818e0264081449d893a127c0b9427b856609ea2dbc5e7006e16dc07540559826308402a869118651d1e12881948e57024c0844715813a1a0a2edc5db0b851b0e10a8bc4835f0f9c0d745158a26145235bc6831131177645488670d6d08a632e889e82a7054c11440e18d1a177435e40df81c2037c0c9456b8a1a1a5c2b543238646125a338c6c302e516262e38173074330b41d08c2e8ad7323c63f8c9b191a15ac24b44b9985a30bc2e3867106c510762e084b8861f2c9c3948b28827f05bc09f841c84f715dc2c4830e82af055c13d46d7829618ca229cc2d073a30ba151c8a3054624fc229467f8cfe12e20bac78102e91a4619d8c0a87df0fbc19246338a56218c23041b38e561b5c1838ca3081e136459881b2892b1c5424a44678dae1cac23346158e5618522cfc6d70e56167a2ccc6910e2a16620f0c6d70e5607822c3c72b0c6507a636b872b03d1141e39585068a2b1b5c28a41b78d221c542c381b687cb1c5434883e489fb1b5c27e432d8dae0cb2123c715048d136e38a869109b50f2638a869107910a1e38a82868caf1c54348865687671c5434883b281f31c5407c43438d220d0a1ddc6910e2a0eea274c69109d1002e348800b15f22c3a0d3c72b034d0c9639583248e8b1b5c60147438d222bda3a0c69115e9137e36b8c0487a311941e8802888e714ac21643d188e6089a127c24f0386066218bc31711d60f42068c0c508f500be01a802e816b119405a846101a2119224bc72b09be125a26ec6910e2a2bf41e484dd07ca1cfe19f8b108e7b2ccc57e84d88e77007c18a4669905a22841ae882f0cd11ce6431808511490cc62a183308e6f137410f4731807a1cc239ac8a910ca1ada398c14108b312cc0c9402d804200b419e445788ae11641b342e7914212cc17342038296080a317c5430c5e22a2397cbd9066a2f6a395cce10a8a338a273c69115ee139a1f5cb2107d51b0e361824111391ca6126824902e519ae335817f113514f60a0853c8d232bac0ec8aec8c7f22745898b1f0c7d076644f869103b22272393c46911f2119216cc2d911411c9601681728e47100444c41838d2e323a0c0c18303011c7e271821887130e24471838a8e3b2bf419f8b050d35082e0a5825304151c6e45383cf12420f322bec3ed0af91c664538403017a0f3a13ec715113228fc2ff827c8277050c09d47178c762292139c71504e6125238aca13018a2852190cb0716360c82389c34117c516b625385ac8e23229c1ef862b817a0f3204dc16f01360e02139c27301f218ac51f470f8076008c0cb457d914a0a5c2be470381261c0a17dc3a10fbe0bea383c5430b6a0bf444e42bf82e60a5415f46f582261bd233ac675056e1c1c0b94709872a024c25a470786ee0b02226c28d08991c165f5832f17d913ee10f8b31168906ce26e84e3043e08642668bcf09ee06cc27d4703874e12d230bc381124a0e0a2fcc2b709420e1c049817289f7301427d8c1509fe30942f68c370bf218ca1b9c1470922117a12bc14108c1092e45285cd06e505760ae84c6843f161c10f41e18b0e13ac59081e1166a13cc5a484f904960cb41a084ff17c617b45fa850d180a185c12b42198b0e0862380c587049513c62c384f08dff161c0f046fd8a4e052c22f892d08c10dce452886706e51bee0b7814100911be62a180950709) (ReplayFast.packedGroup 6 0xc1c63e88a7183a328c20281ff045e22cc13a83f508a630fc1a18321168a087c2668be317ea137c27e84ff0bda02e42388757181630546128c370d021a5c2c38ccc817331f439384b3178a33345e680b881af099430f40b98e92026e5ef8766806307ac44f88a908b2023c1db86651136132c45184c911fa19bc335814b000e229c44e8543059e0b543938773049e02d4238848f03b20c041fa853d044e00041bb8535013600c40c7408f800e227419f8aaf0cb602fc2738b1309da1d0c44f8665029a1d04585863f09e207ac44d84cb11460fa426481c909762b0c33588a908b2052c63e8c1d059e157c23685dd05aa117c6668afd0e3a1bf43b9824f0a4a14845828b4b181607644598701080a2cf4229827f045e09d461f83430365001e0f5889f115211640a580db01720c1c63e868f183a2abc32d80bf0e86139c1678ca30cca19ac337889b158605341e884bb09960724264874111462f64585872d07d213ac24f8805039e322c1ab88a7092a1a2c13a84f106862c1c09f8637178a13cc27c819303e614242ec8007187e15d419c8afd199a302c207832d073a2d2c380834117c607a45ef8bcd043e2cf45a2400783d6227c45484590172052c06d866b0cca226c0a687410996228c5ec82cf0e5a127c33781cf07a220144538aaf03922b0c345868f092a09d41a1813f0326196c05f84e70e862c2c27584f10c6e2f14279825314522c1c0c58c8b102a132447e84bb076e09b437785090bb20fc42ba84d515fa103c1ce8b4b0e020d040478401022a193414e80ed070622cc35f80330b16118c131816f000e079c2ae408f987e226c31b8bc50996228c39684c909762b0c1db814b04da0c1c63e8ca3147a035c14683f5080e1afc028833d0aa62cf40478ccc81af30fc31b8bc504a613240e483b7029609b41838c7d183a2abc14983cd18161fac1ec86bf0d96066c22580d70f56294c61784dd043e07f20f9c253076e052c1368899080204543b2849102ee118c0f98243053a22ca0fecccd08cd064e1f48aaf0cb602fc2738743161613ac2788637178a13cc27c8b0719160c1c63e868f183a328c06280bd11322cf42ec8b49187e15d43808afd0682103c5f1839d17ea2d1426f821f09fa2f345ef81e9199904fe44f8665029a1d0444d81c915862abc454868f0cde0b3c0f584590296036c26588a30e5a127c0e7849504ea0d0c583865b017e139c3a18b0b09d6201434584f1114e0f441ab8c8b102a0fa45ec84c911fa02e41838c7d1946192c17d850b0d7a135c49388990326027c13d8bc5033e07f427983bd199a0d3420b855d03a630fc09f43bd91320ac408443b7829612c4292846084db14842468462827f2cf439e40db859e157c3b582d50cca1b8205cc0b911520b3c0f5889f08b2052c27284cb11461cb4237849f191620141f48bd9039223f425d88a701b60c1c63e8c1d155e196c05f874309ce328c332866b0cde20540df8ac3029a062c3a0868b027e0efc1da8339069a333461f8c0b04da07ac44f88a9114e04fc19c8c0b187e33341a68927155e196c05f84e70e8619940a68741161613ac33782cf08b2052c27284cb11461cb4237849f100a06fc0e48ac30d1613c4347849504ea0d0c0c580b919160fa45ec88fd060e31f4651864b0a161af404f8b3d16921c0413f84f9065a064c5e2834117c62fd426f87490e8a2fc45ef8bcd043e2d1413784130ac109b61de825301ee02ec26c8bc50ac200fc01b8b110aee1dec59e87530b3d064e2598192827f2abc44f866f11520b3c0f584590296139426588a30e5a11bc24f8805037e07243328ac3029a1d0434583d106ae062c33580b917b223f445380db05f6094c1de8401076e04fc0f5889f1152116406d88a709ca052c26588a30e5a11bc167849f05f6094c05c88fd17b219ac40281bf0cca2b0c33783d1029a1d0455781c90d160ef41368c0b08020d5c1db80f7178a062c64583e9060e31f43478c1d0cb602fc3a184e7194614242ec8c3f09aa19341c18ccd167a162c231816f0ac2157458881e7078a167a09fc765092205dc2c5846303ce04fa1e2c1770b110ef61f48aaf0cb602fc2738743161613ac2788253029603dc5e284f309f20724347849504ea0d0c5838c8b060e31f465188990bb2170c61f8afd081e33341ce8b4b0e020d045f18bf509be13f43a4874517e22f7c5e6821f167a2d121cec26f067e2cc217dc14b0cde0f4440281bf102a19ac332868f0c96142c39182fa817307ac44f88a9114e0f0c1e284590296139426588a30e5a11bc2a68c3f077a2cf406282cf093e322c40283e917b2072447e80db060e31f43478aaf0cb602fc3a184e719461994335866f102a06fc561814d07a2062c24a874106ae09d4585868b068613ac2788b490e0209fc27c82fb1452094c06180bd01ee15845e28b1104de33341a084d1168a2f8c10c821f17ea2f3c1f081ef09be02e217dc35709ae132c451872d11fa12ec0a5850b0b821af444c809f070212d4238872708c612cc258852b0a42149c13d845d023e1c0c1ce82fb0a6a198c45943d18ad220141e844e5913e199444d44d98296179c02e811306ee1c9c23184b10a420452269c48f056216da22cc2cf0ff61394332872d0dc10ede05d8033076e017422c44d1913228f42ec85c315fa136432b84e306de049a22cc5350acd)) (q (ReplayFast.packedGroup 6 0x7f614a81fc846708cc0bb46638296149c36682028cc3229414b853280eb00f403a4129837e227a092c0470569048e092812902460dda32fc15b02dd195e45283df00f20d9a327c93b0875139e273889e882f229c2018416804706ec01181dc8323094c0a5848d11fe06420dac8ff036919361ef87188baf228c265804f0bae1b8a282cc270a0a17b428683d7034e0fbc1e58c9b191e1a5c340833b186d18ae416839e8c1b199c44f447d8d2611f2152c2a502e51446156860c80ab307428e8681191631f434b8c8f0a220c1c02a4625847a1d2a305c3a30395181e286805481230994048406f913605cc29a806f0cc10e3644d853502e60554330407580ea0e3228cc53503750e36158851880ff01fc075411182fa0e32085c8990222042a2f3c07901d510d60e081c50a6a0a9c21a45e383ea097a1e3c89d0dde0f1a2ebc91b06190e1e0318059070d16ce582863f164216ca2e9c4a7029614d40be82fa871b129c2a543718a860e320abc37702e60dc40ab45c186ba20cc0cc45bf87fa0ab402d45b79132024c25a8063020910d60578354847b09cc1e98acb0eda2c1c1dd823d043d10ce21a843301810cc61558433066116b664d84978796125a206c0530819079e1e481e683272264088872a816f2c4c05b40979132025c0c9453d883e0ddc2d6440d881a14f22d4cbc509a1167e2e984208b23027c31281028b1f1a3c21b45838ace01d43924575856e0da22abc2530c15114e2b18354875b229c200871a873b021412983ac868728a444c8a3f0bfe114a140cc8b0501087e13983d315961db413a8343073a2bf41e4821f0e7e1cda152c377054a121a28fc3fd008e01340fd80ae894b22a4431851e835f12942ab8259035d154e0a5865e8a3f147c216446784a6119a2a6c32d09fd04ee0e9813a8a7b05bc0ea813a8a4b056c0fd452184ca227220bc417079d02ae45486870d71029e05580a70a41020604082008a43057c241408999160c1c2eb407380e6022433044818b1e22820f2cb050d361d2a036c89900da0792048c899022202420ffc1550922120202acc1d00aa1474193828903fd145602784030d821df418a45078ff619ea27ec899017a2264132809d080202a21f9cb3107e513ce36286e90e5113c607c8273147e09ec514446d868211b2192c3410d2e2f8c19244e78be20f42272c79d0f3606fa271c5df093109f6514827c89bf004c00880150b8913765fa841283ef1c7c0b6845282a30bf40a881f689af114c26d84d689b30fa45e344d782da1c7a0d8c8a311422f141f48bcd17ea104c0d844d58d66112a268c8a317b20fa428a449f8c9e0f421ecc3d9091512761f18684892b228c5ed82150135123612986068497100405e871a847f1fa412541af8a4a06ba0d3c1a7047d042e049810a83cf1cdc0f3821e88eb13345f1432597ea0c920f4c1e906e911c634f874a816302c4459446f81f209d2236cbe308d32fd4203431787b60c5a233c03d07c60392207cbc508bd0e7657e8b05081e0e72231cc27186d0a160218376817702ec142445f87c21d9c14e83e917b6144a229cafd07921c7c39f80b681c317cc07042818502323c1838c9b0a221a4213fc4f104fd109e37f827e884713c427942798dfe13ca0d3c1a704f1104e26f84fc8817137c60b440789be305210bc2170e8502fe05f874287e72d2c38043e595c21d02076c0ed114d031e063889887a319f444f420d884e2262080c0ff020208321e6c41f02fa129c251427b84f6227a19ac5bf0cfd0c5e18b88a6851f108c147426f8f3616a211ec23d04dd015602a81da84330cd410c41159132045431c40a19132044c05043c5817a1ab423d41e585620792017c2cb005d0efe0bd817902dd02de32b8218805f05ec0174083810602da1dec49d19290ede59e874a86432cc439b423d847a0c8210fc3e5043d0e0e1a1840e866b136c19f84e283ff1a5c63f8c8f191a326c64c83cb03fd0c9626f85830d010bee0cc88c7032d05360a68740853b2fcc3a2427b8be21bbc33e426d85620422135c8a9039e1772121c6970a0d09062af85dc847b079c598403980720e2a117c8a706720f6c1e7422d90621b9c223421182de0b1c2f141ff834a0a640d3840b04f20c9411f41fd88d223d423141f38dd611ea0f7c03700d3044c0e2806883d717642e141e9833e032a0f3c16d162506ce38a889883372c9c594823d0ce1064e132810282eb02741328682827f2c9c5948475048208f41f940ed880218aa06dc1c30e8d035e06285f10e4609aa05cc0510421023e5f58bed0de205d201acaaf11362b0c0e4876280631d1419a81ee800f07ac44f88a908b20c1c63e8007114e227419f8aaf0cb602fc2738b1309da1d0c332866b0cde226c561814d099607243a088a317b22c2c31f83e909e22cf45a4870104fe13e40188805039e322c180808f120a333405c88fd09660ea4116803481732f141a08be317ea137c27e80b907d2196c05f8743161618fc5a4870106822f8c5fa84df162622746518c3f0e921d145f88bdf179a087c5a283210e3a0d0c2e18275013e035c11740b99132027406b408f913e22a404781eb08b2199444d8007113a150c64584cb11460fa45ec833f155e196c05f84e7162613b43a1814d0e822c2c31f84f1167a2d24380827f09f2052c13683b70992072447e84bb1586) (q (ReplayFast.packedGroup 6 0x1cb43f4860f07f1134e05e83d909a50f960ad854f03f509ce139876d07ca1b6c13a46eb8cca227a30acc0b114a322c30a41b5836a226a0c7c4b3031d072e38f81cb0ea914ce1ef8532858b07243b6422f87fa0b1411742559132099412a46cf8a4e1b3a356c8a50672181220cc4190d5a11ea31fc4a50c7d1b9e58887548d8b2274589833f0d872c6c1f940f981f21db41f286db08dd13a635c8acb07ca0edc557846e868b13a41a2469f87a6129427586610d89101e5fb840688172fdc205441397ee104a27acbf50815133626684f48d1b13345f24341868213d233ec34117c91666599874a842f085c5844575842e2c2a005c217001502fe05f8b08894b02fc58543d3817e002a1d8c599160d09ce13983b0847b09cc1e940f981f20ec207dc23d0dcd033607d80cc846b23f445181f102b61692007c00f04690f9e1f388a683cf08f40f3420d85a215d20e9c0930419050e0e9814281ff03fc25245b98b7222a21dcc1790771179632e889e86130c244504285859e0a12006c351001901ee3ce807a87e3176434683f082b3074c0ac44f181fa19f2182c2cf06090eee44c8a3f0bfe0eea213cac3042e05342f28b3d084e0d6436184f10d3d05d62008174859b1e8c166434589d60d12362c359084d0d161a284268d872c2c31f46b981f20f4a34fcb0b160e0faa34ac89d16260cfc309468982be194a330c89d162205b430945e580162c2c27545a985f218c2123c899147e17fc12344e5842e2bf40058b0909d5131e14780c08793139444f43879132024c1c381048773056c26340b7879202da16cc5a91141090e63e85010bda1a9c121423184620b6407440979132100c04b432f865e0b9a0fbc5e5077202e205bc1f7016d025e44c804f012d18ae095872d0c9a228a24ec49d114d144e28988a4856317ec15845e782561cb435c88a08a270e443444495914e100414940359586085c005814d161613ac44d8a2904e600d458383eb06b209fc27c841317ea2f8c1a086371789107660e81da846b03042f34031892a00c43b34083846a0e54041429d8ece0a743978512869722941f6866080f71a5420e4071914a01ec1a5400d801e0034038415d82ba05ba1e7c12b079d08e63628239113916b6017816e836b06d40ee458397b6228c27a84f90d860d022bac12b058a18ac45044f78b4a105a271c6970b5907c645183fd03e112be25788a08227044c01b80ee882321f427143b791362b042088484868b16cc1ac4309905a1c341a242ed84ca0eda142c05106120bb20e8c899091e1244158840101e6074414244f589ea13dc3978be283c7094c187803703c509d61398274825b057c09640d981b203ca29bc01b002a15d445241e3964e0e8c0f18536890b2b2c3b643b78d3e0eda1f3c5a50c9906ee01184850375092e12588a687b30f9c1ec40e781ce01742c146e9913e1bbc23d4613963e2cd223cc313015d026e4518bd907d2026a23bc47708f20772052c3390149053e0a781bc8b9b1734309462f80a204ac15683fd09961d84185455d8d1e10e2106c09f012a083444e44ef8c5e15ea223c33906a613bc45243f58a8a10e20d1c3f503450656179885f088d00ee01d81c5032904b644d84cb03b9038e09680e282b305642ae46e789b60cfc39b46938d2622a2338c8a3058a19c2368c5450da11b8e0a580f68dc312cc2a58547056e00ec2b3401f913607142b3801f067915b640381cf05f215b2366c52b0b210ba645083ed007a0ba2363cc7d0d2d049644d81c5024908ae452833904551af60e085668c9314ac2da414382861922140c681064e0a2c14046478cba227a278c4f1006916b6647850f0b5915f62a18646884315f445242b986ae05ca112c83d11360aac15c406182b60b8202cc05900c20892066c087010a1c5c21040b1819a02c2232c141084a1192349c7fb0d251ae64538401045d1ace0aa81728d3722941ef8634894b22a43cd84a48d2721942c8469187be01fa02fc05f0a7914a629482a70ba91a2e4518409055a1b8a2d1c8a30ef6168a2f0c41f0bc1088e3ad82228d0b076434385b08107025404143af91521fec1d746838d0e1b74214464f900a19f40e7455b80a2165c18f407f856201fc0b940098ab6002222dc8a10c9e116a004c3ff001117a645285e90672229a2d8c2530b6117a62f4865d0cca226c33584a70bf62294453852707be18122f4c5e9114917ee0a381c105f517a632e86651136229c19c83df0b9200542e9458d8bd205ba240c8a90c76177220cc41908f6226c0fa804f02fe077210dc21b11510c16146830505d9085e10b8ad5017e196c557890115ad087e06285fa83cf079c10f43b38902163211ec3b3047918961d986248cff06fc44f449f893e227a1e2c0c5078919f607d81be8c9b19344534091812222621d6c5a7075908fe11f88a48bb7199444f4591915210e44b1842c885707d42c8413b885604ea2a7c2d30a9d13ce36384f2845b218411640e18f3203821b6c7990bb50a46452829107220db233dc5470621090e63e824285730b3c2a182b881cb00fc07243898a860d5a052c2b7071101ae3fd862a803b029400e806a86270c4c012830a848b052c12245b98ff61cd22cfc5b90b3d09162598244881f103c450458f8b1e22a2338c2a105bf228c16f88d306250c8e64c8ccd0645199e1ee83d50d7d) (ReplayFast.packedGroup 6 0x4b419e82bd11462f64651865d0b262abc0e48415038a11bc09f875916360fcc1a0832d09fe053c5e682e317be309461b8281083a1d9c06581d30445032645485b9066e1e6c0df40b580a2024c34985b911521fec43284390cee229c44c840103ea0d4c2a28387016a2294250853502fe0cf205ac79b0f3a06fa049cc3f114e19dc5618c7d0192024c31486ef147a227458986b915960b1431f80b5181a333432e8b3d084e2abc1ac81c902fe11bc3ac8b1b029e13341968677114a0ce460681f500a2322c06b8307057a228c5ec8ca307d211d4234850518221d9c5ef8bcd178a0a5c1e040b58126188407688a8812722a41838677158628fc35c8acb058a15d44538899080231f461f81f500a2197455781c908de1d641f58093114a303419d83390da604c4336817f167a109c19e83590a8e046c05a8bc506820cb406981f50365034e2388bcd05c614042f68ccd01a620840e78ca3059a161c60e86a881a70cf40e081c5113216a42db85f90a6a0ddc23b86d103f9024e4538899080219dc0fa805110ce04c4336817f0c760cf412085b506ae024c29a40c981921bbc44e80d31146035e2a1868881a722a406485950c42228425980d3098a073c336848081a7229414b86fc8193228406988a7114219dc028817f113207d420085bb0192027412a80c7062e057c016856302b215840fd857d00020aac1b88233056e2294070812881a7227405ac8a700a207d444c8401018e19dc1d480b5114e0ea402881f51132100406380d30cee12cc01783bf0296158c19e82370a6a17ac0eb83c30b6d02d64528297096600bc1df856302de0cf415d814104ae11940e181c5036a148c1bb84c9020a02d2069c8a901a6035c08c86ef0cee22740fa805102fe057c15e80d881a719dc08c86ef01a6228c02881f5113a05fc09640d39152034c60681190c5228f435c86ef0cee2b0c56582c50c7e2cf41ac805103ea229406b865d084e22745898aaf08de07243ac8b1b029e1334196817f0cda16541f488a706720cec61f812d067a0af45ec8547194611d42348ccd04863074293831d05f21b2432781bf02020da208dc899113a027412a815f0a860dc402c85548233229c06988a506722264200871081b311640da40d7914e034c4528339187e19dc02888a1178e145c1ed8bd901ae18a406c85e5199a1a4c60e86ef1626072451e8ac30d722b2c1628aaf08de1d6458d800b0aea13ac31f8423113a229419d8c0d03ea057c0da84c119462cf40a7817f06b213345e68415065a0b8c5ef84ff184a30dc140841d0ece172406540d981a6228425988a5052e1bf206bc0d3114a2284453867703ea014444c840101b2031c16582c703ea226420080c7114a0f6c19c80d70576046408782911152046c2db853502fe06f208dc865059a141c3d0867e82330a5c2b1822902fe12cc0da814104ae14bc19e812f0992148c02481050d7d034e0698621115203b6262864f113e19bc336848081a7034c454840881a722a402886dd03ea19dc45383fb0cba31f408d818d01da1fa406983c503ea226408c80f281db06cc44e40d3914e226420081f500a2087406980bd024203b42158353066e09aa0c6cac3001628fc35c8acb058a15d427581c9155e11bc3ac83eb178a108c4538899080207d406285bb167a11c41ac84cd179a1a3445481f5114e226420080c50b7622742f985f5060e031c6458c3f0c9619e460e8ccd04d61204102818d0b4a0b5c65181b08237229c44c8401018e0ea401784b3077e05bc2b1833d0282046c0e2823702e6024e04986b688131fec098866d09010fee114863711410c5e44e854302be0ea444c8401005e031c12a816f0ac60efc02c802d02360e240b942e38d1a0b8a0a7cb3d0905046e0e0814e81b3229c19c831681a7034c06c40db81b6097407841059132024c08d83fb0209101e45182ad0812175a0c0c16f0302155a1e4c3c910b50cfe234859b080d079619f81e489132c6c241c33f09f5117e64584f50c2a309419d8501186e17b434084e28367226420081b2880b0fdc60e8c20868f0d1c45343dd894e17ea1eac4c10bc10ad61ea83dd0cce22cc25e82b487f3198457e85b284432f3433e421d8dba1732081c21d0442040a1f2c2530296129c0cec17d033909b644c840104d90f0629988a481172f3c1f04081811602021bac4c1091106260c4860d113508562538640811f0dd404788a1042a228a065c0cb0e0a1a921dbc8a305a21a2a1bec8a90f4218c2150c4dd0542104a0f9c5f10db207ca18dc273076e2aba117c22f114d0c661f0845f080e30441854315958213a2185cc8b0a0a1852171c469080e0a863978bde84b71b1c2c341cd839a247c18640a19132100c0504259913e150c3448665113500ae015873a821f227404e8405120a187a084c89f09960ab41a9804f08120f9408482590abe0a7c2418653017a123c1be810e84b322a42b4865282130f9445484cb055a0ce44528353009e10240fa826304ca09a444e868f0ca61514298837d0ad216d4055855f0a560a7c241848f09a61994325866f08f6096c0bf82590a16052c0dc83c10a6a1684084425984ca227434781f50c9611ec40a804f06160c541fc826904c60a8418c831b095609642af8265113a1a3c0fa864b0cba11ec12d86d705c614ea12cc0bd04b21ac21fcc8a10a2a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc02a800b0dba17c423d40cd867210042fc40c182960eca02ac65d00a901fe3b3845e80f3328c6668497187e1a6202ac02f00fe035c45185950b2e150c02a88a7114a0f7c19c85c900a21a1c0bf80790abe14240e78389031614d419e81f504be137c2e2856706ee05dc019858b041e057203cc17f005e01fc02a88a704a6035c45185970a8622941ef83390b92014426f808d06ee01e406688a507be0ce42e480cf01810336450813301a203542e282a70712114c220843d03bd02ce666825a80ff00bc44e88a700aa22941ef833900a21a1c336817f0cca19bc03f813304a6037428481cf0bb20334046407f945208f45578273094a19841e984eb0cca2b0c13a81c916221d6458d810504fe05fc02a88a7114a0f7c19c85c9067630346518c1d11422f1c0a784b3036a0d045e680c917b201fc1968bdf184a2fb427f87670a3a076c6668c3f0501023626f88a507be0ce431a83110382051c2fd831f02ee0cf405984b10992023206ec0d10a4e2292068c4df0b92144c3028535028e034418f40cf896617ec2e280f708820d5a060c4b30bf6229414b83a907be0ce41b285130c0a195c01e852f019e0504108406d854e123c23f4055805e19b4337863b00aa17dc13540558d0e19bc336863b005e015412f86210b8609aa02ac1c9145208f45578273094a199456182750eb20fac0368101113a035c5ec802f114e05fc337866d0c761a1c43385b504820d5c0608bc50e260f4c275827f0682228c45083e909ba164c5898c3f1946307426f875309fe039c3fd81cf18fa170c2f68623023228f452a80fb179a2f7c3b384f5184a015406e82d881cf19bc336863b0bb9037659e821881ab156c0e0814701a3170426740c18d0e00f412f86210b8609aa036c66f0cda18ec01781eb04d500f61d483e3007a12cc39880c101cd00be32e802e80d30ea42d6402f8cde046c336863b0cca0144453868700da1b7400580d102fe04bc44e85a711321004452870907be0f3c01788650ff615ec250853507a2127c3008603061200f40c7402f81aa00bc402849e805f22941ef85a708021c24134826307a2127c3008603000205a401788a5006e137c03480dd04ba0c44078832906661152017c02f02d60d742fd80b90d59035645280f3067a035433d40b98da217e2017c8a5005e12cc37d85fb00f21a6a036c66f023619b431d88a5067630746068a3f155e03e43328ac308de072435c84a50eb20fac51483bb020a01444538131113a05b45888c3f027a19bc08d866d0c76229445383df113202f42d384010e1219940bf80510d0e21943fd857b094218dc4508459071a0c7c001806d017204e40d5413d98fa04f466640758ff61bd41c68459099e22841ae807483570c0c2fe821e827b28fc35c80f9094a09f43ac83eb07a613ac13f8b1b060e22642ff8a291946136c19084cd065a13fc2f685870d2e1a0461b8c2501920e745e2411b8cba0144343813d0016229c61f8a3f0d722abc07c84a511321a1c36e80d10802046c33083d309d61994561846f03922c443ac8b1b020a09fc44e817f1946307408581ab0ff61cd20d5cc7d060e06ac336868702fe052c43382410b6a0d5c29a82fb09660d741e8849f114218043018733058506ae4528c0d06760f7c17583390356154419e82ed099a0cb427f85ed199a161c34b8681186e30940648bc7040a2f1209ec17f147e1ae455780f9094a22642ff8a2907620fac1e984eb00a2229c0988b11163622740b683f304fe1a1c09e88a5067208ac20087090a6a02f419d8c0d0392328c60e866515860cf41768b3d099a06c426b832d05c613fc6128c37187e0bac1148205081e076c1408ccc8457229414a84a10c9214da114c637114104f645386871132219c2da824106ae014404c8401017a042c31b8c3f114228fc35c8aaf01f212942ff8a2907620fac1e984eb02622c4458d889d02da0fcc13f8bc5068214d40e48c1d0cca2b0c19e84db05da2cf45e6871f0d1a0a841f0829d027a3094281851d0d02138411482530b8908a665181ff063e134422c8054823b2ca411c8b26811f047408f808e843b004400980ca8357229419c821c8133226405e868710ce09042da835701320efc2c581d1035606a42d540999132100405e8099018e09b40d5829e843b0e44294822a840b12cc01e82dd0bf601a433a89190bf107f631b8bc483ef1114221865683bb1e6c3ce81be83af11a426c80c883a712a416482f10866128a0dacb3d08e106ce45486870d2506c65e6839d178904f65e2840f07c2102a03fc03d0bf60a5c197406d913201b409e807e831b015c32f41758a362b0a0acc75907620a1c557851b1585053e450803d07da0a5c174891b05cd04fe3ac83b1050e2abc32c8ac2827b178c37a41338e5a18bc451413182ea2262097c8990802046a096c29d1821048656582c48237226413285ba816b2c4c05a889c823304cc30c813d03ee11aa082c10102da0fca080c7590d8903b63b3840a81b307fc15240d388ea0cfa064cbcd05c502d63ac848881271d641c1400b82fe002c05a86ef113a024c33b81f500a2057c15e81dd08b222a2005c17f03ea024c05a89470c361bbc31080c9114a0cec606889d11521fec43283f50d26307466686771586002c3148a3d0d722b2c162857509d618fc5e384231626189c61f805102be) (ReplayFast.packedGroup 6 0x196c021889d0bb60534252866106b2109c0e48ac304f628fc237875908e2133419684ff113200344538c3f0dba1a1c6518307051e00ec062822f178a03246128c370d020a2c0238545075e02ca023c28f06720ff438482ad09960dfc2508653077e0e340ad85a50b1900ee44c804f06720ff4265847b083207d40aa815b02fe031c09285a5067a17e420b81c30a7e14c415a402b80862274015864b114a201c402803a8057010c44e827b114e2294433800d0d0e15ec01588988087227403c86ef114e01a445283df067200342a784cb0d0e0a3c2e480610d0e003403c889d0dde01a4452814f114e0ce41ef85c9008607a4065857302aa15143294043855a0224666830706763074557865b145209cc59e869f0086129433083590b06303419684ff17b6328c03f88a506720f7c2e4814f051e153c1fe82ad09961a1c43283af105a15ec2ea83cf073e194c1c88393052605fc0aa815b02e617140b78047024a094412e81f7001e0c3407a80b1090d01fe63e8c3f093a17b45e283250b0d01e603488a506763074557865b145209cc59e869f0086129433083590b06303419684ff114e2f6c0e4800d113a226413e84070eb22f142388713067e309461b8ccd1132328c183802b0a8a0ebc63e82770b0e1a5c61f868080d32274034805500e207742ee406990ce2abc32d8a2904e62cf434f8043094a19841ac8583114e2f6c0e48899147e101c2ff813f178a11c43898bcd05422f7c61f800d1132013c1fe80bd02163334265889d0d0e328c60e8307005615142bd83af0abe31f414f80cb00fd010e00684cb113a1a1c02188a70672153c1ef828f00d2226437780790b92018444e800d055a010c453806911320ce41ef80790b920224006814f0cca0f7c1fe83390e5a0bac17f852704a605fc06840618abe1424038829f02fe097c0c585c502de123c03040898dde132c34380c5098e05fc12f842502b6137c2ce407980d2226444e805500e20222034c89d001a010c4538069009e1994042825302fe0232034c07900aa01c4034407990ce0ce41fe8709009e0ab42658687005615ec326855f05ee0a7c0f78674808722744528079114a229c605889d008601540388068808722740068043017a17fc0848ccd10ce0c1c557865b145209cc2528661167a0d6434f84cb03922c443438ca3183a28fc09f8471099a0cb461f849d178a03245e68c250d1a140c01585450af60ebc2af8c7d053e0c642f684d70b0e2b0c34b86ed093615fa03cc89900aa01c42ee879b037d01c640281be80d317743cd81be8057013c1fe80bd021604242a782ad0996194c1bf815502b616942298563054a00ac05d845103a210d422481a9032d010e05e8109093a2282006c65d0086228c44e8687001a157c40387fb100a01a43778665037e206440a881f00f60cd42ec88a5108e0f1c24c816504261944138824511420eac22d8167054501a644e88a300860034034833b155e196c51f80f9094a19843fd830718fa192c402880703922f646518c1d167a176c2138359158611bc3ac8471099a11d4666803b181a075c1968c2509fe30dc13b85870d2e30fc34040698c96201440388a500771a1c24f867f066e1e7435580aa801b2274021800d0dde139a006c069114a0cec60e8c0d17b2228c00688a107d222740b68b11155e196c1e984ed178a19940a684a50cc2108c27c832d09fe2b0c0e48a3f08de1d6458d83f30e2611a46128c37199a2f646518c1d167a11c45e68bdf0ece076c61f8280801b2274021800d0dde139a006c0691132229c343800d114a0a5c1d483db0672226401d8071077d00ee45282970966100419c86e10076152c05c832a80d3010c44e80790dde139a006c1f903da00341dc806880f32abc32d8a3f01f2129433088a3008607245ec8b3d0bb60d64561846f0eb211c423a863711422f141f48bcd17be1d9c60e8aaf0cb628fc07c84a50cc22cf41ac869f039222742ed8ac308de1d6423884cd11420fa426e84f5184a140c28e86870dba219c1e4887510f6026463e827719160c1c2868078813322843f4872d105a043425781950c0215ba021c65d00862294451863711420cec60e8665167a2f641f4803509fe3034514823d155e09cc252866106b22f143898469184a30dc0e48ac304ea1d642388bcd17be1d9c0ed8ccd194630fc14040898cda19bc240407586a610c202ac79d03d5010e021889d0cda19bc31d81eb04d5010e32e817f019e229419d8c1d17b222740b68b11145208f41e984ed048e28fc16284a50cc201545e28423114622841f484f9181a0cb427f88990bfe2abc1d88b1b07e61c4c2348c25186e2cf42388bcd17be1d9c0ed82890516322c65183070a1a010c63e8697191e326c1e581a5034e1d4414c808918fe30fc1934043819e229445180551142226445380bd0802064c19c872d0d0e21943fd806b0af612841298074805f226405e84010326219c34385b5048202641ab8043005d033e32e88a300aa22841f48bd9113a05b45888a29047a0f4c2768247147e0b142528661178a108c27c8b3d06b21c4c26e80cf060e31f444c85ff1916328c60e8aaf03920ec42388bcd17be1d9c2058c250a06147413b8c3f0c0e0b6426b86651585033e3fd866d0cde1202018cbcf17be00c2017c1ad005d015632e8636805f0a7c0b9400b8d0e)) (q (ReplayFast.packedGroup 6 0x1c644c88a7000217ac45283df049600042f58c0d11460fa45ec8a3f0d7222a40e48055094a1974557806107d60f4c2758b3d06b209fc27c832d199a30fc02e8c7d194601c401d8a2900421994561407191520004318837d0f4606fa010caaf181a22941838c8b113217fc51f8625001e008428240258002227401288a910fa1a1c2ef86ef093222a434386a10d3a164428486e8804b000444e85eb004a10844504025914e000444e85eb115221f43438025114a0ce444c80bd04360214289862d06f20dec329815504d9009645183e917b2229c000889d0bd622941ef83391132092c651805d060e322c51f86b9181a333461f8c7d167a072432e8055155e129434f80610cc213e40128471065a003c2828071182101563b6805502ea2b2a038c09b179a18dc5e2406d8cca0532030c0610eb100ee01d800080d3132c06c406188de176c561403b89e200ea02ec00103650166196850080ab2abc0a680f904e61bb451f84e7145100be4508bc5005d011e37b847a8087228c40e88230926010639081be8077192c16681ce804b2274588816d0d85002e00588a480031794000400984ce0022000c001004a0cc401d88a6807b107c2a182a7091e0dd201dc17d0aae1032016cbc51142228c5ec83e908d900961728043000200940be803c804b229c00085e9113a22a4012805500e219bc3368480804b22a434380250a5a1e743cd81be804b22840008899076e0fa459e889d02da2c44557865b07a613b45e28279147e03e4252866106b20d0445486870086219c0238bd90e26137420080bd032617fc645817d0392307463e8307094e33342e583ad008230fc016803b09fe302c51485ed08d205646128471186e2f34340809b18220092023c2d10799010e00085e91152010c44e805500e219bc33684808087226445380bd0002248420082eb1152229443386870b961e743cd81be80830e842e9403d83a6229a01dc14b01bd00be5e6809a805b229c05e8494804b1d342b540219822026c0fe8bcc803f14840874001800222a200ac019002e004405e8690801f2f64451847503ad003613286d50d05000600680d70001002e1a9852c800f04ac39682e880031974003802f0002229c19c800d0be21a0c2a1815f0016003c0088017012a0e5406684b5051a010c041400f801a057c2a1802f000205fc2f886830cca00ec167800711460164450872d114e0ce4005800f11ea0b542af83890a6a055c129801e801f228c2fd800f002a00dc01e400f82e60ddc15b82a7052a0b04030838a8003001c4538339001a002c336866f000202541ca86f9096a0abc146804707be0ce42e48480800300340af854300b222840bf8007114e1994451872d001600b4006815f0a860164450817f000e229c337802f11461a1c0fa8001059e068400788f505aa157c28481cf0712097c0c584df0b8a159c1bb81770066162c107855902dd003e0a582fa8003099c13081f502fe19bc332866d07be0ce42a1815f0d0e01b429a8349000212c4256838f004a0b8421f843d06d2157c24040018a6a0f7c17d85fb028205cc2e280210082097c00785f7000100b601d82cf005a23d416a855f071214d40ab817f04a6007a016c15f0a8600ec25d84c9059e228c2fd802d002a0a9c0348674805b17ec1ef853502e6171419e82fb006e00b4020825d04a2036c0a0800f004a01740b74069814a01863be844c80bb158c2c5402586ee048c24580250345016632e8636808f206440f8492808718f408b8058807b14d40a58196807701b428c402f800e00342a188a7067208cc27e40078cba0034017803b0cca229401e86dd0d0e05fc2f88429012a001c04f84c50f3606fa003c8a5029600342a1815f04820e240dd8535000e0cf414d823f114212cc3878156807b1a1c2f886dd0852150c0af827b044500ee452802f0076027c01e879b0f3a06fa01dc8a500761e6c3ce81be807b170c2ee8805037d00ee45188a5005e229c433800d0a86057c00582410712011c01d83ff124e01840c3817b018600cc0e785c3026e094c01e80430ace22841c2853503860abc02e83d9060a0b82030c047100a06fc45288a3005e229c01d8927051a003412088670a86057c0c585c3026e094c03083a9055608942d5858b11420e140c2800708ba168c22484510ede00dc29c4061914a09040af8560807700bc02387fb18fa00344528241071200ec51e88a710ce328c030818702f6030c01981cf0b8604dc6668253008612d41c48aaf0cb628a413984a5060e0f4c6058c8b17b2228c60e856709be00f40e08535033616244508bc5024e01741f483b1076a30fc0f04061801a150c4538061001a229412088a702be0d441a6856080c30e041558053114a09040af8560808f22942ee40438ace00f429a88a1074e1172000c16f000206fa01dc8a5005e0034132810f00761e6c02a81be8077015403885dc805f22644538401001a027413288a50a8602f401785a7046602a2017c899017a09940e8809d080218e42a1815f048200bc1c4857105c20ac413684c9096205dc11d811480570ff4175400d8cba010c006889d0d0e229c01580470c96199414786dd04f600ea023c8a7005622740068043008e09ec44c833907fa0ab43438867079215ec2ea837f06be0ce4147865302b613da023cc0d00560cec60e8b3d155e) (q (ReplayFast.packedGroup 6 0x142a2887d167a030444d80c700022bf45618217029a16cc1ac8c3f068a07245578a2904ea024c266863711420fa4453835d102e00040a582530a7200dc63e8637178a025c11081c9183a001c1108c7d04a62bf460e807700a62c443aa807f18160cec10186fd0142015c1b082950bda1aec18780a50049001e01685c7014217b401286810b02005c0038339181500b60a582530a7200dc1bb80330c6e2f1463e80490ac601a42c58003077e0e5a002c005000218dc5e282211142052c1838c7d145230fc45381c904a62abc57e8c8b098205f408884a7017208540598589016e00fc35783a30142302c2bb85ed000e1604340818300e216f432a8c210b5e173c0168bd9147a0ab41688514800b034c19d808507be198c050802701ca2c442f685770eaa00943bd8681000a160438f808b01d9034e0008c1d181601fc58880d70466000a00bc07d002e052c12980d3002e018c2d085ef0a4e000a069c5bf01d60f7c00140a58e3e01b203fc221000e02942f6807f00490346450882d0a5a1e9426a40158ff6226c41684cf01a2229c12980150dea1284335838c81a32294006852d0f3a06fa067c89b04a60e3433484ce819b229422b814b0a9102ce0a582530222107c253819d0571025e000814b060e07241298afd183a322c4528c0d0676021433180c90a9a2c4404b85ed0eaa1a040128183083e129c0ce807106ae0c3c2de871f00a202ca063c65d113d00ee01d803502da2bf405f40b7914e06bc20f808507be0a0c17780b701d10306332889e817700dc07140b9894e123205bc3ff024501e6293853c805b02dc03c802d016b0964588405d8cd6137c44d40018002227a003c0070e5e11a2007c681012e003a020c665113d003e2e78c1d00b9000e5ec8713181630742e7800f005e17b401286810b02000c02040838a9a11a404140ab91421fa4060409b8a9a0324041c5ed0b02020a02ec05d023e0102041c681004b322c1838024803311a400c406d81361a9a020cc1d181622942c0804101061d4a02ecc0b0192173c60588a50b02010402e8362803302ac2d7801900d902ce60e833b0e9902c6340804788c6101402340938126120c3738598813b0e6c37c407f8d021604020807f0161026e5ec88a30e9e026a036c5ed0d020092028c08b025900be04e86f3008500960c18051004900b65ec802e804b00b403680248163022c0968c208007000c2c4409b81da136404d40ab8676027203cc1e7016e2f3c0db4061847a018403c40a9862a1ae4090406d993601b2016cca30059010e2098042814b0cb402140a189ba13fa04ec4130a01026e14e840a81330734451405586b20d1402a4013802e004c0aa83d4812f307419d8580812b22a421b8967085d02360468170812322743d0815105f1023e15684cb08fd006619d84628023004400c408d85fa0be42cf4019913a006411388fb02a5002626180088113104444e402182f20082026c8a30996013416981f08107308410e85ae80bf052c02f407f95fa171c1d081cb023a0dbc25c402f805e3042038cc9b00e101e611e831a80e301441914031913210040c9402f806200ba012c025034d01b665183ca80c30724242405d9842023c2d7405597b2228c27c84d90681014634b850e808f309c61c4043984a140a020cc25187100ee1e984ec806b0f4c275402d999a0f5a012cccd07dd00262a080088047199444f4021884a050a006c0fd01fd001e069800e8003009406b8021000e22a400087970bba20141b681be800f000401088a30fea00940af88a9000e071401688a1006a0034332831d02fe008c0de8041050900d60168bc51142001c10e805d181a008466688a9187e28a401d8a29047a07245ec830718fa000459e85e500da1bac55784a5158600d413a875900c20fac5e6835901360b8c608830b1042328a01dc02d000e00dc02e88a5181a00840128c3f038a072400088a30fea057c1838c8b11521a1c63e805502fa129c26083990cca008c0dc842900a217dc021402d914a017425982970df9001e45188a5000e0004010802511521a1c01d88a1005a003418e817f0c9e164442e822d063a17c436e88a30fea1a1c0f98047037e0bcc39082a8805b28a411e83d3114600ec45083e9178a30340e4800100422f6402e83071152333461f8c7d167a17940368aaf094a13ac13c84f9065a01c43758ac304ea1d641f58359005a01845e6809b18220c2c4108ca280e3303401d8a291152179402e88a5114e0f7c0e4830719161a1c61f8c7d00021b3402a817d07ba1ab2030c5090bca01b459e8687016a19bc37486a30ad9015645488a311420fa45ec8bc5167a08f41e985e500da1294275827909f20cb45578ccd1946199456182750eb20fac1ac802d0a0a304404d8bcd016a18c41be87a3037d00ee452805d052e12cc4538025000222a434383df0076157c1ad8339071217240b9403b914a229c1ef86cd06e61ab2010c021003e2262010c02511521a1c00085eb10fa229401088a7113202f405080970122100c027810300d2157c21286df07cd008600085eb114a229c19c80010bd600841a588a0804300042f588a5115221f43438ccd187e197403883470dbe113c60688a307d22f6451f86b9039201542528aaf00c20fac1e984eb167a0d6413f84f9065a017463e8ca3007628a401086651585) (ReplayFast.packedGroup 6 0x5c2bc800b06b213ec4518bd9003a08841f485cf1916006200ac8a7114a021404c862d114a0f7c0198253010a026400a889d0c8a226c0008564802b227c048866f00c61ccc01f88a501220264315872d1146002c44c889f0dde1ccc1ef8253010a0adc01580c502520f1406085d9002a226c317841a80c722941ef809100d6226c44f865d0cd6094c452808501320332015c12b0e5a00aa019c253114a021404c8033114e0f7c06183c10c5a03bc14a80630066094c04d8647012e008c44d409b913e094c02281728133229c19c88a4812f05ec35e4091914a024419c88a681230d2c450408f81620092046c8a5067630345e28c7d183a0fcc1a0809b167a13ea044c253038a1c1a041c0d31149000e00188a4808b1974022400b801622a2040cac311360004272407f9586226c0008afd042d001600288a8800f001c454407d812222a203dc08d115101de04488a880eb1a14454406b80d622a2039c459115101c631988a880db18ec45440698c3a22a2033c26f1151017625b88a880b7201445440578f3a22a202ac7fb1151013e40388a8809b149c321404b8ce61b2a017c52d18fa1b8c5e280c9044200bc02385ed0d020092024c89d0dde176424c40458cca0172021c665113500fe18088a88077052c367403788b600da01cc207040214ac0ec842e805700ac451403781ca10ea018c7e9046100b645480050b1d004e00988a8803b16cc02a4013800a1572005c89f0016199444d400b84a6149c34784cb010a002c2d388a707be0014009855f074a0d9c21f865d02fe152a009c001010a0204265815505c1002e00284370abe0a7a002c8a7006221f400288a312a6151400e889f0016083444d866f0cda001c01688a48017007400288a310fa0ff415689530a8a00dc44d84cb05be0c4c00585d500b602b40248491002500de332889e803b0074060889a803b00fc5e2801d1132227c3778b3d0a8a21f400288a3055a0ff401c8381013e016c01b8c7d147a1ae45ed8c1d0002194c06b8afd02c2055458882f5017e032c01d827909f2010c02580570cba0114557871301f20fe41ac404985be0c4c104404584a6081c1018239114a302c25c8c3f0105010e451865302b6055426583fd055a010c2d28478807f151443e800511460ab41fe803900b6030444d865302aa19c201cc545000a00e4060889a8073228c02685250ca500de00288a310fa0ff401882ad0a8a12fc168841f062614443088487054a11e419c8351069a01d4452852b10ce01f444f865d0302019c2a9401d8a8a21f4002803f00920074332889e803b228c15680370b4a226c265804f0212056c23f803902c600740dc403991460ff40578039008a0262024c0050d16226c332889e807f1514002887d11460ab401b803f1146226c26581550d8211f423f801d00e5010e45182ad009a114a01fc665113d00c643e80050a8a157c40288a70062030444d403786a20dfa018c8a3113e0ab41aa816303fe056c28f8235031606fa015c02b114d005e05f85b30c26182c24240138b7e1acc047400f98fa1c4c60e800e80170ce40054005987e229c59e80c11136000457e8ac3042e031c0a685b306b20d140e4825310fa30746458545002e31f41838637029622845e283e90e5a0d04009803102fa129c05c8215083e06642c483570a6a0c3c03e869b000a024c11080a10bda00dc253889f12a61bf414d866f0cda205c3af863b0f5e172a01bcc0b01921604340818300e216f432a8c2100a216bc38f85cf0eaa02d45ec40318182226c0008afd167a2b0c10b80c7029a0d142d98359002e18dc5e2834111420fa463e8c3f114e072443e8c1d0a8a00c419d802d17b21c4c05085ed004a1a042c0846901da30342e78005012500c6060889b00022bf459e8ac3042e031c0a683450b660d6400b8637178a0d0463e8c3f039221f445280050126034a016c00104a6021410182ad07fa153c329828f031a185a002c0c11136031c31b88a10e5a001444f8253155e2b0c4a9846f04ea28fc514834f0ade01ec372817f037e041c38580aa8027000457e8c1d06de004c0aa84910466023c5888bd90af21c4c27d800f8b9e03b402185ed001e009200bc89f12a619bc3368007018e19ac45384470182226c12988a5010a0f7c06640158c1202ea003c63b0a59001644f8c3f114e2cf4060889b00022bf45618217018e05342d98359068a07241298aaf10fa151406280050be2192c44c8a3f006211bc04984cd000e111c00a854510fa2cf4060889b018e000457e8ac3042e05342d98359114e30fc44f80c5000a17c444c8031155e28fc23781c901260d1426680070be6254c00681be802b229404283df0bce12840898173028a19ac0674007839200041298afd183a31f431b88a1178a0fa411080970166034c19d808507be0ce433184a10142044c5888173061e17b43aa81550e3e0094329806c800b031461f88a7167a030444d800115fa2b0c10b80c7029a16cc1ac83450392094c557887d183a1514514827501261334002889f018a229c4a987fb000e119c1b58739114a10b4006879d037d001e45384470182226c06380c504a6254c450872d000e02141ef80e501a219ac0664007913e15144a9887d01820314453844711421cb400a88990bee229400681be800b31f431b88a1178a0fa43968221012e)))) (q (q (ReplayFast.packedGroup 5 0x431b8bc515fa2abc32d80bf006a2cf413c825318fa072404386650cd619bc41081bf1586053403683f10b66008c1ac80930682020c0708343011601440174023947e11bc0118ac28037227c1298044801f01641a185ed00a2023a005c89f04a6011400e88a7113e01d4000808504a6198c44e80050066052c31b88a1178a149c1d28821001622740028031074a016c0008253010a08041ef85a1049a00b401380ee801700c461f804f00b6157c588820107be2bf4557865b017e00d459e827900960d74026819f0036002c1b7824911462f64309802d07d21cb433284f906b200dc0a6800f113e1b4c015400f856615e422584fb0b0a039403d800e8097229c44f8075003a000404282530cc6227400283a500b6157c0a58527040218dc450819102920afc23085a1049a0a6c016802680671e943d7842e80631e9c3d9842e805b02f444c8049037d009e00283a5010a094c018881f102a1d7a00ec8a70002094c0a588a5002a02142d886630a4e0f9403c820103b2227403280050c5a169c2274019913e0004332889a802f227458981e4802b22940428253113e00b444f8665004e016c00288a50132229c1e08295113e01d4293814b04a6021444d80010cc6080400a80bd113201140df872900910056452808501320054453862d04a6052c293889b00020804032866316222bf403f8ac3113e009c61f830719160f0414a829b07be0d2c5e28c7d167a0244606802b0dde226451f81130d7202a41878173002e15e4005835909f6228c5ec801d0e26173c1f48018805b227433180010cca226a015c89b0a6a094c0a58527010a0004100866300b6001444f80750cd6205440f865d008a012c0df85c508761ca40cf800b0932228c2e882b2804f2294042825300c2226c01380010cc5009e58888a50132229c1e08295010a18b4293814b04a6226c000820100ca14d4013802b004e22940428099002a229c31682530296149c44d8001040201942d88afd167a0d2c5e2808104f22b0c588889f005a30fc1e0829501220d74337806307be18ac05e81130065018e44c8a3d0dde01a435c80a902fe078c00b857900fa0232015c02b00d205fc0cc402b913202f401540618cca227a013c8a50132005445382530296226c59e834b178a020413c8ac31622227c61f83c1052a0f7c03a80c5005603144528527010a00041008afd16221bbc2f88a29004e08f4030830f0e52005c2bc8077011900ce412866b059e01ba015c89b002a229404c88a707820a54042862d04a6052c29380010402019457e807f158630fc1ef834b178a31f459e8091181a226451f81130d7202a41878173077a) (ReplayFast.packedGroup 4 0x5402a86b50025000e44d8001913e0004129814b0012076416d889d0416000c260817d094e107c2e980a70051000e44f800905b62cf4557800115fa007c00b8c7d113e002461f800b1816000431b8bc515fa2abc32d80bf006a2cf413c82db0d2a0d641a0801d03b22274119820b00060fdc06480590bda032c06b802517b2003a00bca3d01f2005a007c01b0d01000e0008afd0cb602fc01a82790d2a0d641a0889d003e28f407c8017000500260058c0b113e00740008637178a2bf4557865b017e00d459e8279114231f4007889d0d2a08cc1ac83410cca053400b8021113e19b400e866f00da000412980450cd6003c44e814b0982129c20f88210012172c227855708e601c402e805f01460752010c023000500262538253029605f40cc81c7049e155c45381af004200f4206800903f6174c155809c8007035c61f8002804703241fb8c3f00b217b406b802511462f6434083e90037173c2d78046801f002c44f801d18fa006c0138005074a30fc027805b000218dc5e28253029619943378821103e20540df8ac3029a01b421780390a56154c482800f00920fc427987ad0f6204d2007c00115fa2abc32d80bf006a2cf413c85b306b20d0460581c90046024c064808307ee03840074027913e007400283a5187e013c02d800b1816)) (q (ReplayFast.packedGroup 3 0x19c00240138cde227a006c00d08fd00060af8000802319b444f400f8cba227a005c0090016227a006c5430001001e44f8005000600fc0034009801a002444d400d80020cc400088a70276014c0c0865d113d000e001889e800b006400288a48013199444f400580760006000889f00220034007889f113a0b6c00280950b4e002445388a507be0624042825301990046332889a801f002444e8005113e0b6c41083a48003003444f80010cca226a004c89f113a0024001400d8cba227a001c6650cba000a005c0411136002c32e8000801700540058055002a1ad4277800903b20044021400b8a5a003402b81be8013) (q (ReplayFast.packedGroup 1 0x19ac0088013029600140078088800b001c0048005055e003200ac89b002a2282005c665113d002600583768007002444f8073000500560078636800b) (ReplayFast.packedGroup 0 0x16226c00080150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000080000000000000400a0008000000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000080000000000000400a0008000000420200020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000080000000000000400a0008000000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 87, 101, 103, 114, 171, 218, 230, 235, 250] 0x4000840040000000000080000000000000400a0008000000420200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)

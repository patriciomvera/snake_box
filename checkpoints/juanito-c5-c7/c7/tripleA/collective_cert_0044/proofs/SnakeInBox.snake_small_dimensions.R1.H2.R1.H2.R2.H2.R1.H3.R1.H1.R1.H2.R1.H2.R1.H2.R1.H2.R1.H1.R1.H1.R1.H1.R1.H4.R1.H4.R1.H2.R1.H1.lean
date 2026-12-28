import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x124818)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12fe584ae)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1025fd260)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x158900)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xed5d3254)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x1546a1540)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x118e2a26c)) (leaf 0x1be36c698cb)) (.fork (leaf 0x19226444885) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x12781e)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13f6774ec)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10d613266)) (leaf 0x1e234466851)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xf75e73cc)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1706d929e)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x124e42482)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x16e2644b893) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 46 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 20 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 54 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 33 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xdcdb224a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x134e624c2)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x108e0a412)) (leaf 0x1ba344668cb)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1fa3ec5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12c8a8)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1626bd296)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11ee3646a)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xe75c738c)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x14585a)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11361f26a)) (leaf 0x1c23646b899)) (.fork (leaf 0x12621c42883) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xfc5f125c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x154878)) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x12a64d498)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 12 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 25 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 31 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 15 6 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12589a)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13e8cc)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x105603404)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x2bf)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xf05d93b0)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x15b6af55c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11c63126e)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x128820)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x145683286)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10fe18268)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x12e8ac)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x152874)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x128649490)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2644b817) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 24 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(start h 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 18 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 48 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 34 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xdf5b724c)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1408d0)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x10ae0e41a)) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1d43685d) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xf55e3258)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1696cb29a)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121e3c272)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13a2644a885) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xea5cd252)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x15069928c)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11562326a)) (leaf 0x1f236464899)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0xfedf625e)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1568fc)) (leaf 0xfe1ec1f83b))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12d653278)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a26c4981b) (leaf 0xd45a1340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 16 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 45 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd8daa248)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc214426849) (leaf 0x130e5a4b2)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x131832)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x2b7)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x12b826)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1576a754c)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11a62d26e)) (leaf 0x1b634c6589b)) (.fork (leaf 0x19623c4688b) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0xe2dbe24e)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x14267d284)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10e615266)) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf85e93d0)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x173ee02a0)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x126e46274)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b887) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 11 5 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 47 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 14 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 20 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12681c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13766727e)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021f43a86d) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda19431825) (leaf 0x165ec4298)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11fe3846e)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a62cc49883) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1298a2)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x14d69328a)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11462126a)) (leaf 0x1f23646a899)) (.fork (leaf 0x14621441803) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x12f82e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x10716d) (leaf 0x1558fa)) (leaf 0x720d414825))) (.fork (.fork (.fork (leaf 0x19214424809) (leaf 0x12c651278)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13e2744d893) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 44 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [18, 20, 26, 28] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xdbdb024a)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x133e604be)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x107607262)) (leaf 0x1d63346588b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xf15db3b4)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x15eeb6294)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11de34466)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xe5dc4386)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1448d8)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x111e1c268)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xfb5ef25c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x153876)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12964b494)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22844c897) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 12 4 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 18 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 49 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 15 3 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xe05b924c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13be70280)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10c611266)) (leaf 0x1e2344678c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x16ced229c)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x13a844)) (leaf 0x1c236450861)) (.fork (leaf 0x16a2644a885) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12a8a4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x15369f28e)) (leaf 0x1fa3745e87d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x116e2626c)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13222443885) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x130830)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x15787e)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x13d84a)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1762744d81b) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 13 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 53 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 46 5 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xd7da8248)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1306594b0)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1035ff260)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x106a0b) (leaf 0x2b3)) (leaf 0x1021fc3085f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xee5d5254)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x156ea6290)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1378be)) (leaf 0x1be36c6989b)) (.fork (leaf 0x19226444809) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe1dbc24e)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1428d4)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10de14266)) (leaf 0x1ae35469853)) (.fork (leaf 0x1fe2043f87b) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf7de83ce)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xd219424829) (leaf 0x150870)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x125e44274)) (leaf 0x1ea394718c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(start h 1 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 47 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 14 2 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 20 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xdd5b324a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x13f8ce)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0xf3de0258)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14c8e8)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f63746c)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xe7dc838e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x14c69128a)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x113e2026a)) (leaf 0x1f23646b899)) (.fork (leaf 0x14624c42883) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xfcdf225c)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x181efc2a8)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x13c8c8)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 12 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 44 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xdb5af24a)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13365f4bc)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x106605262)) (leaf 0x1b63346588b)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1b23244c889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xf0dda3b2)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14a8e4)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11d633270)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a27446885) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xe55c3250)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x146685286)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x110e1a268)) (leaf 0x1ea35469895)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xfadee25c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x17a6ed2a4)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x128e4a492)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 12 3 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 37 4 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 18 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 15 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xdfdb824c)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13ae6e280)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1338b6)) (leaf 0x1de33c6388f)) (.fork (leaf 0x1fa1f43685d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf5de4258)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14e8ec)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x122e3e272)) (leaf 0x1c237c6c861)) (.fork (leaf 0x1aa2744c895) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xeb5cf252)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x14785e)) (leaf 0x1fa3d45e87d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13683c)) (leaf 0x1b23244c859)) (.fork (leaf 0x12e23c44887) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0xffdf825e)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x188f0a2ac)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12de54278)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13a26c4581b) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 22 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xd9dac248)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xc214424811) (leaf 0x13165b4b4)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x104e02262)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x2bb)) (leaf 0x1021fc3e87b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xefdd8256)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x157ea854e)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11b62f26e)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13a23445885) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xe3dc024e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x143856)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1348b8)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf8dea3d2)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x176ee62a2)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13b8c6)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 11 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(start h 5 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 18 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 47 7 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 20 6 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xdedb624c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13866927e)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1fa2043e875) (leaf 0x1fa3b46e8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14d8ea)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x120e3a272)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13225449885) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe95cb252)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1468dc)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x114e2226a)) (leaf 0x1c236464899)) (.fork (leaf 0x3105209411821441004) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xfddf425e)) (leaf 0x1822fc5e8b1)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1857032aa)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12ce52278)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4988b) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 32 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 16 3 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 22 2 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 35 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xdc5b124a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1346614c0)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x108609264)) (leaf 0x19a32c4584b)) (.fork (leaf 0x1021f43d86d) (leaf 0x1822f45089d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xf1ddc3b6)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14b8e6)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11e635468)) (leaf 0x1c23746689d)) (.fork (leaf 0x1a625c4a893) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe6dc6250)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x14968b288)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1358ba)) (leaf 0x1be35c69897)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfbdf025c)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x17def42a6)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x129e4c496)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22844c895) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 12 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 25 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 18 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 31 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xe0dba24c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13e6754e8)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10ce12266)) (leaf 0x1e2384688cd)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xf6de625a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14f8ee)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x124641274)) (leaf 0x1ca38c51863)) (.fork (leaf 0x13e2644b893) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xecdd2254)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x153ea053e)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x117e2826c)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13224444885) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1015fb260)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x108175) (leaf 0x18c7112ae)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12f65727a)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x17626c4981b) (leaf 0xd65a5246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 13 7 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 46 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 23 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd75a7248)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13065927a)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x102dfe260)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x18ff182b0)) (leaf 0x1021f43085d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xeddd4254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x1488e0)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x13783e)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13222442809) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x12789e)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x142854)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10d613424)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf7de825a)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1706d95b0)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x125643274)) (leaf 0x1d2394718a5)) (.fork (leaf 0x13225c49817) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 11 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [46, 48, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 54 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xdcdb2362)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x13f84e)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10960b264)) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1fe3ec5f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf35df258)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x14c868)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f637270)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a626c4b893) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xe7dc8250)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1458da)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x11361f43c)) (leaf 0x1b235c64899)) (.fork (leaf 0x12622c42883) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xfc5f13e0)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1816fb2a8)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x13c848)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 12 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 19 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 15 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xdadae24a)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13365f27c)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x105e04262)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x63e)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xf0dda256)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x14a864)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x138840)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a27446885) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1288a0)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x145e84286)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x110619268)) (leaf 0x1ea354698c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xfa5ed25c)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1528f4)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x128e4a276)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1422644b895) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 12 2 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(finish h)⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 21 2 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xdf5b736c)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13a66d280)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x133836)) (leaf 0x1de33c6588f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xf55e33c4)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14e86c)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12263d272)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x16a2744c895) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xeadce252)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x150e9a28c)) (leaf 0x1fa3d46e8bd))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x115623444)) (leaf 0x1f236464859)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0xff5f725e)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1887092ac)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12d6534a4)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1b62744d88b) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 19 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 45 7 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(inc h 22 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xd95ab248)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13165b27a)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1318b2)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x2b9)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x12b8a6)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1c220430851) (leaf 0x157ea8290)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11ae2e26e)) (leaf 0x1f636c6989b)) (.fork (leaf 0x19626c4788b) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0xe35bf24e)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x142e7e284)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10e615428)) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1ec3785f) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf8dea25a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x151872)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x13b846)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ae2644b887) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xde5b524c)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x137e6827e)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10a60d264)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021f43a85d) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xf45e13c0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xea19431845) (leaf 0x14d86a)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x139842)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x13a2644a893) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xe8dca252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x14685c)) (leaf 0x1fa3ec7a8bd))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x114621440)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x18a22442805) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x12f8ae)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x184f022aa)) (leaf 0x720dc14827))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12c6514a0)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 13 2 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 19 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 16 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 66 [68, 98, 2] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 35 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xdbdb035e)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13466127c)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1328b4)) (leaf 0x1d63346584b)) (.fork (leaf 0x1021f43d875) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xf1ddc256)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x14b866)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x11e635270)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x11e22c4380f) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xe65c5250)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x148e8a288)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x13583a)) (leaf 0x1b235c69897)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfb5ef3dc)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1538f6)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x129e4c276)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1b22644b889) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 12 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 18 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 15 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xe05b9370)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13be704de)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x10c611420)) (leaf 0x1e2344668c9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x14f86e)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x13a8c4)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1aa2644a885) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xec5d1254)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1c22043085f) (leaf 0x153ea028e)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11762726c)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19226444887) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1308b0)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x105175) (leaf 0x1578fe)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0x19a1442680d) (leaf 0x13d8ca)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1b62744d81b) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 17 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 48 [47, 64, 112] (by decide)),(inc h 46 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xd85a9248)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x130e5a27a)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x103e00260)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x2b5)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xeedd63aa)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x1576a7290)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x119e2c26e)) (leaf 0x1f636c698cb)) (.fork (leaf 0x13623c4688b) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0xe25bd24e)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x141e7c284)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10de14426)) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fe2043f83f) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xf85e925a)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1736df2a0)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x126645274)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 11 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 14 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 41 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0xdd5b3364)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x136e6627e)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x109e0c264)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1e23a4688c9)))) (.fork (.fork (.fork (.fork (leaf 0x108121) (leaf 0xf3de03be)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xda19431845) (leaf 0x1656c3298)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11fe38270)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc4d893) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x129822)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x14ce9228a)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x113e2043e)) (leaf 0x1b235464899)) (.fork (leaf 0x12621441803) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x10616d) (leaf 0x15587a)) (leaf 0x620b414825))) (.fork (.fork (.fork (leaf 0x1921a428849) (leaf 0x12be50278)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 3 (by decide)),(prev h 19 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 44 6 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xdb5af35c)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x133e6027c)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x106e06262)) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf15db256)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x15e6b5294)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x11de34270)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a2344280d) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe5dc4250)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x144858)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xfadee3da)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x17aeee2a4)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12964b276)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1b22644b895) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 12 3 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 15 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xdfdb836e)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13b66f280)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x10be10266)) (leaf 0x1e2344678cd)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xf5de43c6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x16c6d129c)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12363f272)) (leaf 0x1c237468861)) (.fork (leaf 0x13a2644a815) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12a824)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1478de)) (leaf 0x1fa3b45e87d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11662526c)) (leaf 0x1f23644c859)) (.fork (leaf 0x14e23c44887) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1005f925e)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x188f0a612)) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0xda13425845) (leaf 0x12de544a6)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 19 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 22 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x12581a)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x13e84c)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x105603262)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x2bd)) (leaf 0x13225444885)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xf05d9256)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x15aeae55a)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11be3026e)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x19a2744688b) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xe45c124e)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1438d6)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10f617268)) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xf95eb3d4)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1776e72a2)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x128649276)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e2644b817) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(start h 6 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 48 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 14 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 27 2 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 20 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xdedb636a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x140850)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10ae0e264)) (leaf 0x1de3446788f)) (.fork (leaf 0x1fa2043e86d) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf4de23c2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x168eca29a)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12163b272)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x16a2644a893) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe9dcc252)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x14fe9828c)) (leaf 0x1fa3ec5e87d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x114e22442)) (leaf 0x1f23846c899)) (.fork (leaf 0x3105209411021441004) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xfe5f525e)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15687c)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12ce524a2)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1762744d893) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 13 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 16 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xdc5b1360)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x134e6227c)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x108e0a264)) (leaf 0x1a2334658c5)) (.fork (leaf 0x1fa2043e87b) (leaf 0x1822fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf25dd3b8)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x161ebc296)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11ee36270)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1a626c4a893) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xe75c7250)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x149e8c288)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x112e1e26a)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021fc3e861) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xfbdf03de)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x17e6f52a6)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x12a64d276)) (leaf 0x1f23c474869)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 12 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 18 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 15 6 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 28 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xe0dba372)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13ee764ea)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10ce12422)) (leaf 0x1e234466891)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x16fed829e)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x124e42274)) (leaf 0x1d638c51863)) (.fork (leaf 0x13225c49887) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xecdd23a2)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x1546a128e)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11862926c)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15226444885) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x101dfc260)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x18c711620)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12fe5827a)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 13 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 54 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 17 3 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 46 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a417c4c8798fa01841ef83810d353216313864699071acc640c6350c9131ee1468b5905212c6635481bb041207aa61fca23187e289261ec8e9187a23aa638cc6d104631c458c4c6d98d231b463d4c7198da31c43fd4c6998fe31a43ed4c6d98d231b43ef4c7f8fa61f5463ec3b70d3931ee3fb8801101131a66348b210f9531a66348c390f7531a66328c690f55319663c8c650f3131e63c8879318eb0e5c021869a98e731bc639887498df219c621886898e731cc6388c6d10c6214c4008c6f10161fe43fd87eb0fba1f541e9869c98df319c6398c6518d230e46368b2110c62004432884d18ee20e44108c6f0f321eac63a87bb0f961f7a63bc85310a21b8c4144c7598ca31a461c8b2110a62084411881110121fdc63787990f561eec3e587db08021f52637c81110a6100c3c94c7398ce31cc4274c67908230ec4214c7398e631b4638883d107e20a463387dd0ff62c644108c6b901e1b7c4084b199002202a633c8290fa61b743ea4c7198da31c43f14c6d98da2c843e64c6d98da30e43de4c6d98d231b43d64c7398ca31ca634cc6518d21e6a632cc6518c61e1a632cc65186a31843b887730ed21dac3ad87470e821b243a14c7398e631a46368c71164230e4413880110162094408879b0f5a1ef43e687e30ff61f743ef87d50f961eec3d58799080e1e4a638cc7116421f3a638cc7118721efa638cc6d18e21eba636cc6918da1e7a634cc6918c61e22634cc6518d21dda632cc3518ca1d7261ac755186a1d5a639cc7310022032639cc7318da31c45908c3918c631943fe87ff0fd21fac63387890f3e1ebc3df87cf0fc21f8c3ea87cd0f7a1eb43cd878716321d743b8876b07aa1a7258cc75516321d5a633cc6918ca1dd43bb876b0eba2e9c3ab4c7398e62c8461c8c7118da318c6348c6518c21f943f387d30f9e1efc3d7879d0f3e1e443c487750eee1da43af80110e821d1a636cc6318da1e2a631c77f186e1e02639cb2118e61f42590c7c318821f12639cc3918e61f0261cc7b318721ed2639cc7118e61ec2638cc7118da1e843d187910f161dfc590878098e731cc63887a498e731cc631878e98e731cc633877c98e731cc635876698e731cc637875298e72c44587873e98e3318c636878c98c7319c631877a98cf31ac633876498d731bc635875098df2c3c586873c98db318c634877898c7319c631876298cf31ac633874e98d72c34585873a98d3318c632876098c7319c631874c98cf2c2c584873898cb318c630874a98c72c24583873698c32c1c582873498bb31745674c5f959a31763578aca98a331444db4c5b98a226d262ccc511365315e62889b098ab31444d74c53935a314635289aa989f0024385800a989b0024384800a98970024383800a989300143808006988f001437f8006988b001437e800698870024372800a9883001436d8006987f000436c8002987b000436b80029877000436a8002987300043698002986f00043678002986b0004365800298671ac435386c298631abc35286c0985f1a9c35886be985b1a9435786bc985717ac0054c298bd2002a613c5e7001530962f2800a984717440054c218b9e002a60fc5cd001530762e5800a9837171c0054c198b8a002a60bc5c3001530562e0800a9827002c2df80089823002c2de8008981f162c0034c0d8b12001a605c587000d30262c28006980f160c0034c058b02001a601c57f000d30062be800697ff15ec0034bfd8af2001a5fdc55f000d2fe62ae800697ef156c0034bf58ab2001a5f9c555000d2fc62a9800697df15440034bed8a9e001a5f5c54d000d2fa6003854b00092f9e003854900092f96003854700092f8e003854500092f8629a800297bf14cc0014bdd8a62000a5edc52f00052f6623a800297af11cc0014bd5888e002a5e9c44500152f46221800a979f11040054bcd887e002a5e5c43d00152f2621d800a978f10e40054bc58856000a5e1c42900052f062138002977f0ea40034bbd874e001a5ddc3a5000d2ee61d18006976f0e840034bb5873e001a5d9c39d000d2ec6001839b00012ebe1c58002975b0e240014bab870e000a5d4c37700052e9e1ba8002974b0b540044ba385a600225d0c2d100112e7e1678008973b0b340044b9b859600225ccc2c900112e5e1638008972b0afc0044b93857a00225c8c2bb00112e3e15c8008971b0adc0044b8b856a00225c4c2b300112e1e1588008970b0abc0044b83855600225c0c2a900112dfe153800896fb0a940044b7b854600225bcc0090542002a5bbc009053e002a5bac009053a002a5b9c0090536002a5b8c0090532002a5b7c23b00092db611c800496d708dc0024b69846a00125b3c22b00092d96114800496c7089c0024b61844a00125afc22300092d76110800496b7087c0024b59843a00125abc21900092d5610b800496a708540024b51800a084c0034b4f800a08440034b4d840a00025a5c13700012d2609a8000968f04cc0004b45826200025a1c0b100112d060578008967f02b40044b3d8156002259dc0a900112ce604d8000966f02640004b3580b60012599c05900092cc602b8004965f01540024b2d80a60012595c05100092ca60278004964f01340004b2580960002591c03100012c860178000963f00b40004b1d8056000258dc01f00012c6600e8000962f006c0004b158032) (ReplayFast.packedGroup 6 0x2b4c72486290d6939a656c8da115b5399e0ba86e902e539960ca813f02e9398e124824b1bc939860a381729cbf0eb46174d3382e634cc3234e5d8d5a176c3104e5b96de30b272cc4590d7533ee67d863519b5395e07280dd0d7139564dc85011375394e34f8b6316c20622728c4ad0d3d393e6248c2e9c9b12240a8869e9c972bec57e4e4995a20bdc5694e478d6a169c6f24e4583521a82721cb33185939061f1869c9c7f1a7c63e83d302e612b424a814b0d4138f606b80d30d7138ee0ea86b89c6f065471b4e39817e0bcc71bcdd101fd38d606c80e91861365e1058d969c670b746184e3182e205e417a8143185938be35685dd1c1d387670e86b69c5b032c01e812c9c571fa41e787ea9c5304b4368812a9c4f2224229888a9c4b1ab470b8e0e9c471aac29487250a4d388611f82431859387e12e8dfa9c3b18d47064e1b8d061ad270cc63f1c19385e2ef86b29c2b318c63c4e13829205ca708c3c90d75383e30f86ac9c1b1a5435b4d158a0a3452705c13f032a36ea704c0bf032a05da703c6b9004203f2702c9b90a1226ea701c9cb139a073c0ec86b89c0304e435c4dff827e06540bc4dfd9bf208f41208dd9185a37ee117828e9bf30a4414682311bb136ae6d58de69bd337a46f14df78d4237546168149034537d602e80631bb136ae10786ad1b561aa26f9c3c1079a30ba6f8c6350d3137be11782311ba937b634b86b69bd7051c05b81729bd31aac389852c9bcf18743564de58cfa1ad26f1c5290d55378634886b69bbf0f8434e4dbf89f21c7427a4dc99b9236fa6eec67f0d69376e26d84e30d4204fc34f4dd984a209646164dd7895e1a7a6b0c35f1ac1375603780751859374e359856f19f6192a6e8c0e101aa30c26e7c33b0d6932563518c9509ed373609f81769b97144428c86ba9b9306c426e86a09b8f1aac5fe8c050a5937161ef8cdd070a1aa26e1c6a3099610bc27b4dc1836e1a8c6dfc4e50d3d36f62b18567185d350e03d8d43185936ee05f81789b73036c06f86b89b6f13046dac4db09ed36ce0d386a09b631a7c0a881909b5f07fc3554dad972a30c26d5c61f0e4e18726c7c2e305c2363c30c4da99b520c6435b4da98cae198c35a83150d41369e35985dd19f619326d2c2010d55367e6cf86c71921368e32686b29b4333ec3594d9f8d362cac59880149b3b0f9c34e4b5596aa2da45958c2c9b371acc2b98d829b33191c3594d978a821aaa6cac18f0d3d364e0d386a09b2311ec24080c10249363e29e86aa9b1b1adc31a84e30d29362e35582091b1306ec0ff4d87883e1c4420e4d85824a04b459d8b9b1861360e35985db0c8d3606225848b093535fe0f586a89afb107c38b84229af70b8419d4d798c0217f46194d77831a1a7a6bac6a31ae711ec2794d718c0a17fc6194d6f8d6a08f4184835f067935b60c5869e990332043594d659aca29426b1cd63153d35ae6b28a529ad3359452a4d679ac62a826b2ca4d188e293a6b1ca9b189a2a726b0c251047a0a4a690cd2114c9357e6908a669abb34845344d5b94ea099453b4d59827a11f40804d578482086a6aac6a306be1ab435b847d1aa7138c27a4d5198960ab26a7c3fb0b2610726a6c4db09f1352e23e86189a9312ec3504d4783261a7a6a2c5ab0b521ad412686aa9a870fe403e86a09a831a8c21784f29a7f189c3178d3d866e1ad269dc30b067534e6351843109e534de0f786a89a6b17742ef80fa9a6718a417b86b49a63334c3238c1f0bae30ca697c6a31a5b138c27c4b5b8d6e2d645ad8358990b32143594d2b867a1ad2694c3390d69349e21784d309e5349608882d9024d348e2c78599185d34865308c4914c533862348ce0972f2e5c5cf812a9a3f2e645d1812a9a3b04fc0bd4d1b8c961aca612c61b0c3230846128c329a33164c2d18c2e9a2f02e406a81009a2b18942d085569a271a4c35b4d11807a1a6a684cc4b0bea3422687c6b70d1e301c34a4d0d971e30c2685c20f0d5a17cc30c4d098a0e1722683c38d0845341630d86ac9a072fe46174d018b5a30ba67fc1b1192533f61b8869a99f718f431b869f06021ada67cc30b067933de12283990d5533d635a86270d0133ce34086b499e3091c1484cef861a198c35b4ced825633ae0858111186133a604281990259339e02286aa99cb1a741e083af07c9338e1ad86b699c311ac0868c33189a30c266fc6ad0c02174c30f4cdd8d3a008c014869b07720f7a66dc3590d6d33663518c9509e5335e0518cd589e61a8a669c64b0d6533460f886a8999f2c0c5894c3f987e28b2666cc3f1455332e61f8a28999330fc5134c3d987a23da663cc3d11e9331661e88f2998730f44784cc1987a23ba65fcc3d11d931ce639888698df31bc4394cbd98de21c265dcc6f10dd32e6637886c996f31bc4354c6798ce213265acc67109532ce63388489963319c4234caf98ce2112638cc71107532b6638883898db31b440f4cab98da2072634cc690fe932a663487f298ff31fc3ec4ca798fe1f5a590cb210f91329659087c6987330e43dc4ca398721eda632cc650f5131e663c8796994331e43ca4c6398c61e1264fcc630f0530d661a875a993b30d43ac4c6198c21d2264dcc610e8d32665828732992f1ac43324c95886e1a72649c4f90d45324600b869a991f120c2478c8d83221a7a645c6b30c4e1932644c6af0d66)) (q (ReplayFast.packedGroup 6 0x26a46284ee5934e314262dc9a518b539e64d18c5a98b3268462c4ee3933e316262bc99d18ad31564cd8c569d9f3b3c62a4c53932e3152651cca318a53b3e65189989da325cc7684ecd92e23b42769c96f1da53aee4b68ed29dab25ac76a4d6592d23b52773c9671dcd3ba64b28ee69ad735ac7744ee192c23ba2651cca31dc135ae65189629daf252c76b4d6992923b5a76cc9471db134864a28ed89db7250c76d4d5f92823b6a776c93f1dd93bbe49e8eec9abb35747774eeb92723bba651cca31dd5357649d8ca39946247273ac9211947328c4864ec79946244261ec8e518793b164738c3c998f238c6634d6391c2331a662c8df1989359e46e8cc49987236c6614cc191b2330a738ce71198139ee46a8cc09947328c73d4e7191ae328e65188bc9d832304651cca3114539be4538ca39946223275fc8911947328c43d4cb9994621fa65ec85d197932ee42d8cba9c93392465c4cb790ae32e2651cca3196d39266518858996b20dc65a4eb7906a32d2659c833196532c64188cb29cd339a46584caf905a32c2651cca3195d39a64178ca39946204a633cca3102d31a66348c66995332a46334ca39006328c3f64e1599461fc261acc351c29333e5808cce993b1cbc64e4eb58e62327262ecc5d1d69317e62f8e6898bb317475b4c5f98be3922761cec31d7d39ce7398e6e9d873b0c7604e739ce639c2761cec31acd39ce7398d629d872a447614e73951e39ca764cec91d893b2e7658ec69cef39dc73a4ec99d923572765cecb1abd39de73b8d209d933b2452f4ecb9d96297273bce7714b53b267648d689d973b2c6b54e779cee3592764ca411d913b2e51f8eca9cef28f473b4c53932a314a768ced11d753b4e7698ecc9dab3b547674ee79dce3b8a774cee91cf13b86770895f1dc93bae49b8eea987b30f475e4cc7998e3b72662ccc51dbd330e6618ef0998333047794e7b9cf6234c65f4cb790aa32da657c82b195d31966328c7e9947328c6534c6598ca2c82651cca3194931966328c389947328c3d38ca10eda327a64ecc9d19321d12736cda91cd93a761198e9d0d513d5e31482f70d693d5657f8b01199d37166e2869c984b30943564d319a621aca656c3b31959339e2fc8ce69a97352c3564d158bb61ab26dbcdb70d4531166228d149aaf31146ab4f5398ea011a6dfcdbf0d453d460d586a09e9f06943504f4d988602ca7a5c1890d3d3d261aa86b69e8f13dc3514f458c421ab27a1c4f50d453d0625b86a09e7f12e43504f3d83da1aa279dc68f0d6d3ce600a869a9e6f12a434f4f358c921aca799c4bd0d413cc6258869e9e5f12bc34f4f2d89561a7a795c67b0d69322664486b49e53149c3554f27989e17b261dcc3b01393c96623822c9e470d5c35b4f2183461a8278fc3530d6d3c761ae86b69e3714ac3554f198a5a1aaa78bc50d0d513c561b6869a9e270cfc35a4f1186e61a6a787c3df0d393c3610186aa9e17311410d4f0987ca1a72783c0130d35308e28586a8985330a46114ce1822a3382782c145092a1a7a781c6a3099610c427b4f0187061a7277fc6b30c563bf62eb8da29df7180c35d4ef98a4a1aaa677cda919de1a8277bcc450aad2f3630386090d75308e6118bcc9deb31341604c35986a1dba73dce7b11f93bce73d88fe9de339ec4804eef929a2542776c94d12a53bae4a6894e9dd325d44bc4ee792ea25ea772c97512ed39e673c89889dc739e44c54ee19cf2261a73bce77148d39d673a8a6e9ce739cc54b4e719ce22a9a737ce6f155d39267248ad49cd339a456e4e6b9cd62baa76fce7b12053b7673d89049db725344aa4ed9929a255a76bc94d12b13b564ba897c9da725d44bf4ed192ea2602767ce7913193b3673c898e9d9739dc5244ec99cee292a763ce7514e13b1673a8a729d8739cc54c4ec19ce22aa275fce6f15613af673d89069d7739e44c84eb99cd62bb2637cc6f11093ade7248ad69d6b39a456f4c7398e6227a759ce0d04ca1a62758c6b30ade192a757c2eb05da30c2673c5fb0bee339c0924ead807a3612755c04505c20492754cdd5034d3a9e17b86469d4b05c417b86469d471ab42fc847b0c313a8603181749d3f11442258c329c2f385c3564e9d8aea1a726a5c5dd1a953a6e2ee8e998c6a368a74bc6190d5932b663e83b1195a05c274ac5951be53a4e1bf869a9d2318d435b4e8b8b4e3a2a747cbd118653a3605e8e609d1717dc3424e898c6a1a4a5e6cbcd18653a1e2fb86aa9d0b1adc18586a09d072ee45dd8d489d0301746164e7f87de0fdc6174e7d889e3422638c14718e132b6065869a98e302ec0bb4c9b86de1a6a630c3df1bbe0ed46f94c778d3a0f7c1f385650ad22ee46174c6380f230b263ccdd90d6d319e400880698e731cc637cc6f18ce31a463f8b211872319463c8c63186a1dbc3b58c770d3600943b44c7798ce31a463f8b211872319463c8c63186a1dbc3b5869d07061da2633cc6718da20044034c6798ce218465a885f18ee20d261acc3518c23264398872f19361d04362874298cf319c6388cab1022203c65686df105139ee47c813d11f539e635189851b92260a73bca43188a291273aca6d1a8a29aa739ca9318962a52738caa50d5a385c5514e6f9556313c5564e6b9cd61a8473786b515d233bc5734e6f95ce2ba47358e6d8cbe1a82735cae91b522b9a724c6b315a2) (q (ReplayFast.packedGroup 6 0x27e281dc6351e5d40de1fd9036a0731ad479587211c353df662b89ef14123bc473a89eb140a3df281bcd4307e2311e6238c2ea06b174c7a250338ba640c631c8da2a05f00d401d86b8a05b06e46d7502388b6408a77dc36506c60d8477d8c32a0572d846ca50298ca230ca681c88b1c6a22227afc9d913da28247788a371ebe31fc5438b21146a3b7c5018a0513f627e44f481f313a630b44e681db139530266048d02a04f29d453b825504ba30b2812cfa901ed408e22a8c32a0432af47578abaa03f0fec1f88c2ea03b31d4210501b8d42051c80cc10b1c89402e1f4900aa02f3cdc5dd8f2e9c7738ec79e5015994a3d82809c11b1c8936c63558a11201e36c2808c3eb07e61aea807c9b9037a26ea806c8bb022622e2805c3ed0d7540260dd80411e0d401e32d85f119e540162ee86ac976f2edc5d98e5097f31a7c31d8bf91e6d36c64e18ef113b228dc4f68f5f140631fc76f8a87146a2c82647cc8f1b621a82801c4db1bb61a840d88c8ca00331f47874fff837235427fec46b08d230ca7fdc3b108353fe6095819f02ed3fde1c7842107da0fcc6174b1980462c627f2c5dd1fc93fd635b8dc11e913fce6e086b69fe31a7c0ca8313027e37340bc82f305ea37446a38c8d16522d9c6164fef8b2630242104fed898a39fc2114feb87621a6a7f4c7691e021daa7f3c9fb13f23f5428b83bd078e30ba7eac9fb13f23f5428986ba9ae32af46b88aba9fcb385c2ed8fdf19ba1aa27f1c88b01c622227f0c25f040e0a5a7efc0f70dd603f27cec2f11f3938ee0e68e3a9ee71aa479e8d7f03a23dca700c10f1c013f761dc83811e1d34062d78d009fb73c247ecc06b00ce30b27dbc2f71f6d2cce6cb8e969ca7394c5998c2c9b131aac0208d889d2731f40308e931e1d3f5e4088077101d3f564fd851d13f13f4e4e681d713953f466ca8b931a8d36266c486aa9f9f1adc35986351b1a18446d14fcd82e21bbc0b94bc997962f247994fcb97962f1c7974fa19f42383a681cbb91a053f262ed86a89f8f176c6414bcf979e3cda700c033024d36e62ee8e17017e06546dc8d3501fe00847004fc59cae03f26b6cdd11ad9326e34d8c9b0e263c427e1c6351ca13f066f9863b1ca13efe0ca8dcc9f7b05e407f8b3d1a19308e354838109fe308a7ddc14102ed3ee631a869e9cbf0eec72f4fb78cea34f270cc6111c313ed653a8f9314ed3ece05f8124983f366460f8d1a9f631acc2b88d829f5f1a7c12d8db91ca53e4e2d98f929f5b2d9c6a34fab817e3e427d4c2c5058630c27d3cabd0c162aea7d2cc311ba20b0c07e4fa38c5634262eb8d089f431cac6824f9f8b2230ba7cec1bf1e153e6e14986f705213e6629d86aa9e9735e46f34c299852375a7b5c6a90ae21aa427f85db07023daa72bce3d1cae30c2612cc251b452cce5998b2f1e953e5e78080fc9ee31a846778e851ee13e560e08c2c9f2716c46174f91832a05ea7c7ce0d0c863d127c6cb6d18593e2e1df8c2e9f13098413386b89f0f27ec28b89f89eff27744ec8f5b1efd3e162c886849f07174c7c0c6311b453dfe4f889ed140e280c7788f7d9dbe28dc51a8f5f16422a1c63f4e8589aa138c7424f7b820a30c27bcc30706223dde35b84db0d413dd63448f349ee72d5c6164f7189063cca7b7cc7d1c813c6e77c8f1b17d62ffc6174f6d80461a6a7b5c53b1845319609e8d590d9a03fa724c6b71b1a18446414f01804a3c0434d4cb98aca30ba75fc3910d7539c64f38a009d8f279c4fe4e75937e273a651cca313a9315e4df89d49dc33b8462b4c539dc2314a776c91f1dd93bae48f8eea9cf739ec4874d5d914a22fa737ce6f118935ae45288c49d9f21f44474cb790fa2252734ce69196d32be6578cb69d7b3af4651cca31d9e35ac6ae8e751d8e39c4760cec11cdf39bc75f8cb91c9239a66338e68986b30d46324ca9986a32a2634cc3518d13d8e61a8f629d7b30d475e4ca3986a328a767cc351d9d35ae61a8d6a9abb30d46ae4e75986a39d2763cc351d8d39c661a8e709d8330d47604e6f986a39ba75fcc351d7d32e661a8cb89c9330d47244e69986a39a2633cc3518cd385661a8e149ed319a43334f6785de01227b2c2ef05d131b618282fa98d331a46364f6398d2206270acc691c2932a66548f6298cb319440a4e159c2a206a7b1cc651035319e6328c669d733ae457b4f619d722bd262ecac318b932965608c5c9d873b0c55c4c7f98fe2ae2764cec9194932fe65f8ca49ebf3b2453f4f5d997e29fa61fca0d187d3bce5068ef29eb7282c7794f5993c227d264cc9df13e93b464f089f698a331444e44ee59dca272276bced71da13b3676b8ecc9ad335a47664c9f923224ba75bc919126130f64678c3c9d8b233c7624c7398e622da65acc73116932ae6558cb498db31b475b4e159c2a2012632cc651009328657c8afc993b1d0464e4c398e86327275ac7411d69329e3a18eb49ce739cc55b4ecb9d96329a652cecb15012c867658a7a9cef39dc53c4ca79cee29f2632cc650fdd31a66328c689c2b319470a4eb995ca3ae2735cae31cd531765648c5c98bf2b1c62f4ec3951a3b0a63fca8b1d853b2651d8ec8997f28e47644c3f944230fa779ca1f187d333650e8ccc9de3286c6664ccb9432332a76fca171995332650a8cc89dbb284c6644ebd9d7a2742651cca313813af665189bc98a3) (ReplayFast.packedGroup 6 0x44ee62790229e5f374471a8f2ea26b31d489a513997b21aea89bc13d19a944d66a28095083544ce4f2905513c535266a486a0a26337cc34f8e4f1ba2351a897c13d08f601147d9512d8d6a0b841228d3c9a93195426d8d48a1ab019486a4bc7978e1a72895c30b1c394496839912498131adc34f8fc30c6a3024689509d827a42741ca80c50d353dde18483131eed41661069058a253309c689503b81d2038481d51278c22343a892c6ad0a7a352a891cf991d2d448617086aaa0e741cc3564c3d9a8a42aa62ec69d0aca0f347844e739ce63172637cc6f1165430663788b098d331a48604bc7886e1a8a7f8c3111fe13ebe12b8fae9837306c5e3500389c6400a729cb6f1ca5319623e8c649e973d2c35650eda1da1aca6b9cd730d454386870869c966741cc5994f579eae30f2844c2db21113e867d086ac9f4711447d15041a0821a6a88fc30f068139367268e44a23b17dc7954bcb93d227ac5e589e4a2371a8c23e8dbe97eb2fd46d151198d4611f466a5117872a106a72ad0531caa1aaa88ac42f0766106a889cd8516fa0492888d0b5064a39b4679510f8d4610d4886c6a309aa3d1a885c18102f14426351843519a9441e21a8f0ea20b1adc6e08cdaa2071a8c2718f46a10b4214359510192123c144854d6d9ada1a7a600ccf518023caa87fcda11a353cc67ab862702ed2f2e4f190551ce92f1e6198bc717963cc287ec263187543ee34f8df31e5943e651a90d2a1ef128c79a4bcf8d3e18d45e78fc2a07740ec34f4c6380e2318a87acccd21a628d4879cedf1996412c4ff50f19bea37640a48e6698d71ad42c88c6aa1df0a54382828ca1db18cc2b28d1aa1d737cc79b50e99a26439e12e90e69f873f0c34f50e784aa3e4c6208c2c9e671a8432a8f329fb33f646894c119826304434f86352046375a872c69b018a00fc01181bb00c23c1a815cb632055438e3118d78a1c310bc1d88f0e96332c643544c73a16a31ca597cb2f18592f1e60d8bc71865437e34e83b51e122e9c78750dd97262e3c67150db832a34bc34f5091a1221ab286ccda1030a3cb2764cf5b140e3bc451b8a031dbe28d476489ff1dba28cc7658ec31512356c73b4d439022203c8288d430d41430e7398abe997732ec86150d79176119445c50d3946e3b2459090d2a01f0ed46175053a0a6403c34d50d580be30b2869ca8718fd2ece7878bb31bbd3e3602e80631f19434634e8ddf0e323902867c2e11a793e661708f990d5943361218e631bb239b467d4e4f8786393a865c6b30c4e43227ecc6531be5393e1e88e4f1fb1432635985e30ae23662863cd970d5938ce16b8e32a18b106c85d8422997b346420e4b9f96762e7a6abc2f51aad30f670b8d989d7b1ad47428d2a9fd31a8c2628f46a17f04b485f81249efb09441494fdd9fba1a72848cd970a7a0a3283cc0cb20f1423e84790911ef93dfe84790911efd36c684790911b613d7e848908f1ebd3b2e8488ecaa11b42347f48ebc9d833fa48468ec0996b32d461e4ec5996a3b1261acfe9186932a67f48ca898cf3fa46334e159fd23852737cfe9211a39ba65bd08d196d39a67f48e6898d331a465e4f639fd23d8a65fd091197d328e8468fe919453b268488ec89d87423c7614ecfa11a3b3a63fd08f18fd39ce8478e729ebb42447ae4b21a1222c8273bd0911ced430e8468880a18342344414c6f98de2272743c2471d0e42f285fcb9b168230c285ec24b04923caa85dcbb9180630ba85ccf05027e376c34f86351be6394285bc5f920e6049285acf570d6542ce6d08f34a163370435b84e309b61a7c67f86a0968f0bdc3368cef1a552c7e092812b163e2d1c35c50af85c6383a856c4db0d4542ae73f841ea1531acc2b2863b19a5429e6d0863519c542966f490a38a2a143c35d50a18946377a686c6b70c6a3cea5cfcb9f1a19427e6158f28a13b31d41cc8124a137071428086a89ef704247bd509993f6146c4fc5097816a030c618509589fa3bda849cedd19923b1e8258ec6995733bc3378dce98d719746f24c7398fa12648224f0582963c143504cb598de32d44508c7311121bb44454c699fd231a44148c6b1955412e507904b1421424652b8e9d14b1423e3568ab520e62aca637cc6f211b21dc067887898e7226c6394cab9ec632aa824c88b08aa2222807d00f20921aa2845c3790d7542261798ffea10f03fc366810099c3403467086a0a10b18d475850838e1e3c22840c56f0aee41c283fc7e91fb21faa83ec9b9038a26ea83dc1c301a23542754cea90d413ffe06382c51ffd41e603081709c2b200470a50778d3606ec7834da59b4a1bcc78650758d6a092469e507385c617ec35a50718412091c146506f9ffa04aa58acb150d712f4e5e98c9aa0db20441fe880e9e7f3cfc5de8f32a0d701140975069817e339a833cda30e52346a832c0bf1d55418e05d8178a0c31314350505f821602ec0964bb588362ed420e505d9d5e338a82dc1a11e653eee05d8fbaa0331a840a69018a0b3081c35c50578222391282ac9cd0dea272a829c9b9039626ea828c81107f2203a670c8bb19c222e2827c1271a4a042c618504d94ea29dc13582691859412e4fd86f913f139f62ec8e7c9d6b3ad41b38c9ca09326e428189baa08f3cf43798d36a08b02fc0b85043939a074c4e550419d6a0da464e503f98ea361281ec9fb03ea)))) (q (q (ReplayFast.packedGroup 6 0x424a87aca0521e93bb635081491bf31a840378d929bf737ec7108df89bf709646fd507f9c5641fc34f4edb98d23b1463791011caa45d44658d63122e24ac75b8ecd1dca228444c88ad118e359c48a89271db23aec73c89c71eb232dc45488c31982244c4918edb1aca3b8c4e289dd13e23bb47748c55138627644f68a09187e32d44e9904b13d243e2776d1011dd932d66348c6f1d8a45d472a9101193e232c6b1891712563b347728c991142226445688c71ace24544938ed91d7639e44e389db13e23bcc65b88a91186330448989231db6359477189c513ae27b45048ef121a628d476f8a0513d2274c4e18c551dd23bb67778eed126639ec7f190c19d9e3572823d0470d513b166378ec521821a8465a90d711a14306637900d1d8931be6348c6f112e43047f1869ea18331a463788972182389e71388a09cab395435490531c0a1aaa762c8cb1d89375e1af8dd91f352f465e88bd51bad3bf635986231df936d635184c71b69465622e8f011fbd464e23e8cd69a771ad41af8d3a98d331a48c8c853178e214283ecca9196232cc4148fd718693e567ca8f069c0b381483e869aa013402434d518f8492025a653cc7d02e530e661c800d194d46361ff86a0a317331480688c2a0ab27744f889f313c641544eb50959b7a42546175189964239dc6528a87150a3d847aad0c31eaa317c7358af2a19f433c35a5187984e30ca8c2cdcb1bc545f635a86ad0a7617dc723917d1e89460e21a856d190d3a060318e80a2f345e435a5181870243828bfc6ad0a7617dc74b517d9cda417682e86b6974b3c345d28128a2f704fc70450f9940627fc6668ccb21f145e668f917785ae3c4a8baca31218e28ba831c14720c545ce1ca9120a1d71a7c31d8be717c643aa5fccbf9202e30ba6eec6b51bba1cb46795007a00e1ad267bc71f1d0a1a848ae8ff0a29b106c5f790c496f72e240928b7b1b093a86641869ea0ef274c76f89ef1405365e6a285b71b2e43ba8acd1590d453db67b690769a8f1a7435985651e122fec66951438d6615bc6cc516b8d4240dc79050959a3242528b4c309047a373a67fc69f1ba2323279ccc910d8e3ce28abc5dd0d5945160888dd0a2b31ab48ac84cb02d205840b782f305ee1a748a291570d3a3ec4354869f19fe10bc8b4813d08f645ac0c391431e8d45a62178cd499ff11f46a0869ca2af1ab417b91590d3e132c0b4816f05e6455a8a2c6ad05ee456434f84cb02d205bc179914522af3ec435491570d4213746e15157a2ae33fc23e847b210e45b40709168a28b1acc35682f71f621aa48ac869f228a132c0b4816102de0bcc6a38d951fa236846d38da31dfe385c2e98dd1189e30cc75080f7229a008c34d83b91d3e360424d86a11c8a2f545cd8f11193633b463a8cf71b493a86265842f226d45668ac86aca0cf419c359506f9d3e126a8acd1590d520bdc7d8869c9ee341cc2fb8dcea0631acc2ea9030965f17746d15159a2b210bc34e5159a28a132c0b4816102de0bcc7a38cd5221a138c09e86a10d6e45747229159210e0d7c86e8cea96c72dbc5b18b2ea2b34464356516f86be43728a2c4cb228a2f1c8b78e851e8d45be8b786a909964514858915902d205840b782f305ee1a7c7b8906f1ba245aa837d0c90d393dc65e38f791e8d45ae64680ff1b42385c6d1516f899645148588bc702d205bc17982f722de45ac66a869f0d5a11f423d8d1f22d945ae6778e8509f63f3c356516fa2de1acc265914521622f1c190816f05ee0c2c8b586a11d0a18d47b886ad09f63bfc6d1847b0ba641ba8b7c4cb228a42c45e386b706161a84886916aa1632f1c09e8cd4a2d71a7c18384cb228a45640b4816102de0bcc17b916d0d5a369c6e88c8ca2b345548ac8ff2a28b4514356516d9ba2421a8a2c2f7228a1aa47d8869ca28b132c8a29157064205a40b7869d085e45b48b590b109f545ae23d847d1a3e04ac08080f716763ea28b6c1690d66132c8a2915722da1a742178323063633bc0b782f505ee33748b5856f0ad20d3414686b703ca439c8b78da30c6a1a7c75084fb08f611f48b8cd1f1c713a8621783251ef23a828b7c6431a2637b430890b0a2db1acc0b4816f05ee1a742178e9d1b323d5c2ee8cdd01ed451634e86ad02d2132c18d842f1e8e451435084db0d6e3de4742869f0646058417982f71f621aa46e88c8d1ba60d247cd5145862205a4265842f1e8e3a1434f83250d5a3a8635982f305ee35cc75091449fb7346c6d08fdaa2d715bc74e8292a2d30b5c6765167827a3d0a8b2c20704ae0a528b1c35f04b20a4a8b0c0811e41457e35986351a3545760d88dc10d3e139c35b4fdb8d3e3f6c6ca515b8ae237128accbc71b6e455435084e703621a7a67bc4c91a8a092467b91150d3944ee89d8e34a2af04f48588c92a2ab2f1c7a351078d3a15bc8834b9d9b6e1a825d0cba1173a3c7a8a9cc75008a0ec420d51518c763cd28a7ce21052143f6036809f21f945361c183850d36008c354514b87060ee46ce514989a610bc27d51478bb6448a8a2c6b51f621aa46d18da11a82450e09e80bf18ca37440708f79172e0b5c67686a109b61adc6e0835f19c53a8670b85dd226e38e2650c6b719423e9c80a4e65827e39947508e80a2830eb48724da58d562e6c5d28da49d7f0e3c75f5123a0e6448a89fc69d1be63c2289ecc0f1be5) (q (ReplayFast.packedGroup 6 0x1ad435184d11969476e61a91daa3ff19442f78e1a9bbb131c6ee51fd9cda0c7c67951fb80e6043c7a851f9819a0bcc0b84f699ed22a125e5c0cb179547de7828f2c999b3bc4666904b1405463609e80c5179533663518bc719b21c7c7a151e9a3d21a8a836d06d231947d60be9086a3df382c34f51ed83be3bd271fc5611cbd36b602290471a4a36b25dbc88b2276222281eca111de6408465286ab209a40f2658ccb1232147a68f4869d176e38fc63e86b523da43045f94e3f98fa47a48f68195017e38fc34e8bb70d6a430435691ef07621a6a8f7c023007a46746a04e3f9c7e1aa25f9d1a10d5938fe34e91ed032a31cc7d886aca3bf477c35951d999524762799cf051bb63cca860c4c71c161a828f6c69d0d3e104c8f683dd22061acc34e91ed0ae21aa41ee91e90d5a430423d80bf176e1ad409e906908261a7c63e86b70e0a3d1c8868dc90d4210541d88f2b1bca1a6c85a8e6d1b2200f47d28e671bd62e6c8f851eda3d202fc209869d0d661a7c8f6863509c6457c85a8e3f1e8d47b68f486ad218211ec05f8bb70d6a04f483484130d3a1acc34f8c7d0d6e1c148f690b517e6399c8f786ab0822105420583b10756391c8868f470d3639b43508dc91b2200f47d28147173647c435485db1c4645448f9cc0b185d47c634d80231efe3ea485f80fd171e2e4c78f51efa3d21ab4860847b017e2edc34f869d08261ad409e90690d6e1acc8f690b518fa399c3828045225e0b7c85f841508160ec46f28f4721ca39b46e486a90bb63cd485984a31e3e43445c78b851f2d47b620a8f2aa183104c6a0869c9db71aa409e900d11a22b1434d8023007a3e947bf905f19d6408476d8ca4a09327647628d6918de358c8d9892b1a423aec62889dd1da22b1435690d321e632946298d711dd641248608e7aa2ff1ab42ed917ea24f04b40ce8096976f2edc3564bed93f23b225dbcbb706be1a7478286b71bb62fb46df91e918fa02fc7e683290d3a36441d8869a97db1acc35b869f17da3f0c31a8bf307a60f5c6f98f351a1e18447a14bb7a3d21a741af8c7d1cce42d45f68195017e05e25f6c6b70d6643b434f915f0c6a138c1ee8bed1b462edc8938f42a3d737247a14f5f8e1e377a81ed03d1ebe30c28f4c3b30d39364601e8d90a0af0c4482b4fa5807a3e928f3c0f90dce03ea8f2c2df05b237428f1c0f901ee030c6e84e059c0a1aca7b4cedd1ced325e2748c971ed213aa8f0c6a309c63d1a8efc63520cd476e65791da9c872dbc7214f7d847e3df28eece5701fd476e6298ecf19763baa8ecccb320a3414461a4edf9dbe46b28ebccaf1d9d38366d28c30a37f10d43514e4d9c9a1a828d0d1a10d4532d665a86a2a1271a8c21a9102a3a7474c35151a7a34e1ab28e9c4351ae940f650886ab16f240f481091d29ce71fa472787eaa38f471c3514d4d9a9a1a8a661c6ab05be07246d74ba58d560b645d24ec18d423aa40a78c2c9cdf15bc359518ba35222b48db8ca91962464444988a91192331c8d9892b1a42462c8da89271abe3b4c73c91af1cde3b0466191bd12463bbc76a8ee3236227744f88ee918aa46ec4ec89ed14123bc48d58ec51dae3b947ac8ef31cf63bac629908f18ae39545028edf235a2c845438e73150a39dc8dc90931cea44044e689cb03b246fa614cc291c1947561248d3aa3a7434c65251d198ae27bc72a8a0923a130e661c869a9f831a7c7e08c2ea3a330fc87a4c479c6a03f28c6c80f18c6463462351cf96762cf472251cd9b923d1a8e5c0811b253b7676e91b8a3933b8c8d84ffd91763ff445c51c7886a335265ac4792265318e4088c63101d44ce351842f19a9423e8478c57226627bc65a51bf917622e408c91bea38b33048de508d9dc631548d8908c9bbb1ad432a8ddca3871fa41e887eaa38331548dd51bf822e1ae264fc0231e021aa46de8ddea11b46ec8694ec99ad633048de89231dde3b5477191b121a646ec62a8ee79dd23b9c4ad8eeb201a32ee6ae8e7a9e733ce434d4bcb807a0492879cc5713de395450190f313fe46b476e8b2123722a1c73b8a85158a39ca893d127185d3e9609e80c102592d0e35985dd2285324634d802319222d0c7d24e559caa2f2a8c8d191197545d68ba8ec8a11f39548ba908e9b6345d46d84f5fa2ea3d7a880d101232239548464ec1a3223b02737d1911cdd39a68c88e68995f46446574c519caa314273ace551ce932fe8ba8cbe994744048c88ca298af395462b4f5da2ea3d72772ce551dc939ee8808e7a9d8b3b148808c9e9d6f44047628eb6a37b440448951bb9caa270a8dcd175146531be63788ca98d331a444c51b798de23328dad101122946ce8808916a36339544e251af9caa271a8d6d175146946ae8ba8a36a35331a444b51a7958a32828d2c9ed13a632d65048cb49b3f1a8c260910ea31b20447eb918c96631a6c5988d9ea34709942dd51a1885e35ca8cfcb85170e338a8cec13d08fa31945bd80f6a0ef13246ba4f7f8d36070c0648f06a1a745d44ee89d913e6281c7788c3f21a63dfc51a913320ed466e05f8ceca33337447d65197818e33da76dc6a913ca3f4c76d4e3b8d520a24050809f050a38ea747cdc91e853c462ee837f1b46118c78886311d1d3eb67d68c8c9c0b15ac6c15053973e3c7a86bc5691be543e626986b508e2419265ac9e921eb45d487a50939ce2) (ReplayFast.packedGroup 6 0x283c6d885710c82134c4c986a309aa2574350917b1266246c468900d1142200434e8e2b20fa46443548a0f0d562b147eb84df09c2372483486b723d2335423f92231b3a39e473485a71c8e39b480d8bcb0d363ad41ca8c2f181e10925e5cf010d5602fc01e8bcb1c5a01845cd81731f523c148f880fd1e5a0e541b5909f204539e64688c6f1ac646cc4958d211d7639e48d788a118d222b44638d67236a249c6af8d651dc646c44ee89e513e232dc45488c3198246f44918eef1dd231548dd89d913da282466691ab20923f541bc869b00c23b6a911cec51ad23b946378d63236624ac6908ebb1cf246bc63488ad118e359c8da89271abe359477191b113ba3b441e48df3093e3f542c8888b1bca224c60788a9118633048de89231dde3ba462a91bb21a6329455e8abb0c1a3afc2124db193261a8c26a895d1d8a35a47728c6f1ac646cc4958d211d7639e48d788010d3a38ac350907d232231a445688c71ace46d44938d5f1aca3b8c8d889dd1da244fc7848f870946127c79a888b112622a44618cc1237a248c7778ee918aa46ec8698ca5157a1844693520189aa257448d8ec51ad23b9446886a1201a31bc6b191b31256348475d8e79235e200434e8e2b20fa464463488ad118e359c8da89271abe359477191b113ba3b446e49069017e0114096812505be48045db8ceb194a224c45488c3198246f44918eef1dd231548dd89d913e63bcc2698db10ae21aa44f28fd3234936c68f4913f1e1216542518de51e6a302c60785db13f6109435489e5140e36c41ca90e49e3f1a7483480bf23d2441c2b78f01227e3c242c784a31e6a385c2ed80fd0d520a1c1458f3d1afe2e5478f86ab0a7a16ec6e38509038a1a6a78fc0450372361280acaef20292f4e73c91aea44340fc351921d0d3a10bc78d52138ca619449094f1b8d46134c8814fe3a0da2f3a81fd21d0d461ad41af86b709c640fc09e8dbea07f1a74351842f207d2cb68638294a07f1ad435990b5017e1a7481f85691d3a47a490b921d0492419459686ad06be1adc7e386a91fc618d435184e322063d0c23f84771e3641cc16b82dd24423f0c79b8d9d1e0a38d47808e6701fa018c7d48bd3218e184c6c68d0d0966439c35082950112417a5e9d0b50d4602fc34e921d0d6a1acc356835f0d6e3f1c3548fe309c6485c31a9065049240fc2b491031e8611fc23b8f1b20e648845e786451e8a35e460c8419082e3be2910c6ab078a0f246f98d0f2146184c20c84171bc53c6e23b847f0aca15a435b863509c61ad485a91e9024a2f2c6948c750d3633bc6c68d130c1e18042fe861320da3f0c5e78c1b1af2306478d91f5977e3c52836c6ab078a0f246f990a317fa37a281fd1e9242e487435a90650d3a1ab41af86b70d661a8c641842f207d47667828f2ea07f1adc31a86a309c61a747a18f0908fe11dc30b86110c2a0f141e48d0f1a1a44fc5f78bf11df23c645ee8bad0d752cb635586b50d3a1ab41af86b71f8e1a8c27186b3216a10d41458287220e15bc640853d1e863c047848b2d1c2e386430a8f3d078216ec07e8cef172a34046948bf105ba40fc77c4fe3817e06547048183210d2cb65f7858d227d487605f90b50d3e3efc35086a3243a1ad4263869d165a04f46a04b2da16a1a7c34e86b30d46065483c869b165a1aa42b8838121c12cb685a80bf0d3e3f347048b2d00c6485c7df86a1243a1ad43599027132624d448d895b11a222847f191a9115a46dc6b191b31256348475d8e79235e200434e86251ce647648c88893115223246b391b5124e357c6b28ee32362277483686230d462b842638aef032a41e47dd8ccf23d2421c8fa818101c242fc3558a0f24422a0c5e986b71c9637d47b086ad158a41a46358f1f1f52478c78092230ae2159432289e5185e27c475a8e691d9e35ac66091bd12463bbc7748c55237627644f68a09199a46ac87989fb21323bec23f84771fce10bc6ce4fe79f163f9a77dc6ad0d361a8c66a8c931f423a5c216843309ae3bec28f852319f943ce6b28ee3236235ac66091bd12463bbc7748c55237627647628d691dca27747688ec921e632946298abd15763bac3028e7b1ffa3572911c6a321c21a6a5e9c0bf216a1a7c7df86a1243a1ad4351869d085e36d25e4cbc917a54886351869d098e10d4884910704f636d48ca8fa91e3f347c5cb8f1ea43b48741af86b6a43f459c38f9136a43b1a8c85a869f1c12376c90e813d1b7d487685a921720ca1aac35980bf0d3e065483c869b1f9a382434e86ad1ed6421c0708091243142fe022812505be42fa90dc0890249486609282dd217d485e90b869d0d46486435b835f0d6a13445f952198d46138c356847b1b7d3ad675a869a9fff0b7c7ff5217a42e1a8c23d86aca42f42d434f80bf1f7e1a8434e86a3098644ca90ace410e36367272cc88b1112115c72c52139be62f3c61951c38fd21fac8e183c3185d412e5bc80b722d947d60ac91f4987f385c07b4ef39de630fc8258a06a42315c46434fc78d6615c47e350778d4610d483b4f118d363c443594d2d9a5a1a8a907cdc9185a3ddc7544f8b87963e2a906cd9300ea3f6a905c58d0b2e30ba904d021188635c2903cb951e79353635184c71a9947a68f4869d0d46104c6a0847d0d5942868508f34a40b04e40838e2ca407128c34f5201957640841a1901a996b))) (q (ReplayFast.packedGroup 6 0x2fcc2dd8d630d6e09942698f471bca45747368c071e46441489f8df3172e2e2c6ef8c311e021c3c6888f7e9a471acc35a86ad2366185435184350ade176c35490a91a46134c79551418a0a4642691c58f0b36166469186ab228244fa8dfd1b308be04f470b91bf017e03dc7808e6f18e646d47874e6f9cde385c8d9813d08be1ab435180bf01ee3c048df86150d6a3c3c20a84d31e55464634e8de9180a46ba7afcf5f227d46d62b786b2a3671a7435184350d6a134c66a51b18d5644fc6f98f5f21c946be89f8df31ebd33266f38eaf1e453b1e82e8e2e9b5336a470d4c7f8de23c82665cccb18fe2a1c7658edd1d8e33228d6c659185d3a4e749869ca377067c0b94d638b5a42e2663d0790d35398605d8e60a37337247a14ec3a22239127b4c9ff1ed2430a65fccbf1d8531fe65f8c7e9ebb3d7463f4cc9999246e28dbd1b7198d31be6378d629d9f46dc6b14c6998d222ba65bcc69115946a68d488ac995f32bc65b4e699cd23b3a770cee12375332e66591ac98b7316c8d74c5998b246c2663ccc72365358e6b191b2998b33148da4d679ace46d2659ccb32321467623d919c998333043564e799cf21a8a835c13d20d534e669c86a2a0972dcc8254fa588f63e928b4d1690d6945468a886b2a297452c34e4bf9978e029274dd07305c947ae1dd91eaa42b485434e4ddd9bba1ad28fdd1fb0d41430626690c0a3ab475435a5195827a4652598cb2b166143f60da90fca2ab37248aa51a58d6a134c88e4cc18bae17d474b511d8d6a169c88e4bf397e61a7284fcbd519354876839918c97e71ab43518bf3027a487484f869f19821ad48d28e9b017e138c8f486b322be18d42b48da306be092470b85d70c223f3c79d8d0f19de37cc5fc8f11227603f4780842f1b393c4635a82f305ba34a25f9c6a3213e1a7c8d284e31b7d469666086b506be1ada660c6ad0d46427c90e8cc1234a0d7c34f84e30d66457c31a85691b463bf42e98bf324262f3c7e783d91e853a6e74d86b2a34b469409e86ad0d4611f483480bf08f6427c34f8cc109c648748f486b3210a3ec48af86350ad23c443548e9d1b463bf43508e170ba6185c30892131f1e37c46798e1b068a0d1c2788d4517fa37cc85c8bf91b3a36cc72291fb1e0201b408380fd01d2039c71d905921dd38ee03f80812226399a8d2c6a3213e1a7c66084e3243a47fc7a150438d52279482191a497e735e461986511b1947fe5e3869f09c61ab4359915f0c6a3a742b483d91b463bf45e785d31af230cc90985ef23fe36346cb8f4a9983427c34f86a30d6e0d7c66086a109aa39e2660c0bf0d6e1ab4351909f0d3e48748f486b31f621aa4660856f1d3a15a421784d319aa44347a38bf3226e37248348f2b23fa16542d3901b1be61aac0228d25244244bc0968fa905be043c0838ceb1b3a3c0471d4cc18d46427c34f921d23d2346c21784d3196b3c242518f4697971ad43298bcaa13f065484f50399f0e3ed4869509fa13e1ab27f3cf871fcd432653a90e714ed2f2e2c88e1aa13f427c35186b308fa177405f8bcb0d6a487486486a91686366474e90390d4204fc0bc80610d360dfc0318dcd0ad2369c65a91e919821c140d790311b2a323472780ed01c236746739113178e352c0478b2ca0631acc2ee8d991d3a368c35a9031094a129c7a18463178e112422792211866309435585ef1b2e3e846138e1a99831a8c359909f08fa177405f8bcb0d6a487486486a91686366474e90390d4204fc0bc80611b9a32d435b8cc101da038473e911299831a8c5e586b5213e487423e86b71b4e400c8a450398d4611f490e8cd91a9a131c35b8e87244243bc35590c71dc717dc6a5509fa43a427c3548fb10d59427e356909f027a02fc84380e11dc61a847058fbf0d4611ec04891129dc73b8c81c86a89dc748747d886aca0731ab45e5921d017e427c09e86b519ce40e43519087228a169c3555145a3ca44ba788c6b50d4610bc6da509f8d4610bc84f51eb8ad231126d7c6ab048e1aac02282091b5d427e5e586b50d46134c66a4bcb97960d7c35b4bcb8d462f2c84f86ad08fa018c02e842f23d539f635986ad0bba1a6c8f48c75008a1aac73e8fa11af217f4788509fa43a427c5e586a30d5a3ec4354813d228a136c73c5145817e1a8409f8fbf06520c6c1799144a13f1a8c5e5805d00c610bc8f551458d4245b40888f21010a04ba907d16d16ea33b28f5c0bf0d463d0c8f58cd51bb6136c271920f19ee38243508fad1c8a0bcc8a24f1188923c425e5c6a31c161a8405f81791bb639e62178fe8a0fb00cc8894da58d56385c2ed80ff0d5247946d28dd0a40327c482a89e4a0d711b408a812a9b4b1aac0228da520d53c7e2698f46a43b487434e4d3989a634e2894c6b70c6a44a4686503f9e0a376c7e1521da43a40fc351835f0d6a1ab423e842f09a63352910c247041243ba90bcfbf0d4146ae06580611f99487635b921d0d5a1a8c34f84e3223640fa90ec6b7032a1a8c217903f0d4642d4356847d017e3d0c6ed8176a07f1ab4359869d0d4640fc90e842f0d46134c89b521d8d3a1a8c217921d207e1a8c2698f469de33bc48d5521d8d3a1a8c21789930d46487426a891b216a1a848bd8933242e234480688a10d3a2b8481f86250c46333c9108e4b0d6e47a462e8f1f15060d7c6ad870515de2b147b092010d56) (q (ReplayFast.packedGroup 6 0x2fcc12380451e620a3474e842f21c2321c1c186a9233a349a798c2090d5215c41c090e096a71a7435a8b7d8d5a02fc673813d1a4d354e2b886a8a26713446b94c79978e33647a186a11bb6052463c4ff584ee431c5e38bf319b23d0c6f386a11bb6418c35b8eaf1fe93ef65cb8fbca17b1a8c35690bd08f644cc34e50bd8d6a1ab434e90bd08fa349a85ec6ad216a42f48d286aaa17b42f45e380bf216a354c35a86ad0d3a3ec43548b7d17e6011416c8b53210e04b48b68b7b22261a7c79886a1011605e40cb819f21ba134c8814f31898e3cc25a9c13d1a4d42f605f90b51aa61ab434e8fb10d522df483990bd210e2d4c031805d02ba322417e8f651d221aac74d8ddd17362e6467486a09d234794748869e96a702fc85a86ad0d3a3ec4354817916a61ab48d286aa96a736945f98247041241c40228cf1012e31ec5a98e42a17b1ad434e813d1a4d377635a8da517e6131c6ee90bd0d6e37d47cd4b4981fe03dc5a48b14a41b438434d4d538d5a42d46a986a3225e46943554bcb9bba2f2c665d0b90d413a466d28bf3041242046fd8e9119a5328e8158ea8a2671ad489986a29aa71a7435a8d270d45386e70d8d451f3547fe34f86b523fe354a899c4d1226544068808ca313d628146654c69912631a2665ce71199536966d286b2a3670b5c1888340a23f0b5c88f4e4f97e605dc0a38c311f52437407d4da58d3a36947278bf32366483435184350d5a1a8c1248d7508f613447a18e851a55393e34e86a3086a393c3508da50ade46cc3568cc9212618d42718f43234633bc1858e1d0c22320a8d1c69d236609249068bf31a5619d47584cc997e646cc34e856f1b4a393c90684350d5a09248e986ab19921a8435b830b1a560d047b891a305ba358c34d80611c5a399c0cb8ceb19b645065c58f229ac71aac2b791eb1ac53326356853d086a04f48b384e31d0a372475e86b706823dc480d91a305ba33228e9cbf320ca0b848b38e8506812ece35b8bf31b9244147768dd8a41b1a7490686ad17661a8c2678d7497671ab434e856f23662fcc72786a1216a369484286b7241a09247d886a91d4e17741858dd31eae0bd417980bf1766059435191d30d5614f47b8918321061a6c7168023007a33ac07e90dd171e066478e827d012d420e3559083228216ec389919107763bda5d9c6a3017e1ab434e856f23662fcc72786a1216a369484286b7241a09247d886a91d4e17741858eb10c76374c7ab82f505e6474c355853d1ee2460c07b8f010046441c5d991b10d35460e09e91671bce372482ed01b20b9474e35086b706162fcc83291671b9244147768dd8a41b10d43514e4f8d3a369435184d51cf1420e2c685971be6420a8d8c3bb241646c28a0c5bb22823be26d2cda50d4535b634f8dd11ada03ec78080231e1e377c727869a9b4b1a742b791b3086a369490686a1017e3f6e34f81951bfe37347f88c7d1eae3a3c8ca8f0ea41b02fc6d2869d086a1a7c0ca856f241a05c40bb8c7d1d26321c0a08f0f0d523c047ed86ad0986474a7edd21f1a3e4092906cda50d3a46cc356856f1d4e3d5c21a869f0bba45c426191d2a2e3065490f91709c9f0eec7274da58d5a02fc34e84350d3e06542b78da50d4237fc09f8dcd18fa018c85a8f571e1e4654747920c9b4b1a7421a856f2366092434f819517e636940b883411d26321c35491f3a43e0b7416b916c9b4b1a7434f8da50986474a6d2c69d236642d470286a90ade3a9c2ee8cd31eae0bcc21a8249032a2fcc90f8e3901ee421c6d2906516ea0b5c78080230a7a3dc48898dcf1766377c34d8c75098e166c8f58bfb1bc647cc3425215a16a457a841c69d210648528d9c6b523661a8c2638fdb23061acc35a91b30d46131c34e8435221215bc88791bf1b6a1a7c6e48d9508f61ab26cac13d0d3a2fcc05f90451f76382463e8e93190e3c3c3549195210e3ea40c08d1f172e338a7edc1950d3e443c34e521b817e486c8224e5598ae3952798c0bf221a1a7c0ca91e501fe11f466a5183a30646cc35186ad216a1ad426390690b3e3caa8c1c6b523661a8c263813d22121a728dfc4351e8d38fe5c78f1ca42b485471f8dde99d339146748f20a3671ab435086b523661a7c09f8195237e41cc2fb90690bf21aac09e86a3008a02fc8bd8dbb1a4a42d434e843523063a3c3548dd3191a37445c18daea37f1a748d9869f0d421a8c359856f237e31f48838f31017e45ec7ab91949e631ad435091b30d3e1a8c8df84350d6615bc63e8f0900c6065409f8e8f017e3cc46e98fdb1b2a2d3c7278ea90b3236a28dfce0b0d4146ce34e91b30ade1aca8d9d1b30d5a1a8435a8bf3237e348c85a91c7027a41a435186b319063cd435b8da1180e1a6c7d28d9100c23a347338197033e33ec8d186ab21ca0b7c354905d0a8639728d1c53d0b36468a603cdad09a63d1a8e3c6b50d46134c8e34dad9e6a128c84190a09ac71aac29e859b236346442dd4d23a36636628dfc4350d4546ce34e86ad2366185c30a845f027a385c35086b5237e1ba435186b308ee11ec23f84350bb615bc3548d230c4a46c42dd8d6318fa0184031805d1e1e3c2489f869b1e0241b462480fd225e011461682df20be08bc6d651b18b1e166c8d84d638d42348c85a8e671bd646fc35986b50c4a1ab42ed86a923661a8c23d856f086a1ba430b8615027a) (ReplayFast.packedGroup 6 0x1a747158ca9186a32cc27084df0d6a17dc8f58ac51a4e11fc27691a5076219149118f08975f134c7a34f93999e36943568e1f0d3a1ad45a98bc7032a1a7c65a86ab0bee47ac5628ae115de392c7b088a1100238ac13b8a75218e23444c98a8312363a5c7a2847f08ee3e4c27684e109aa1a844ae8fd7201a30d4400869d0d3e38ac6548cb30d6a1aac2fb8a0f1266169c1ca83b1084a37a49118baf17be422c6ce4f9389a63d1a65ac69d04121aa42b8838121c1332e1048ccb0d55387e35a869d1c3e32d42178f1a996b1ad465a80610d361a7470f8f9319e21aac02e8da517e61adc6fd8f6b0d5933c66d28bf319e237d426986b7085e440a7e5cce71a953e4e5a98cb50d3a018434d81951c3e31f47c98fcb17a2322435686b50d3a1aac8f5863509c6431c6d28bf30bae174c7b585f70c2211fc23b92130dee47fc6f88eb30c8a41b41498f0909e2398a644c69b0d3a1aac0ca86ad0d6a17dc6444bd18d5a08247e386a89f973e4c6d28cb517e61adc6fa86ad0bb61aa40498f9a9f272d4c35a8cb50d3a01840ca90c71c3e31f47c984e30c6a320c6d185710c461aa410486ab0d5a17dc7a28d79179e3f2c5e883db19353e4e6d28cb50d3a018434d8bf30d6e37d43568f930d563dac0498f9a9f271a7410486a9085e484270fcb53032a1a7a65accb50d3a1ad426891a10d593d066cc8f35216a46ec8534c299b4a2fcc12182310519302632a84db1a25487635a84d30b4e4872665d0c71dc542f626a8e78a43b349c90e8f2aa0b7131c82d4ee39dc61ab265dceeb1cd232ea852c247008a025a65acb53032a1a7c65a86b70c6a138c34e86b51b4a2fcc35690a5217a3f1c77e91ff0d5242d43128e671e0a40fc66583c1181230a46898f411c3e3e4c0a4914e996b2d4c0ca869f0d3a1ba435a8da517e61ab485e8cb51f8e1aa48528dfb23fe42d47338b3518d6344479c51ff8d3e138c35691ff22be15a470d50a596a61a740ca869f0d5a3f1c354863509c61ad485e86e91b4a2fcc86382091a96429434d803d00463c1c7bf81c103c20714697813d231a3e9407e8b9b1e5e3a6c78282e718da05ca697c69f0d5a3f1c35482090d56431c35a86351dfa138c69791ff1e8636ac7a586730c4a10b42198609179e428c78c50a58d3e1ab47e386a904121aac86384e30d6a47ac644847f08ee386c85a8e67207e0f241e290a51be5386e35a869f0c6a3bf47e386a91b46174c30892131d66386a644c6b50d3e1ab47e386a904121aac8f590c70c6a3bf42718d2f23fe3d0c6d58f4b0ce610b42198609179e37a4851c3c9214637ca65ac6b516a61a7435690bd032a1a7c3748da517e632d47338c8918d61a6c01e8d27027a3a4c26986ab085e391c8868f471cda1a846e48149224e388412c8b5b051d31ae78286b516a61a7485e81950d3e1ba46d28bf31a4e04f474986ab1ed647ac6fd8c4102921a8426384d518d63f02644ccb51cce1ad45a9869d0d5a42f40ca869f0dd22fcc8638d4b19121a6c01e8d27027a46347d28e9309a62e6c5a086ab085e391c8868f471cda1a846e48149224e433413791f10d5215c42ed8f349913431c65a8e670d6a2d4c34e86ad217a065434f86e9191204f423f84771d261aac8f5842f09a60ec48d283950b4e391c7a384251bd213846078baf18ee44fc1bc86450d762f7c7a24e93848e011421784d3224e44343504c898d6a349c34e4cb58d5a1a7485a8fb10d5232d487291a50d5532d65a9869d0d6a1ab485a8fb10d52065434f8cb5234a1aaa65ac69d17e64204269842f076232d468d4c6d98da322285ed069027a349a5a9cb530d4534263118d0896a71a745a986b509a246843564b5396a61a8a90bc08918fa2f1c1178e9d1d023c247878c49070637cc8ce869f19b2485a5a9cb53011642f25e2d0c70d562f1c7848f0f07060de41be919d19b236ac7a186a117b22f146e6869f227e42962c890a4a07731e414b4fff978e48443548209017e05dc04490790d363ffc81d8e9316ea349485f921f0d4140ee7828ddb1e86459c632903b217d3a4e0448c7d1b4a1b845e38bf30d6e37d414b822f1d3a3a047498f0f0706467466c8f430d42372418b8e4ea17b42f48224b53a17a1a7435680bf02ee05c402e806316a61ad483c869b1b4a2fcc79886ab23d63dac7b28dfb0d6e332c7b786a1098e391a7b7c1770d6e376c6e690b90d3e312431a8c2d1c3e344a665c6530caa332a7b2d0bd20f21a6c34e86ad0d6a2d4c05f817102ee3cc43558f6b23d63c14863820d040e1bdc7b2847f08ee31947b784c709da1a846e6869f1efa2f2c81f8c110c6a19ac83690e30d313df6632813d00ba018c6d28bf30d6e37d47be8f9b185a023c096919d033e2d14087819700421ae466d8b6721f93dbe34e86ad017e42f483c869b0d6a2d4c0b881771e621aac7b58f6518ca431c8f58f0500ba018c6d28bf31ede3e6c6fa86b71796439c6ed8623179235e481a86511bc12f260bb8ddb0d5a11fc782817118fa1a6c6088bc91f7e0de48ca86a11e6635247a38e1708ce2f045e68f44a06b1ab46198d7920692f266ed8f0518223efc3508f330caa2f227b7c6ab1ed6319437b90c723d635147438e6304de38840478de90c4630ac605919d1e0207747b7818102fe3c927b7c69f204637cc87d86411edd3d9635a8d270d393cc635680bf1b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f165e3813d2162459c5a4d1b90cea3a1467d8d1aa30702fc35090b506660bcc1928f57242a346c6d08cfb23062c7c8cd802101ca03f26dcc277013e2f1c35682090d5617dc10682071dc61a8434e80bf1b721a7c5a4904520f231f4044869b23d62f125a4cee30d4202fc8638e1f17e642d419982f3064a3d5c90a8d1b1c02368478e9183169136e670f86ad017e37341998ea71c0236e28d0cda522fe08243558e1f0d5a3b8c34e824917e63e6c8d081950d3e3df478f8cc700c601846fa869b0d6e47ac31a8c8309c6439c6898efd0ba6484a663c69f1c3e1ab410486ab0bee3b8c350869d017e431c1248e67224e31d401e869b23d610bc26985a7076244fc6f48c0d08493c7e6d2824902aa0c947e58df91b9210bc78f4f7d827a349a7e5c2f5242a3f2a8d0cbf322fe369470f82491f36082435586f7041a081c77186a10d3a02fc8d0813d21163df470b80f71e02008c870869a9efb1a7c5f98da51c3e09247cd86ad017e3a9c752907902ee31f40318df50d363df481f8c4521ce3f62845c0bf0d42387c6e68ec11d4d4686693869c9d83387c35680bf0d42373419982f5064a38046dc81ad04a6096c760517f9dc61a8434e80bf0d5245fc5e3809f014209dc9088dff0d3e468435586ad0d5248442fb8f6b0bb6422a8bfc6a91dc61a8434e91a10d5645fc3568fb78d5202fc70f82491ed6176c34d8ea700c200f48938e66a2ff04f48bf51a19c3e09245f982e123421ab47db8d829dc7131c34e91a10d56431c77180bf098e387c5f98cc7178e09dc66b90b122aa44346da869f032a36541928f571c722e5c7914cc78d3a331c35486f71a6e10bc5d74e19a2be38646414ccf80c637d435b8635199d3f2e6eb86b69a6f2fcc6d28e1f04923e6c05f869f032a2d4c35b84db1cf12d4e6d282491bea35848b18e30998f1a7466381950d3e10bc5d74cc7817e131c34e91a10d56349c09e86ad198e079c0f480f6998f387c2ed8f6b198d468670f82e10d5a44bc2178cd4998f3a9c6634ccfa1ce30227b4cf6918bd469e8d38cce994332846674e4b9c96333a70fc6a30d6a387c268869d23421ab270fce1f01162d4a7ecc4e30c6a3f625a9c6b516a61ab423e8d270d392d4e70f8b53178e1ad40ca869f1a6e134c8814e5f8d3a47ac6f98e5f1b3934de69b869b007a2d4c35b86b51c3e2f1c34e81950d3e2ebc35086e90d5a3f2c7b680230d563c1c2fb81c109a6349c8d28e47216245546c88fa5216a39b482f8b9b1cce43c48f84fcb999e2b143568d370d3600f45a98ae115de392c7b086b71c3e264c35a8bc71b4a1a740ca869f175e2574499891b11a21a848068c6f1256348475d8bd31d8a35a477288a1100238ac6548fd7186a32cc65b88c71ace249c6af8d652392277476886e91f961b845418bf30d52278c2b885db1f62415479a90b51b42399c7308f930292372485084a11e02222c78388931152230c8e289231dde3ba48e08cc322fe13b46c88b7f22f9330e3558cc3038e40f269bcccf16a62b845778e4b1ec2369435b8d5b1c3e1a740ca869f0d6a2f1c5d786a1201a24cc37488a11f962344541891b0d5a2b1469b91eb1ed632d470b8d331b922f4450791a5076219146d84bd1978e1a745d786a10d6e028404f8bd09a67134c7a34cb5999e1ad43568b531c3e3f2c37481950d3e24cc5708aef1c963d8469b85f71b4a1a747b591eb158a1adc6ad8993178e2ebc4ae891b11a21a8480688a1100238ac6548fd7186a32cc050809f0dc22a0c5f98cb5141e34cc14b8fe119e2137c2708c89011a134c8d283b12162488c85a8d9d024a04b482f90f11e160e0c5cd810f1f5206fc7e24c898d5a14fc23f8e9699e32f1c2698f469a671a7474e822f1a6608c48a88149185a312472f913e996b1ab46d2869d1a6e3dac35b8bc7175e1a84050809f0dc22fcc65a8dad1d3a3f846784cb589a63d1a69bc6ad0d6e2f1c34e8baf0d42028404f86ab1a6e385c2ed86a9196a37245e8cbd104be33c25e8c0451b4a1a743708bf3052e3a742698d2721c242c48978383025a0b7c07e8ceb173e2e4c7a44d378d561ab46d286b7178e1a745d786a10142027c3708bf31a6e1aa465a8dad1d3a3f84678c0451a4a134c69390b1225e04b482f82df162f041c79cc10f23773ea4703ce571c0d32d62698f469a6f1a742b8838121c13f2e70f808b1f952c6e7d486b9004203f472b8b1b16fe34da7e5cfcb19692ebe263910c9f97431c35a8b530dd203c47e586ac996b1ad45a98e1f032a1a7c5e38cb509a6440a5efc69f09c63e4a65acccf0d6a2d4c70f8bc71b4a09dc34e81950d3e1ba465a8bdf141e1aac34d803d15c22bbc7258f61114224cc53a90c711a2028404f8a8312361ab456285f72116175c2ed86a900462ebc7838f7f038a33842d391a51df2189432284111b61422e356869b007a431c5f98e97027a36447d28b9b2116372426a86a1240a417c08791bb0d52081c0118f391f521ae458b80fca37715c47d88f35216a46ec67d508b89a63d1a5efc69b007a1a745f990e50d5a1aa42b885db1f623cd485a8da102e63e4c26a90a1220a1a84780819f1e0e07e40934f9389a63d1a65acccf16a62b845778e4b1ec222846d28e1f0d6a065434f827714ea23445e38a83123632d43558a0f1f262ebc26a86a11fae403435689930d3e13544ae89331002) (q (ReplayFast.packedGroup 6 0x3b8c8308d3d20e6431c6a5869d085e34ac86786ab1fb63af43568cef1e8639245f982490d3a34ac18590bd0d413ede7db90bd0d413f6e05f8e1f0d3a1ab434f8fdb032a46ac350869b23e63daa830cee31c3e2fcc85a82f320c22f1c04f80a104ee1a747538f571a3640146d080bf1fea065434f92151f7a081c6f08f4905ae0c8467d91051e3a2d2c7038033025a043c73c86a09e9302340924de18d6e2fcc6f09167064244127dece1f1d4e1aa42ed86ac9feb387c8308ea7200a02fc85a8d1b1b423d5c5e38ee31c7248547fa8c7d1e1e3c2478084a322ce03da7fac6b70d3a42d45f980bf05e61ab47d886a9040e09dc050809f1fea03dc7de80211e3a3d241908b1e9feb02fc0bc869d027a37848398ff49c731a7470f90b517e63d5c05f82f30d5a3ec43548d1b1b420bd477182490d3e45c46e782d71c7235b46e49166a0c31ab470f8ee31b4a1a7483081950d3e485435b8165216a0bd41248fb10d521bdc7e58d6122c6475419090bd0d4237dc03790798242463a8eac24917e647546e786a11d0a39e278fc2f51bc20474190842f243e37da6f0d1d50d4210bc90f50619b4a387c34e8ea7200a42d468d8f571dc609245f986ad1f621aa41048f9b0d56418402e8df51f961adc34f91711b9e3dc416b8e39027a36ac3448dbea2e31a7c05f8f571c3e10bc8b88fdb0d4141866d28e1f049242d47d886a9017e3d5c830813d01ee3c0401190e10d35418605f8179216a3ec435492110d3e3f2c6a0814920c1484670586a1098a3502771c6a31dc61a74356847d1a4d3b8e7718da51c3e09245f992110d3a37845e38f1f032a1a7c83c91d30d562f1463e8061190e3c3c34d8f011b5a46bc70b8c491d0208bc14b8b5f1e792f1670f8de1178e48441248f1f032a1a7c83c91d30d562ebc35080bf1dc62f147ad869b004600f47c98f0709c6070487886b69eb73b8c9088de11e3e41e470f8bc71b4a1a7412481950d3e474c3558bc5175e1a847308e670d5a283c5f991b313262574499891b11a24034637892b1a423aec5e98ec51ad23b9445088011c5632a47eb8c35196632dc4638d67124e357c6b291c913ba3b4457080bf150636b48d78d150bae3e1c4f28f5b13e2281c7788f9d1ffe0b746818c31158a2f7c4498fd30d6e392c45489d71ab648247b44fff86822d260cf812a9f3b09cc7d481950d3e2f1c70f824917e604f485880ef22ce46e463c86751e7a3a147ce8d1b18622e348534bc597e6387c5e38da50d3a065434f8baf0d4209248d98e611f52399c0a486ad017e0a5c5e28b49045e08c46168c4906260d0416e8c31235e1a6c0118fa51f2603f40cb84e321b946be8f591aea0f337845e38f1f032a1a7c5d78e1f216a0bd419292151a3636845d984d31e8d3c7e6d28de1178e484434e8e1f0d5a02fc771824917e63c7c83c8177208a1a6c63e806301123ffc78786ab1e0247ac8ce921720753c7e6f08bc7017e387c5f990b506660bcc17a83251eae346c6d08db302f2430434f9215175e1adc3508149176637648b38fbd1e3936ce5e380bf011201fc0ae8125243e459c6e48db2a1832f1c05f8dff21821a8485891551b6a3ef46714de1a4223b8c6148da51c3e09245f982910d3a37840ca869f1e3e447c35090f10d6e18d4271915f0c4a19b48738d12a23f131c217910c9e3f37840ca869f1c3e484434e8f1f098e10bc8864de197e6369470f82491dc631ec14892110d3a02fc6f0907902ee411434d8df51d021adc624911f16da0d0416e82e10d5647ac85c86a1199e353434f813d22d937865f98da51c3e09247718c7b0522484434e86ad017e0ccc1798de10d42422c34f8fcb00ba05246dd508b8d4202fc705920f1d0204ec127908a9bc3387c75384c71bc23a9434f842f221937866fa8e810d6e095426d86551a9a18446f04ea59c62094435b842f1b6948465f98e1f0d52345405f9211178e1a747528c871d4e06547338d990d3e19d48868dad216245547a386a10d3638b4850803d1e823c0490c8b8f170a03f2908cbf31dc6387c3548d15017e369412482911d4e1a7475281951e6a1a7c31a86b71bea399c9088b7d0616011401e83410d561a6c7cc8c22a4231a842178bae9d4b387c3548ea5085e48425bec097224e067409e9123024d3b8e771869d218e2df46a54ee3817e3b8c35090c71c3e09245f9917f0d5a081c10682090d5617dc8d08bc7013e09dc6dc81950d3e460c8d98bc51ebe31f40448f0f20be04940968f011f523df27afcee30d42468413b917f1b72065434f8b4917e6387c5e28249218e081c10686ad04121aac2fb8bc7013e460c8d980bf1cc23ea47af869b1b223e940118f7d85ba043c7e24f5f97e6387c8638ee30d421a748bf8da5040e083435682090d5617dc8d08bc7013e09dc6dc81950d3e460c7308b4908ee11fc12491b31326257448d88d1201a31bc49589331a423aec5e98ec51d9a3b944508fd71ec620047158c35196632dc4638d67124e357c6b291c913ba3b445708a75141e2b1454191eb1b5a176c30889e51ebe2af47be89f11eb6281c35b8e4b1de20c2c1a082dd1862340c7e9889313ae22a47b4c9ed1186280c8e28edf12462c847778a871dd23d748e08ca513a63ae44f48f691cd53df634f84d322053d7e7c38fe71ebd36b66cc8dad0cea3d1a5a4cbc71c3e2fcc66b8b491e85) (ReplayFast.packedGroup 6 0x11ec05f8e1f20b63f3434f813d04922fcc69591cd178e2e5c78d86b6972f369490a813d0d5a11ec23e905b239a028404f8bc71c3e41945078c7b0d3a15c44f286a917e609241a082d705ba02fc6958b970d4239846188fd3132625747e68933123623444508d03235240344638d67124e357c6b291c913ae27b4400869f1c5632a47eb8c351966224c45488c3238a248c7778ee92382274c4f48a051dbe3b3c4958d211d762f4c4ed89f114123bc47628ed71dca3d647798fa90d5615942b48ae1158a3a745418d5b1fc2408487a8b21194a2a1c9028e711dba39dc54290c318be39ac75c8bdf1c9539c66548c351966224c45488c3238a248c7778ee92382274c4f489ff1ce23e1c73a8c2f18a63ad465d520588fa11ec05f813d240a3e940878e06a39b2fcc70f8249017e1a746958341172e1a8473391270242021c269842f239a3d3a5cbcfcd217a1a7a82dce1f242a1ab423d813d017e416c5cb8321011a04925cbcc7b1b4a416c34e85710d52028404f86ad242a387c85a8da31b420bd4179847b027a11f483286ab017e3a741248bf31ee22e5c3508e0b0d3e18d435b8fe122c23dac6ec825104b23bb46fb81b302223ce27b5c6b7052e3c748638eaf1e89458635081470216458482f4b978d5a2fcc70f8249242a11ec09e847d18f6416c34e85710d522f1c85a8da31b420bcc5cb90bd0d3d2e5e05f819522da47cc0bc9087172e373c0be8db519c5416e35692151c3e42d4179847b20b633bc190918d0d363dac3508e0b0616458e7e7869e9ed71ab423d847d1c3e04f405f8d1f20ca1aac34e8f6b242242f434f505b9b4a31ec74e8bf31c3e0924149828d169a4854356847b027a11f483286ab212242d46d18da105ea0bcc05f8f711e8a416c3508e0b0d3e18d435b905d04a2458c13181b31bee3754088810f0216463c01c803d0d361a748dd8f6aa0b71ab470f847b08fa31ec179869d0ae21aa482d90bd0d3d416e6d28c7b1d3a2fcc70f8249052602fc09e819516a645b40bc86b705ae41ac78290ad0d0e373c82d812aa42b48543518bc71c3e3d0c66c86a118f2383c742869f027e3822707cda5242a1a8c63d8bc71e86372466c8cd71c1e01fc0318e9d1c3e09245f98f492076364a63cd2150d462f1c7a18cd71c1e387c0b58cf718f1383e90a86a3178e387c7a18cd91c1e3a143508e0b0d3d383e90a86a3178e3d0c6e48cd919ae387c1248bf318f234ac1a086770cea383c05f82dd02e6376c82e8da11b4531e66d28c7b1d3a387c1248bf3242a1a7466b86a31e920a5c5e38f431b92336477685710d5242d417982f51bb231e46d186b71b2639146d086350d120204729869f1f4203848e78e0ca42b48543518e1f017e482467b8dbea41348546d28c7b1d3a387c1248bf3051a3d2686386ad16663a5c33b8dcea42b1a8c34e842f19a92d761248f6318c6458c5ae88010fd232a268ac6b705fe096478e4c7b98f61a8a5d9ccd51e86134467b8d2a9fb7095412e8e8098f71a7463d8ee308f61ab2867cdc9219d38c60ca8e30a19f13547765095985e0ed484a506188f63b8e2678d4098f731ec3518e1f04922fcc77190610d5a02fc6958bc7219e11f466a8cf71e85433e70f8c7b178e1a8c34e8ee317e609248308d2b1a7a1ab486786ab19de3f6c75e8f43176618446c6830b217a1a825d9cbb31a2a1ada5d9cbf320c2387c1248ee318f61a8c69e8bc71a56433c3558c831fb5345663d86a31c3e09245f98ee320c234f45e3869d1a56433c3558fdb061642f43504ea7a2ce33dc89b5061817e418470f8ea71a2a385c17a90b518f61a8c5e38ee30d5a334c2ee85d71b422ecc90a83211e9148565e386a305ea42d45f986ad19a636845d9891b11a20bcc6708c6f125622844f286a915c2264c050809f15e209247628dcf05ae2b14681921123521a7c49988c7242a34846b386b71c963b5c49392091ec23b946af8ca51da62f4c7ac8ead04e6097c6ef8f0101fa3cf472b8b9520f9377e6ef84a31c923d1a756cda505e6484434f92150d6e356c400869d1c5632a44998d031d56283c35588a1216a2fcc3568cd31b420bd44c988d104922a0c48d82971e3a44141178f4718c630d465988931152392478080fd171e30c47568c43167e34c464e90991cd23b22724c4131e1d2ece1248bf3243e44dc8b38cf71b92373c08e8e451bb62eca753cea71c3d31ee5f98da51c3e09248308c7b05223b8c7248d2b16da3a0435690cf0d561a8c05f8e671f9a1a7434f842f1d7a459c7db8c29185a3fa40a486a09c931a8c05f8e491c3e0bcc6d28bf304923b8c71c8d150d5a1aa42ee90ff1b9e0b5c908869f16a201747e54b51a1fe36948308e1f04922fcc1468e491c72345435486ad0bba31ec7718b50a41b3c04011920ca1ff41846d28e1f04922fcc14690b51c920a4471c8e170d5a43fc68a86a90d3a17741798d1f064245c40958125242a00cc01c86b704be098c1a58e571c0e03f48f68f7a96a30bcc6d2869d05ea09245f98dcf05ae484434f8fcb16a242f43508df71bde41e2908c19522d938e67538e1e9e3f17747534e499b4a387c12486ad1c9234542ee86a90d3a3c7c02e81651f9610bc71c4f1f9b4a2fcc8308e1f027a1a741248c7b05223b8c78f86b7242a484434f4f1f84a23c7a724cea71c3d2cc65988096a0c31a8c70f824917e6))) (q (ReplayFast.packedGroup 6 0x418670f8fd918f6485439486a90d5a177434e842f05e61a7c753847b1ae63d0c05f8cf69d4f02fc7538d1f24213f667ec86ad20c21a727eccfd9242a1ab470f82f30bae416c7768db30d3e2edc6d28c7b0e521aa434e8e2b126618445e382f50ad2174c3218e9d04922fcc35b8d8d2192138c8818d0f1e76484c6558df321ce2bc416b8e51052e12cc1038ce09fb331ec90a87291b4a416c35685d71c3e0bcc7768db31266177434f8bb70d521a74715813d0142027c5e380bf1c2e3a741248bf31ab63f847ec833305ae2bc467084d51fd1338663d92150e5227946d289931236234435685d719c231bc4958ec51a423b5c77285dd114246a44638d67124e357c7698bd31eb220046548e1f027a419450786ab0c222af4050809f0d521a742b28569158a2b8470b8a830d4225748b08fd7240a35946188c3523923f4c65989dd13ae39c444989f113da3b744548ef31412230c77891c512463bbc77491c113a627a450290f51dbe46227aaca851ea93f666e7812502562ebc01986a102223f626d9c13d242a177405f8e1f05e631ec39486a91c2e09245f981952422319416b8dcf1b66442c8604eed9b4a416c5e39215017e387c17a82f318f61ca43548e9d04922fcc66c8f430d423724776901b1ee2138c6ed869f1b2601fc6ff4f718d5a1adc6ec82971e46431c1048eaf0d563dc46f3505b9c3e0bd43568c7b242a190c6d28e9d04922fcc149905b0c22375c6fa8fdb02ca057435b8ded1e761c8c6e484e31945375e90a86ad20b618446d28c7b1d3a2fcc70f824905260bd434e85690c86375c35b90e71bda3cec39184e323de1a826ebd2150d5a177463d87290d52416c4008611157a2fcc6d28e1f04923a7483886ab1ee2283c149891b11a2175c1798ce118de24ac05f82f50d3a15942b488a1158a2b844f2864315063b146ad825104b2375c5ae907f1c62318c620869f126630d46178bb7219e34846598f8723523b5c44988c71152359c4618927238a357c4918ed31dde314476a8c5b1eb2463419982d715e247640aa899323922cec6528f611c960d4475986611d512cee4c990d3238242f44ae8ee8a3b302fc0bc91d918c946365f98da518f63a7490a87290d5241c43558e1f04920a3486386451b9e46342c8869b1bd2302c2698684a0b71ab45f98da51c3e092463d8e9d242a1ca435490710d563dc4507828d218e0a4c17985d7158a2b846d5905b15e2373c16b8b3b00c237d435b8ca11e96182c6219041186238542718dbe9c2b31ec90a87290d523f4c70a88011c3e0bd46d2805d204e059448d88d10bae0bcc6708c6f12563b142ee88a11a0646a44638d67124e3b6476b80bf0d3a15a44f28e1715061a7c49a8dd11ce6357c69a8c671da6264c0ee8cb318a22f4c77a889319320c0c4548e8118c62dac7348bec9677387c5f98da504921ab463d8e9d242a1ca435490710d563dc414690c70d3a175c59d86b71e963a8c34f84e3179e0f647a14ea3817e06540bc8ddb1b7d2cee90a8e1f17e636941248c7b1d3a1ca43548293017e0bd412882591bae38c434f90cf1b7d3f660838e06a0b71ab45f98da51c3e092463d8e9d242a1ca435490710d563dc4146820d05262d3486382f50d3a15a42eb864320b637d47ed81650d6e30247608fd91e95416e3568bf31b4a387c1248c7b1d3a485439486a920e21aac7b8828d218e0a4c05f869d0ad2175c321905b0d6e439c7a58c090d42382c7ecc69f1fb2138c5e7505b9b4a31ec74e8bf31c3e092414992150e521aa434e825104b2375c718869f219e452290ad2150d5a416c59d8ea3168e1a8c35b8e1f19de31ec34e85710d5215942b480610d3631f409e847b08fa11dc23f842f017e419468f86ab1f760224092812d20e60b74908869f1d0a363431a86131a2641b47e18f37179e367471a8d791e02141c07e8dc7058630bc67584930d413eee35b8e1f19de31ec34e85710d52369474e824917e60a341498fdb1f761a7c7428e889f7702fc0ca8fbb24223ea416e8d5103c6478a5a3cc7b20b61a742b886a900c6369402e8e1f0492022c6eb4ea38d463a8c35b8b3b17e6369470f824906821ab46958c7b20b61a742b886a9242a04f474e847d017e0b7416b92110d3e18d42718e99168e3c6c6898bc71fb60a4a751cb3b17e6369470f8249068241cc6958c7b20b61a742b886a900ba018c90a813d1d3a37d47f08dd7052e2f1c04f80a10112431c3518ea31a9602fc16e82d7025a484434f8baf0d42458458b4b3b98f6416c34e85710d52017403186ad242a04f46d28e1f049242d4179816b0d4611ec23e8b3b19de0c8468f81252422022434f8dd71f9d2cee70f905b02d6485409e86ad17e60594351847b1d561aac85a8c7b0d3a368c2b886a908fa421c17985650ad209247b88b3b0d6e18d434f916d01c20b5c835919b1b9e1a842638655215a3cfc7cfcf9f0d092cee3568bf31b4a387c124905b02d6485409e81650d4611ec75586ab1ee242d463d869d1b4636842b886a908fa421c179805d00c63a746fa8dd7052e0224863812d1e8a2cec3458f6aa0b71a8c90a86ad027a31ec70f824917e611ec23b847f017e419482d8e671f9a1a7434f8569172e33bc7428bdf0d420c2c7ff819f0d6e36348398e2d0c6a40fc3098e610d352f7e05f8fcd0d3e42f434e4e61a0da344a5cbd2150d5a) (q (ReplayFast.packedGroup 6 0x342c34d80231ee540a670f86a118f613348fe8b431b2602146f791fb0d663a1c6bc90291f5e337c6d78b571d513e0e7c186b29f031acc32890351866185c7c04f4b8a76397266fccdf1e9630cc3288f270a421a127d7c4cd2052049409d8f4b1a5a431c7d78294a0530cbc6798cdf20512d0e6e48c929f1b31ec0af8f8c99b31aac2c88cd90d093996736830b19e5459601391650d713e3603f80891b260494736832719e5328e0318ca320563e32819d0330d65387e23d8ee30d39461e63d91e923fa393424d4c1d983a461a665cf090e2a36727bbcb7b020143be74390eea1971a8c35690cb0d3a1acc63d84cd1eee189c7d886a9199605b470f8e6516863e6c8328e9d210215a42b28d390d553e9663d8c331d3e312c34d80231f4a3f7c1618cea9a731acc14690c71a7231ec0b68c7d00c601840b38df5092e1a6c35b8d0921ce3e7c70b864301ee3c0484f8c9b0c222f545df8ded235a40d27cfc6b3099a189c6d18f451af21a1c2488f9e9a7331ec2668c7d0c4e126c03180611bea1a6c35b8451089635e487390351e8a19443218deca0cb1a7463d8f771996387c6428e1720c92eee2c885a11d4e1a7c8ca8e4117f62eea832cc7b02da01840b3869b01ee3c048704b438d66189c0b68fb10d5210d48a1856f19ba385c0b380f699971acc63d86271f621aa42668e871995387e09e8d26a13f31f463d806300ba018424b909f1c3d432e356869d0d6631ec3138fb10bee1aa43559081190a18546934e659a8a023c795833502493dde3518c7b0d66189c34e8f771cca432c35486ad19971acc6658b4297772eec6174b599fca3212732c69d1cca2d6483286ab0b4e1a7469c91a50d523ddc8cb921b16b21ab463d86b30c4e133405f8e6505ae0b74908869f2152419435583271f360ecc3428d811d3a15a41469091040e08347d1869b007a008c71680971e0e2c8c59c81e11f893e8e35586b31f4637a46158c0b185e309c24385d320dd36067cd8c7b0d66189c05f915f0d6e094412c8d810d3600f40118b311f29360663d86b30c4e457c35b8c1f1a36321426686850d560ecc8f58d811bd2431c30b8dfb219e45226c0cc2b18163a7c753849a96b346943548f770d3a465c90d86ad0d6631ec2668cf50c4e3cac5ac85a70d552d667cd90e520e242942d28b6f16b1486e7328c7b099a1acc31380bf076610d48a1856f19ba385c68d8fdf0d3e46fc610c4a31e11469634e8c7b0d66189c7d886ac9a7334e434e8f77232e399463d84cd0d66189c05f8125008a1aac2d391a4984f368c7a28c2718423a7c90d8c3296b331ec1d986b30c4e08c45ac8def185a1a846208d811971469679591a50d09399609e8d26a32f1a748cb90690d59465e63d84cd085e44da7bbc6ad0d6631ec26686271d0d33666058de8a437124424d51a599de0d025a1c6b3168617741468e9d1b3132e6359865b0cba32e46984ec1a26e339a753c63b1fb3121c6174d398d6631ec0b48d391fb245640b786a31d4e1aa476091a51d3a3d5c3568c7b027a189c23e8ce701ee3cac2078cdca34b1acc63d86a322b2189c83886ab234a1ab2760c6a31a4e1a72753c6ad18f61acc3138fb10d3934e663d86b31fb245640b786270b3e3cac3568ce7027a34e27ecc4cd0d4531ee63d86b296f703ac5bd4b539d0a3d0a70fc28d0526431c6ec8f4b0d6d48568d286aa98f71a8c63d92150c8a387c356869d16a633bc2178fd91d0a3d0c7a38fcf061613143504bf39e6e3e5e6ce8e351f2d3f6670f8c7b242a1ca435486ad0bba1a745a9842f1fb21a7c0ca8bf3027a11ec7538ec105ba486a5f9c69f032a387c34e8b53085e3f645f98cd719b23d0c3508dc91eee3de48cb813f233239925f9c69f1d82387c34e842f1fb209245f980bf17653b0670f8c7b242a1ca435486ad0bba1a745a9842f1fb209245f98ea71d820b7469e4b539fb231ec90a86ad0d3a15a42eb85d31c3e09245f98d2b16a61a7c8e6861123e61adc6c684e3242547ce63d92151c3e1ab42ee91f3178e36941248b530d3e3f645f98d2b2266474c507872913ca264c354869d175e2574499891b11a21a8480688a106820b748d98d032352231c6b389271abe35948e48e2b100232a47eb8c351966224c45488c3238a248c7778ee9238227644f691cd027a45846188fd313a627a45028edf0c222af423f84770c2e31bc4958d211d762f4c4ee89f114123bc47628d691dca3d6477986ab017e028404f90730aca15a42eb85d3158a2b843218e171d3a2a0c6ad8fe121ea2c849028ca5150e1a6c7388edd1cee2a148618c5f1cd63ae472584e32426440c34c867920da37a479b8c051c6a3e5c72f51cd9c3e09247ec8bf31a56349c34e51f39fb22fcc70f82491a561ab434e91f308f6349a8f9cda518f63a745f98e1f04920a4c5a9869f1fb24854356864323e604f430891cd1bea3f6c35b84e31e7547ce7ec8bf31c3e09246958d270d392d4e7ec8bf31c3e09241a092150d5a177463d87290d5206545a98bc7017e45ec8f986a096a7387c90a86ad0bba3f640ca8bf304920d046958c7b0e521aa476080bf05ba0b5c091916c9d83369463d92150e521aa474e8e1f04922fcc146820d05262d340ca8fd90c863b0405f904516a63f6c60486b69fb331ec90a86ad0d3a191470f8fd919de10bc8308e851e863f3c1858fe90d41) (ReplayFast.packedGroup 6 0x1acc34e856f1e8e346c5ac92031e113dde7bb80f6992b10c47434def98f6189c3594e879c3e31ec2668e871bde2f1c64a869d09aa0ecc34f90b119ce02fc3598d4716b215a466b848d096a30bc755906919e9335e7438c7b1bde1a745e384cd192a42c467384d50d3e02fc5ac8e9d1f621aa426d86b719ae028404f86e1032a319406f80db228a1aac61b86b91fc20d7c88e4c3798f613346f7869d19ae387c1d98e87192a42c467384d50d3e3ec435480bf032a31948a286ab01c241a424d86b3178e2d642b48d4708fe135c26c8c37006646746c2912f1e02008c6258cf51802401c6ce869b185e3e2c74f86bb0ba614dc6134b5996b21aca673c6270d6537be6f7869c9d573aac6738f850d5537be7438def217a1a7a6f7cdef1c3e432c63d84cd0d66189c64285710d5202fc743819518ca45143558e8b0caa1adc1af911c9d171acc31384cd1d15321634e86b318f6189c6f78c850c2a385c68d813d1c3e432c8f48e87099a02fc60f848b1a62196c67a86851d562eec3554c1f9c3e31ec3598627017e360c3548def190a307c68d90cb1d0e390485e869e9c8304f470f8e1708fa47a463d84cd0c4e126c30a8617232a3f7c7f281951c82008c2778c6517f61a6c8a28e9f0d56336432d9007188a1a141978c2f217604ac8388e829bdf31ec2668d410d3944be09282dd1b0941c608984be9d0f31ec2668e8720e617dc3559071225e335a838ce870bee1aac3508c7b099a41c474e86b3190a176c3548def214a1a740b6842f1d8141c683886a918f61acc3138fb10d3941c674385f70d56091c70f80450bde41cc3508c7b20e236bc6c5922103721a6c5ea80cf1d3e31348274bd58d6e17dc3558045048e41cc6c58daf037a47a42f985ef18f61334359862709363e0c8978c3319aa2f542068f149d0f31ec74386270d65332e665869c9d0f387c3508c7b099a3a1c86d80cf23fa2f1c66b90b122aa32548c98f8d0d3a3ec435491110d6e39948b08dc323f604fc0b081570d3e319486e90330d3600f4011919ca06740cc06786b31d3e452c6278c0118620b747ff51fb8d52028404f86a123f6364c72280811bde044408381251fc22c6a6e1d1fd1c3e1a8463d84cd2162436c0679155192a464c7c6869d1f621aa488886b71cca45845e386b306be30046e1813f02ae1a7c8a5869b21ca4874355514ba0661a747d886a9019e1acc74f8c4f1f5203dc8a590d719b9370e0418d92a2232f1c70f8c7b099a47846ed91110d3d47f663d84cd1c3e432c8fe90db019e3a1c350869d1f621aa46e18df90d6e0d7c8f5813d16f648548938045223a1aaa90ac6a11b2637bc910911d0d5547ae693869c9bf3370c34e8fb10d5231ec2668e1f219647f486d80cf1d0e1a846fc8b7b23d60cbc90a8f80a3d73e0c06786b318f613346c8912f0d361aac74f91eb0ca21a147c8859121712dee23e813d0d4231ec0af816723f6364c7228c6500ea01b46f78085020e2dec8b24df99b861a747d886a918f6436c24b84cd0d4237e460b813f1f5633cc8ac92158896439490a4c178d661a7c27184fb22be0f647e14cf39f063ec43548c7b099a387c86591fd1d0e1a8409f8fab1c8a45640888cf30ca230cc74f8c171922342c34d811d243a36226fccdc30d3a3ec463d84cd1c3e432c8fe90db00c2057c34d8e45089637e26e1c69d18f637246e150db8d66387c3508c7b099a436c5e38cd72162455464a91930d3a0ecc7d880bf0936351c3548f8d1e0a444434f84852066121c271849d0d6e322c6698eff1cca18442b48c331c9a30bc32c81130d0a2ffc7935111832a3eac843911101c2472c88950db98f6133470f90cb23d2126c78291fd0d661a8405f90db0d6e0d7c7958c01168604f423e869d1f621aa4649901b230e364c8fd8111020e01b46f78fa9244243bc355820d040e168435c80211fbe1a7c8548fd8992731ec6e48dc2968731ec26686b31c3e432c35b835f180233cc78291fd0d422d0c6498cd51b262f0c34e8fb10d52365c6f78c13090a43bc64b8bd91b55436e70f80bf18f6133486591e909361a8486d813d08fa1a747d886a921da310c2428bd50d3e065484391450d563ee48c381111f52478c8ca802319353ee66e48dc2a1db387c35090db0d3a3ec4354847d027a3e0c05f8c7b099a432c8f4849b1e0a47f43598e8721da406c8c38d9323f60444083807500da37bc7d491651f2219446198c4b1dfa48447dc4f9199e645641af8f9122c5459663d81671d0203dc0109164a1db31ec6e48dc2a1b7387c05f8c7b099a432c8f4849b1e0a47f43598e870d422d0c86d91871b2647ec083807500da1a747d890ed0d5237bc7538485092241640bd91591e5630042d28c2ea0b31a7c7408ca31f5a0a5406f90589d4f3c1470f86a118f6133486591fd1686364c7d886a900ea044c08890db017e3a9c8ac8d2d02f640a434f8e8118964662753cf830d6633cc60086511a6230cc2b48c4b1dfa3a9c6758da10d3e03846474d9798f613341af8cf31e5647f435986a11686364c6f7922121de365c3558dab1d2e330460e4f8188fa04f47c180cf0d6631ec266832f19e619447c08fa51f723bf2648c0cf0d6631ec6258efd089a114431a869b0d3e00f46484df98d521a8463d84cd23fa2d0c6c98def00ea044c6fc80cf20520444354810b1f52312c60b845119d6)))) (q (q (ReplayFast.packedGroup 6 0x32a46588cb7118e359c4938d5f1aca472444988a9118647144918eef1dd247044ec89ed141e1aac767892b1a423aec5e992011d8a35a47728f590d521acc6cc8d310bae185c84c8d71194a410c8ba8a8313d2420c4e9869b006e380a5fcc6a118fe2c7472281b5141e25744c989e50d521a7434f8e2b126620a4400856f0ad22a0c7f0916b208620446528abb069e0a4c5928bf9231638f40538c391e9a3d9c0078f5296a71a7483a842f0d661ab48dc90b51f621aa417a82f3032a1a7c715893302d2246c0aa882910022b844c98b53217a349c7718dbf20363914350895d20ae2bc446884e31f5233ac8068d030d6e392c1af8d5b20423d845628ca5171a429c6718eb11b4e2a0c4509042971b27943548fd3126631bc4958d211d762f4c4ed89f110021a7434f8e2b195232c463488c71ace249c6af8d652392275c4f68a091d8a35a47728c991de61adc6ad88930d662e345c58cdb04b2350c61a91d71156230c8e289231dde3ba48e089d313d243d4541856f1d6209e413a84a31e7a3c0486851d1a086469a761c6a119da33ac8398ec2a0af415c3504d898d5609146c45043995232c465b88c71ace249c6af8d652392224c45488c3238a248c7778ee923822764637892b1a423aec5e98ec51d9a3b944ee8ed124023bcc82191d11a86476a5dccb491e2535f6665869d1afa169c1fb8bb9083636f463a8c951e1d482e6758f51241604b265ece5b218939fe73f8cbc97c32f8478b4b81a06e203a653c69d20ea10bc20d9115194d340623e8cd4a17710246ce8f0f17d62fdc85d4ee79dd23b9c4ae905123ad3d466758e28a22f169c88b4c7f98fe3d42905cc750d56169c20d4e5b8b4a0ed420d4c618d3a10bc630502b9b92376435b84e31bb6136c8158e5b1b253c0e5fb90c4a05f098c8174ba39ba22e7c5d18ce29ff70e547fd50ab9d7e10725f4cc7502512f965f28be9075642aa84ac3c1079a425274ac5a51d2940be12f902ea23b1ad4269911ca403277490050778d3631f4065900899cb010434d842f22a536de83a86a2a033372427184db20321a7a8adca1103f6283a6a5d0731a9541d674386b520ea1a748ad8c7b07661acc2b78db720e60b8435686ab0a7a339434f90771c2e3cd47a28c7b06be1adc3448f0299cb1a742b7843518ba33941af920b0d6e16ec8af862d1a0141de63d8e870d6a1a741d9915b20ee04f4359910708ba3c046db82d7032a2e026dbcc7b1b6e3a1c35a824922b234a283bcc7b0d3a456c21a84cb19a936de3568e870d6a41d463d869d0e1a1adc8ad84351b6e1a84188831d076641dc68286b3220e3dd409e8d910d360e0435482c50586425a7bacc7b0d3a41d46828e1722b61acc2b78f3520ee3a1c35a870d0d6e10d46db86a1063a33547a18f750d121aa47128fa10d56011487c86e7058a0b0c8274d05a0ea3a1c35a870d0d6e33bc34e915b086a31ec359856f1a0a34ac34f8e850c6a36346728d130c223404316864e9a571a7463d915b07661acc8838d05017e465270cc6b719de3a1470c4d0598f61a748ad8435099633527bac5430bb63dd4682507598f641d474386b504924564695507598f61a748ad84350d6615bc83a8ce51d0e1ad47428cef1b3e3d0c350830b22561adc31a8d131a0218b432786110d592e0607b80f91702374283acc7b0d3a456c21a9075099644da83ace870d6a41d416e86ad18f61a748ad86b3237e1a7c1d98d3f086a3d7470b8d8f1dbe02fc6ac4edf832a1a7a7aece870d6a31ec34e915b237e1a7c16e8dd10766441c780819523cd41d663d8e870d6a456483a51bf86223de435084c1237d34fe3568c7b0d3a456c359856f1d0e1ad4124847d0bba36646c78d3ea2b731ec265915aa12f425c676515ba2b63a1c35a8f5d1dbe0d7c8f04edf98f63a1c35a824922b23af47a34f5d885e1a728adc69d22b610bc7ae86aca2b73a1c35a8c7b22b23a1c35a824918f61a748ad835f0d6e3b7c16b8d29085e0c445ce4edf98f63b7c76584cb226d3b2e05f8ecb0d3e3a1c35a8edf1fba1aa468e82dd2421347674386b518f63b2c8ad835f0d6e3b7c7ee86a91b6e1a8434f82491a520c4c05f813f032a34747408125025638040448085045e041c0cd9059194601a461d4fdd98f61acc34f869d076615c405f8fdd1b8a1a6c01e81951eed3b7e217869ca2b73a1c35a824918f634f4265915a96430b5c16e916d1ab2451c354515b8d661ab434f8e870d6a0b7476582d70d3a10bc63d83b3226e456c66a80bf1ab1456e0ca869e9ab3374434e916d1ab2456c3544fd5878a3f527aec47b18f6132466a512b99de44aa7b1cc6f1d6e35a4772892b1a423aec5e98f591ec632c463488c71ace249c6af8d65239227744f88ef31126283c35588010d3a275c4f68a091de243d47ae89e9150e274c59091c11dbe3ba45018eef1f0e248c8e191c5186a230c8eb88aa9d971ab463d869d099611f42178cd499ff3a3c67f4b53885e2d4a76ecac515061aa44f28fd313da274c50189e91dbe27fc76e8ecb150e32fc8d38ca51ab63d8473b8f549bdf1adc0d78ce2a24717848914e879d0e1ab2711ce231bde3ca2736ce6d1d0a37926f7c1c50d51354e34e8dc50046354a743cc7b1d0e37bc70f8bc70d3a0ecc5ac51e1a3c21ada64acf011eed387e6f78e871c3e31ec64a90cb23d22d6605f84cd226e) (q (ReplayFast.packedGroup 6 0x31d484d8f06a1433c0401190a10d51327e34e83b10d360ed41d58c7d0d3e134c21786b3226e37cc8078c9f0aca18ec8a88efd21f6385c2ed86170c2a03f4354913b204641dc7bf86ab18ea14446f14fc989a61a7421786b3226e16542d285a71be61aac714904707620eac807869b193e159483b8fc922a1411e088810b0d3a37cc6ce913f19963c0474e86a904123ea407e90471afe2e540dc8cea97af41d434e86b31d86349c356847f158a264c21781950d3e2ebc4ae893319a62344350900d18de228441488011c5632a46588cb7118e359c4968d211d762f4c75b8d691dca134c8818e4b1e8e13845eb91370dd2356c5a98ae12152454c34d8bbd0b3e16542d285a715062e0c3558a11186a01046928caf024a417c45482df05c2230c8108d0315de47148eb8f61125235746528d5f1cf6359449291c91dde27749008ee91da23bcc8e089d921a6423c4fc8c5303ee3bac48d81670766354c7834bbd8d6641d434e842f09a644dc34f8bd709c21ab423f90a922a637244998e6d177a42845f3841b083e36745d58e1097cf1a6c35480230d662f9c350901b0d5a11fc4ae88d1201a31bc45090751052200434e8e2b195232c465b88c71ace24b46908ebb17a63adc6b48ee5085e2b8463e83b31236249c6af8d65239227749008ed11de6403c83b86ab141e3e1c5038ef120222ec41e48e5921a2224c74e856f1152230c8e289231dde3ba48e089d91a9e31d484e812d1efe2e6c8108c311f523b7407e916f15dd353e35586a900461a8420e8d4f181a3d3c6f18e230222431c7d48d7ea023404485550a18d3a1acc2b885db21412f9e34e8be70aca31825dec6b320ea1a7421784d3226e1a7c356847f2152454c5628f01177a2f8c5f3856518ba18ec8a88c7d07663bf470b85db0c2e05cc07e86a91e0a41dc87d86ab1752408c75f9184977b3c0435990750d3a10bc26991370d3e1a8485491530d362ef472d8bb5083a106c6538c2f2022303c6068c7d07aa3c140a4837b175237943548f2d06be41dc67d8e231bb208c46ab4bbd9e021a8480d86b320ea1a7421784d3226e1a7c85491530d36257449988d1201a31bc4508829100238ac6548cb1196e231c6b3892d1a423aec5e98eb71ad23b947258ae118ea04b40928111177a47dc408841f186a31f41d983d5195e05cc783891b11523c140a48b7f124e230c8108d031abe47148eb8d65124635748e48eef1cf627749008ee91dd63b448e08c5313b2395462b89ef21b21aec75f8bad0d5628444fd82e122ea405286ccf0106f62ea435490d91f52070407e8dd920a547de34f869d080e404460783fb07922ea43428d931e1219048fb4bbd8d4231d409681111e021a7c34e9075085e403c20f8bab0d760f241bd8ba90d523ea458c80fca01f0eac8074b1998ea1a7421784071e123a742b48b19185e1aac5de83f11e5a364c320911d24330d7c86e9218a2a71a741d8911718ba1aac8a9812505c2402c6c3841b1bca0e3460786bb06f231da805c69d076216542d28df3185e36741bc86bb2016341a8a9c69d0762445c3558c7522a6396c211859521763b3c61750a9a0ea134c34e842f0bee42dc3558c7519ca010472d85950ce21a6c6f990a9076230bc6ce84231d9f0de48054ec39d8611f43564ec38d3a134c6a04cd38d3a10bc6b986ac97072044407840907e2317461751338ae2460267cccf90d692d4e0b1816502aa42d434e9075085e1acc0ca869f16a61ad426986ad215244747d886ab0d5242f469391331e8e340409e8dc91706334c25190d11e123c041d8900897071aa43508e290222042c7d486b5216a1a7474e856904122c6434d83b117063c046ce90c51be631d42ca90b71e552e0e35486a11c5204440858fa901fa35fc8238b83172a3b0a6b9c4cf1ae52d4e17a82f30d3a065434f8e2b126605a448d816302aa42d483a882910022b8435986ad1f622d4c09e847b08fa23444508993217a1a844ae900d1d9e0d7c19683290d6e2bc4095908522be469c0888a830ad2340c7acd0c920853b3e85a869d0d663ec44f289931d8a24cc83a869f217a25746b48ee508f6234441488011c5632a4658847d114232dc767892b1a423aec5e98f590d4240344638d67124e357c6b291c924023bcc23b847f027a1aa417a82f3085e2b846b891031d3242142718fa722be134c70b85d70c2e18543088a831d3a15a45788bb72256432444990431152469c46191c512463bbc77491c113b227b45048d7b141e3bc484c919b19d60cc416b812d1c8a31fc7f08351036a06cc58e8293164a381a6bdc2451af5426657086b30d56283c76e90991fce2f3c81a4d71a0ea1a7434f90bd0d4240344ae847d114211ec468813d216a3ec435482f505e624cc21788290d6e392c6ad830b1ae22dd45bb82c31a0640848a184d306663d1c0928dc918ea364c86e8e5b01fa40dc0118feb0845450e34e8fb10d521adc5628d5b1c96264c450813d1c56200457086b315e23d8465290431506450c2b78dd30c2e185484182e1048a373a841c2c30d6e1a7435590830b3a1a6c2dd802304ca38fc07e4d718d420c2c806895d1326234409e90b50d3a3ec417a82f312661a7c4148ae10d66466c7a88ceb20e60ccc19882d7025a391463f8af1158a340c61881b503662c747b08c431ae23a745fc4d718d3a3ec44f288011c56) (ReplayFast.packedGroup 6 0x423605b814102f13b9e8628d9c9dab10bc34e4b81970220428b9d17317a731d41c98124965f2cbc3594ed39f621a72662d15912352e7e5cf8b8501fd414631285a51e5535ae6548cb1112622a44618d6b201a475c82886a0a36f46a46548cb1112622a446491b71256348466289271abe3b4c5e991c512463bbc76a8ee721193ece63a813d20e611bc7d950d59a2a435267cc6b505ea090467c4d898d5608246c44c779022203c1fd8c769cf3136c73c4cd399a61adc5a9869d085e1ba40ca89930d3e42f488184e3099e132c2698dbf182a2dcc23e86ac982b1a747e386ac96e704f435a86b70d3e138c35986350d3a1aa45b98c8322be483470b8c1501fa3e9c89d90eb1e6e405c1e283c90d5a11dc70c86150c22185c6868d0f185e2fbc5f88c4b0d563be478c8bdd1d7d312e35a82e1048a34a27d3c69f0d6a1acc3568e191e212dce35488a115e21ad448d895d0d421adc34f84e30d6618d434e9075085e20a440085650ade15a4356847f08ee2dcc7d38c4b058a422416e907b0d363c44677912b1a26184c3078fe31af13c4635a82dd1e221c0c7894fa78d6e1ad43568fa715062284806813d15e22344400869d0d3e38ac6548cb10d6618d44998ae11d8a3f9c381824122f2432468191d09d8b2794354893318de24ac6908ebb17a63b146b48ee5114232dc4638d67124e357c6b291c913ba3b449008ef3027a1acc35b869f0c6a1a7457083111f52340c61888931fa6469c45489d7118627b48e28a0912463bbc77491c113a627a487a8fb507560f047cb90169fcf2794354893318de24ac6908ebb17a63b146b48ee5114232dc4638d67124e357c6b291c913ba3b449008ef315e21ad434e8d2905ae0b847d48d0318621aac50788931fa622a44eb88c313da471450489231de23bbc77491c11dba3e1c7f3900f17e52dce359856f0d5a2a0c2b4856513ca2574499891b11a21a848068c6f1256348475d8bd31d8a35a477288290d3e38ac6548cb1196e231c6b389271abe35948e489dd1da2480409e86b715c2310c5b98b7916ee37ac085905f028e340c7a88ced18fa31d444986ab141e41cc45491a7118647144918eef1dd247044ec89ed14123bc47ac806520da3c8475a9039185d3ad66548cb1196e231c6b389271abe35948e488931152230c8e289231dde3ba48e089d913da31bc4958d211d762f4c7628d691dca277476892011de63ad41f88811220141b634d86ab08ee11fc35b869f09c61acc31a842f19de44ac6898fcf0c2635e42fe860120da3fbc60d8c191f8647d46174cd396a61a7483a842f105220043598cd311a23b0c35a8af1175e132c262891b0d422574762900d061631bc356892b017e3b340ca89930d3e24cc7728e2b1a4232a475d8cb117a646e409e847d08fe11dc27688a1196e231c6b389271abe35948e489dd24023b447798d5b1ade0d7c8968cf91e2645e43558a0f1a8a090483982dd1a06224c45488c3238a248c7778ee92382276463f85650ae215bc2b489e5150627b48218a091de2311c6f5810b20be051c63e916b2039311e354869f158a1a7457086b3204230c47d48edd194a3e1c7f38f61201e30bc7258d9d0c6a3c04623901698ff09046a28a0f0d560d7c34f86b30d3a1ab405f86a1061641d42178c7f186238d48c08fc71e961a6c7578d15185a43547094e3593ca38d44f68a091de131fe35586a10d3a310c6f5810b20be051c63e8c7f18ea3c247878421174e0f148b583f50d7614dc77c8de317e2372c6984e358d5248341af869f0d3a10bc57086b3204230c47d480fd1c6a2e3c5c9920704de0a0c78e8edd0c6a3e1c79b8c61174e3f52903c6b30d3a43ac07e8b93171e1aa41af869f15c2481c140827f04da3b746fe8f1d1f0e310431a8c2f1e6e437c7ea5207a40e03f28dcc19512661a7c66986b30d3a3b0c35a8b5320ea2ebc26286a10d5a02fc18584cb11a210bc4148801237236fc80d84e322462284857914719a942be5788ae109c6392c7b086b50d420c2c80d8e2b12ba246c1af89930d6a2b14185900d19f23c4c16b82dd1a0640846188ca52282356c12082711506410a8a0d1412209448e35a86ad06161acc07a80f30bba03c4891835f19f23c4c8bc907305ba42bc5998c311d5e3b1c7918b9104da3cf2891c6b5224633561af8f129843308479a4baf8d3a10bc5d7813d19a92ebe76186b506be41d434e8b531d86334c3568baf0d4233e46a2842f0d6a0c2c78986fb0d563fec34d82dd017e45e40ca8cd51e8e1a7c23e8dc909c6428480d8c3121ba467c07e4baf8d3a065485e869e9d87334c34e9075085e3b0c35981950d3e2ebc35084d31e8e349c89b86e916a61ab45eb8fc9193e106c20f8c75216e049466586a91cda3c040118c770d36303c88b91211bc939b67618cd320ea134c34e842f0d6644dc0ca869f175e1a8437486ad1f922d4c6938f4717ae327c20d8c7520be04b40888ccb0d523ea485b8e6d083e31748818dc901fa486463b913f0ad20f6c617904707e21aac6c98ffb02a61a6c7bf8e35163144fe3598f09227e128c3128d1aa433303c1fd8de52432364a665c69d0d6615c466585db21ed327e356869f09a61a7421786b3226e31f41d983b102e61a6c7828c9f2142426c6729077216e3c1c35481cb0ae2176c29c8be11cb9426e34d86ab0a6e17dc2878de31e32))) (q (ReplayFast.packedGroup 6 0x392c1858d5b22d234ec7b08d7b1a2a32943558a0f185a31040a481790d3a200463e8b55200215c42b4907f0aca364c88386a913ca30bc0d78a831fa632647c38933132646da8abc6b30d6a0bcc85a847d1b4e455c67f8b2f0d6e0c2c6bd86ab1f4241746d0d15d223533fe6d3847d19a61a7c09f8cfe9dab1ab46698ed5205e132c7a184cf0d66368405f8fbf208a1a7c63e8ff918e230548834c7182ee052463886b519021adc185835f19f237647888c4b17723c7435590731d5e14f47a24ff98ade1a726d0cda118e21ad45c38e331ff136866d086b31726177479a856f0d393fe605f8ff923352e4e63886b5017e03fc5c98e3319da3fe67fc8f109dab1ab481784cb18f620a448d871d1e86133c46884c512ba2bc435a900d0d662b846698c711daa41cc16e82e105ae38cc3558a0f1bb61a7465680bf1b9a05dc0b8869f1266340c690847d0bba352c7178c8918ba0dfc34d8d6f207e0f6c6414d6f8d6a1adc1858d6f1d5e435262ec69f18ba1a747878d9d0ad20f241e283c11a323fdc5ed911a9a4331bc4958d211d76200434e8e2b195232c465b88c71ace249c6af8d6518b63adc7668c51114235ac8e289231dde3ba462c89dd24023b447798b891e023c3c6ce8c770ae215a461a86a91be6475c7e990871f0e35744eb8b8f140e39ec55d8ef11dd63b8476e4b8981ee2e240804ddba05e133c265871d098a1ad44c9835f0d6e334c34e80bf1b9a05dc34f8ddb1aaa3f1c5b98dbe9dab334c35a8ed50e0634a405f8ff89dab334c05f8bb9977205da722ce45023e34a27a1c6ad1e8640bc26284cf09961c7476a8d730d6a04f485a82f30d66382c63e869f027e0bd46698e8f20ae30c47e88b291ba23eb46468c2d1b42369c5c38c491a36479c780869d1b3a15a48984e0b9c161a7a7a1d02f0d6a131426784cb0e3a3b546b982f505e6334c5708c7b123604f45788f431b9e37242718e850d6e392c8108f610d5a2b1465290130292413435b8dc90d6a0d7c8158ff11a75404e8098178a09b0cac09e86b31e86138c35b8e851b920bd417990b51052264c468895d201a04fc0a48933209a45047a78b69185a382467d91051b46346c8338b650bae27944e58bb70d3a15bc2b48a83170209147b14e099bb21ada8a0c6b719d637648a04dcf82ba1ad4179813d1e8637242718e8520ae1adc7228d93186204741af86b71b9e450412c8b549ae723444ae8d730d3e04fc7044d7398f620a448d8993027a35cc45080bf0d5a2b147a18ccb1f7e24ca665caf115c2138c7258f610d6e334c34e8cad0d66332c35486b51d0a02fc4008e2b1e2615bc610920d1a6a1adc6e486b51e220d7c8bb90dc9e271ad48068a831e220d7c6ad90211e2633e465282d7208535ce669813d0d6a3d0c6e484e31d0a1adc05f81770292355467c8f1320563fc68a08e329dab02ec26284cb0e3a04f481786b51daa1adc7a18dc909c63fc480c4ed58616406c8ae8dbea11b44743564bf597ea3662677c69d19de0ecc7d38c7d0d460ec434d80c502f2423435b8ddb1daa3d1c6b984c522ce05c435083211691423634e8cef07661a8c1d8869b018a3e9c88b8c7d1daa0c2c18386a1098a3d1c742869f211a3ea48fc8dd1243e040a6b9c6a31daa35cc3564cef8d661a8c34e8ed519de41d47a3902f098a133c26586a106160c447d380bf0d6e36fc8b386ad08fa46542b88ea1216a0c841798fcf241e1a7a750c0bf0d421a8c4c9917b16e546567d38ed51e1e465460a8ea0a0eb1a8c83a84cb017e33da83ac6a320ea1a74742869f1ef23b546a09137017e46547878d9d0ad2159435690c508fa45cc68b869aa32b04f422e9195058a484286ecdd118621a7c74290dc97b72f6c89c4f3b8d461adc271915f1d3216e42da8f430c223cea73cce790d4542f685e86a29dc72d4c7714f2b8d6a40bc79551b79ad646da590ced5164139fe01e8e7e9af735ec35a4b7196e22e7a74cce990d65400e6699002a177101485d4d739ae61a8a639cfa718e5389e8178684996f32dc7138c689f4f334c3514d178046065468b8fa91fbd445e011869b07621a72817c4d30d452d260ad8b48965f1acc31a8b2ea087340c8214d019a0206548178c7d222e1aac7d386b70d3a1a8c69391331b6a1aa43508e29021604447d491951e1e36742b28cbd17a63194356502f8d3a04f46a04d019f4e1adc881869e9f4f31f434e8fa7222e1aac3518d41027a44cc35480bf19a63404817869f221a317474a86a11c523674085811107064092817c6a319a631f47d391170d5644cc354869d1a8204f4680908701c240bc2b4856517a6106c2118fed21761a848ca82c51ea12f4e35591e517a540be63e8fa70d46445c355869d1a8204f4680902f0e0a334c89986a9210e4794070904b04123d1c6e08f0921c230548ca8f351b3242cc1628fa917f61a34312914d24162e8463a86a1187a3c32817c6a30d3a350409e8cd322661aa484391e501b6037c7a38dc1205e3c248708c15232a3cd46cc82c51b422fec346914d17462fa2817c6a322661aa4104869d1a8204f474e856f17a6106c2118d4521760a5c1c1902f1eed44ce899869c9a031a8c68086aca0a331d45fd914c9d2b3a5465e841f22e62f4c8399051227a37927d3c4d30d4539fe63a80411cfe1aaa60acf011c2e118407b4b5388f61ab268dd0b51a35) (q (ReplayFast.packedGroup 6 0x31f405f8ed51f4e10bc07b8b891eee0b1463a86ad08463fb4817901f0d421ad4675919b19de38ca63ec0bf1daa3e9c2178c7d0762445c8048f770d5647e48464d9998e63b546c480bf1f4e366470b80f7241a1ab2639cdb71dc63b546c490c5017e1acc7d3842f18e642d47878f091e0230547bb90511e6942d66db8fa7216a411463980bf1daa10bc2b885690d52421c7818c7522e63ddc35a80231a021a6a843cdb7017e3e9c85a81770ae21aa48438b3d0c8215a42b28f0518e63b542178d9d1e0203dc5c48f77058a3ea463a8d1f0836108c7f68c03203e1a84675917b21723d3c7f98e509c6738cc79050c5a18a1ad47a386270d653d1e86286b5205e1ab2862c4cb1b1210bc35690c51e8e44646e4835f0e061acc35b857122061aa434f8cef203215c43548beb22b20b5c1708fa90d56354c05f8fdea2b345646944dc98d66132c21786ad1e8e37248628d8917d642cc2ed86a906be1c0c35b91031cf21a7c3508fe502de04fc6778e44a167132c2178f47218a42cc1af8d991e6a1adc31991030d3e371416e82d71ba2400a6e2cdb71dc610bc2658d89076637148a68f089b8b31d405f81249aa70ecc265842f1e02354c6e2869b072a2fda862c6ad0d6643145a98beb099610bc7a3847d076645646c4912d0d5602fc6698d451d7a34f4590869e9a8b36dc1d98d45226a3fec7bb8d530d3544b635986ad17d645648964beb8c4e40ba862c4cb1a81362609e8d40a2e702fc63a91730d36008c7bb83991b112fde6db8d9d17ee43145f5841a9e0736dc7814be59b6e3c0434e8be50ad2159435491171dcd47e605f8c7d07620eac88b91f902f21a6c73f8b891c6633b4350520da41a360c3544ed5898a3b543504be58d3a15c43594e339712040459e8e329b131aac1708d889dc73b8c351502fa05e350409e8b5308fa02fc7d38be51a8a169c3558e871f621aa46328209174a479434f90bd1f921a8285ec13d08fa02fc7d38be51a8a169c7438fb10d523194355820916a62e948f290bd0d3d479635591e5205a45b2743cbe50b4e1aac2d28fa7205e11f45a9813d085e3a1c63a80410d360ec421190bb00821a6c1d886d118ea02fc2178e8707023c0460a86a9171203dc5fa82c51fda466c3504be5a05e02fc5a9813d17ca447479586ab20e633940924be597ca1a847d3902f08fa02fc5a9813d085e3a1c88a8cad0836107c63a91731f6604947bb869b1c4e0b841998f010046303c355917b1b3a1aa484a869e995b3e9c23e80bf16a604f463e8cad076247e41998fb10d3633b4354802317112f967d3902f08fa02fc5a9813d085e3a1c5f28c7b1afa32b41da83b106663ec434d81250d5239fc0118c3f17e935f65a9813d085e3a1c817841b18ea45cc0928f770d360b8401186ab1afa1aa263dd02f017e2d4c09e911d1e561aac8398ce5024944562178e87205e0ecc88a8c7522e63ddc34d8d530d653b5635180bf1daa1acc356902f0d6a456463d871d1052334c57082f3198a42d47a184cf11a213144ae8af1201a455c17082d706520c843558a0f1e3e340c702905f17123b4c90889331c6e1aa488b8d209c6f3ec434e5211a42238dc3548b85170e477c6f74ed38d3e484476986a8a0bf40bc35a84c51daa1c7435691571e3e1acc66990b51e86381482f8e9d1b363d5a702ced50d661ab466990b51e8638147fc8f578d523d5c90680f6a0bf3d0c2679157205e1ad4719905f098a051c76a832105e633ac7908b1d22b2334c8318b2b20362cdc8ae871d0d5a3c7c198832905ae0bd485a8b27164a412c34f8c430d6e3f843548fb10d393f868438fe11c79310e62186b31f06477c74c86a91c2e175c84391dd1866034c06b82071fc244a47c48296a097412c3548fb10d392c9e58e828d05262c9c5a68b6316de37648ee8e3d185a1adc70b8b611d3235da78fc2e10d560c84198832920e61acc17a82f3216a11f478f85dd224a2ccc74e82971b4e38cc80d915d2235369e3598da708fa334c5bb8e8f165e36847634e8f8d3e04fc7478fd116c6364a8abc6ad205e1ad476a871d05e642d47a184cf025604448ab91a71aaa33fa8d3d02f0d6a455c4c98af11daa2b841af91a70d6e3d0c267812b02220bcc35986ad22b231ec41482f5198a42d446884c512ba40344508d0316e21a7c499863523be457c79d869d10022a0c2b48e2b1eb12dc617990b524221aa47d8869ca2af40bc26284cf11a21ad476a9159198a0bd43598ae119a61c741798f4319da1ab4562812b0222455c4508b711712340c7808c6f216a35ec646869f1d6e18d48ef915f09c61aac3548e9d1ff20914104869d052e32ac69d856921d13236669813f242238dc6e886a9170e477c6464eb7a05e1ad476a82f31e86133c09581111a06334c6768b89024a456463d871d10521acc66290b511a213144ae8af1201a1a7c74c91df22be385c3548e9d1ff203fc88b8eb7172a283c8ad81fd19a135ee81784c5099e234435a8ed522b2331417a86b315c2334c63d871d05e63d0c67686ad158a0494095811122ae22845b88b891a063c046378829216a2574578900d032e066c0bc8d7b18fa00443558a0f0d3644cc34f8eb71ff2457a899c6b3242244cc3544eb795c21acc34f89331a4131be4ae900d18de3adc4958ecd2352231c6b389271db23aec6288abb18f620a457886b50d6e) (ReplayFast.packedGroup 1 0xd461a7476a8d891a8211f43564d899daa362486286b31f4e10bc7718c731b3215c42b285690d5236dc5f291730d6a40bc3564db79b6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000000000000010000002000000001010002000000011020220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000000000010000002000000001010002000000011020220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000000000000010000002000000001010002000000011020220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 53, 60, 64, 97, 112, 120, 157, 184, 256] 0x10000000000000000010000002000000001010002000000011020220001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)

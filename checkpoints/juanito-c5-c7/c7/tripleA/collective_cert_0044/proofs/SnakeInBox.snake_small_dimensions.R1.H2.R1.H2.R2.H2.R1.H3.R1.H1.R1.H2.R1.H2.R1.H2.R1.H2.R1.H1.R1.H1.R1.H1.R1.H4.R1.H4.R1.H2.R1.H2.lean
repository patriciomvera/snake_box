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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xd212414809)) (.fork (leaf 0x19a27446885) (leaf 0x2b7))) (.fork (.fork (leaf 0x10413f) (leaf 0xf8dea25a)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x121892)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13065927a)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb3d60234)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x114e2226a)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xe1dbc24e)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x156ea6290)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3ec3e87b)) (leaf 0x13225c49887)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd7da8248)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1428d4)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbed7623a)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12363f272)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xee5d5254)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x1736df2a0)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 1 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 14 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,(up h 75 [76, 73, 67] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 4 2 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 55 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x720dc1a833)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xff5f725e)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd2d9e244)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f8ce)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xb9d6c2d6)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11c63126e)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe7dc838e)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1656c3298)) (leaf 0x1fa3b46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3ec5f8bb)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10de14426)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdd5b324a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10c175) (leaf 0x14c69128a)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc4d82302)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x129e4c496)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf3de03be)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x13222442809) (leaf 0x15587a)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 9 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 44 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x13a2540e815)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x1822042083f) (leaf 0xfc5f125c)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x122894)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13365f27c)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x11b806)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11862926c)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe55c3250)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x15e6b5294)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c236450899)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xdb5af24a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x146685286)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc1d7c23c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13b846)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf0dda3b2)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x17aeee2a4)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 37 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 15 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 42 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 5 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 18 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 57 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1aa34c2a853)) (leaf 0x13a2644a815)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1035ff260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xd4da2342)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13ae6e280)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xbc571238)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11f63746c)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xeb5cf252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x16c6d129c)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xb0d5a2b2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x111e1c268)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdfdb824c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14785e)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x120890)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12ce524a2)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xf5de43c6)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x15787e)) (leaf 0x1201c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 74 [76, 78, 10] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 39 5 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 3 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 53 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x13e23c0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x2bf))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xfadee25c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xce595242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13165b27a)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0xb55632c4)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13683c)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe3dc024e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x15aeae55a)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1b23244c889)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xd212423845) (leaf 0x109e0c264)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd9dac248)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x143856)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x125643274)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xefdd8256)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x1776e72a2)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 36 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 48 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 18 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x19231c24847)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd3da0246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13866927e)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbad6e238)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11e635468)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xe95cb252)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x168eca29a)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fa3b46e8cd)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10fe18268)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdedb624c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1468dc)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc758730c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc216428821) (leaf 0x13c8c8)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf4de23c2)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15687c)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 38 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 31 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 52 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1c628c31823)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x18220420821) (leaf 0x12f82e)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xd1d9c244)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1346614c0)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb8569236)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11a62d26e)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x161ebc296)) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1e23a4588a9)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x10ce12266)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xdc5b124a)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14968b288)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc3d8023c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x128e4a492)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf1ddc3b6)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15226444887) (leaf 0x17e6f52a6)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 50 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 5 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 34 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 18 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ca38c32863)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x105603262)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xd65a5246)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13e6754e8)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xbdd742e6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x12163b272)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xecdd2254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x16fed829e)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb2d5e2ba)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x113e2026a)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xe0dba24c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x153ea053e)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xcad8e240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12de544a6)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf7de825a)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x158900)) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 40 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 54 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 46 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 20 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xda1341680d)) (.fork (leaf 0x19a2b446885) (leaf 0x2bb))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0xf95eb3d4)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xcd593242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x130e5a27a)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb45612c0)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x11562326a)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xe2dbe24e)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x157ea8290)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13a25446885)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x108e0a264)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14267d284)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xbfd7823a)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13a8c4)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12b826)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x12621441803) (leaf 0x151872)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(prev h 20 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 36 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 1 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 4 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1021fc2083f)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1005f925e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x123816)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13766727e)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x11c808)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11de34270)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1298a2)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x14d86a)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23a46c8c9)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x10e615428)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12681c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14d69328a)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc6585308)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x12a64d498)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf45e13c0)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x19226448889) (leaf 0x184f022aa)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 22 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 38 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 6 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(inc h 60 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1422741081d)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x18210418821) (leaf 0xfcdf225c)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd0d9a244)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x133e604be)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xb7567236)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13783e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe5dc4386)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x14b866)) (leaf 0x1fa3ec6e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1822f45089d)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1338b6)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xdbdb024a)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1448d8)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xc2d7e23c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x128649276)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf15db3b4)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1538f6)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 37 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 15 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 18 5 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1b634c2d853)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x131832)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd5da4246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13be70280)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xbcd722e2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11fe3846e)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12a8a4)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14f86e)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb1d5c2b6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1358ba)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe05b924c)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x15369f28e)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xc9d8c240)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d6534a4)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12d8aa)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x18c7112ae)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 39 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x19e23c2780f)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x1021041f821) (leaf 0xfbdf025c)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xcf597242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13e84c)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb65652c8)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x128820)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14a864)) (leaf 0x1fa3ec7a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1422744c895)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xd214424845) (leaf 0x10a60d418)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12589a)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x10716d) (leaf 0x145683286)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x11e80c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x126645274)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf05d93b0)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1528f4)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 1 6 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 42 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 18 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19a32c2684b)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1025fd260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd45a1340)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1408d0)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xbbd70238)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11ee3646a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xea5cd252)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x14e86c)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x119882)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x110e1a268)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xdf5b724c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x15069928c)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc8589310)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12c6514a0)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf55e33c4)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x1887092ac)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 31 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 45 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 61 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15229c14827)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xfe5f525e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd259d244)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x134e624c2)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xb8d6a2d2)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11b62f26e)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14c868)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3dc5f8b7)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10d613424)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdcdb224a)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14585a)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xc458123c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12964b494)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c8a8)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1816fb2a8)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 9 6 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 2 4 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 5 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 59 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d638c35863)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x106605262)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x124818)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13f6774ec)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12263d272)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xed5d3254)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x1706d95b0)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11a804)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x11462126a)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12781e)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x10317b) (leaf 0x1546a1540)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xcbd90240)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13d8ca)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf85e925a)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x2b3)) (leaf 0x6a0940a805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 40 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(prev h 54 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(prev h 46 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(start h 1 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11e22c0780b)) (.fork (leaf 0x13a2344280d) (leaf 0x2b9))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf8dea3d2)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xccd92242)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1306594b0)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb4561234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc214424811) (leaf 0x114e22442)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xe25bd24e)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x1576a7290)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13225444885)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xce12423807) (leaf 0x1328b4)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd85a9248)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x141e7c284)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbf57723a)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13a844)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x173ee02a0)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 20 6 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 36 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 55 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x820fc1c837)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xffdf825e)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd2d9e33a)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x136e6627e)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xba56d2d8)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1388c0)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x129822)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x165ec4298)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23a4688c9)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10e615266)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdd5b3364)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x14ce9228a)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xc5d84306)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x12a64d276)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf45e1258)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x15226448889) (leaf 0x1558fa)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 38 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 51 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 44 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x13a26c0e81b)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x18220420839) (leaf 0xfc5f13e0)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd0599244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x133e6027c)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x11b886)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xea15429815) (leaf 0x118e2a26c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe5dc4250)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x15eeb6294)) (leaf 0x1fa3ec768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x17a2ec4e89b)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdb5af35c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x144858)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xc257d23c)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13b8c6)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xf15db256)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x153876)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 37 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 49 7 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 5 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 58 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ae34c2b853)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xca12422805) (leaf 0x103e00260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd55a3344)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13b66f280)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xbc5712e0)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11fe38270)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12a824)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x16ced229c)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb155b2b4)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13583a)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdfdb836e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1478de)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xc958b240)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12d653278)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12d82a)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x1578fe)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 39 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 53 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x15e23c1780f)) (.fork (leaf 0x1a22844888f) (leaf 0x63e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xfb5ef25c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xced96242)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xda19431845) (leaf 0x13165b4b4)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb5d642c6)) (leaf 0x17a2844e89b)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x116e2626c)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe45c124e)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x15b6af55c)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ba3344e88d)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0xa212423809) (leaf 0x10a60d264)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12581a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1438d6)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc157b2f4)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x125e44274)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xf05d9256)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x152874)) (leaf 0x4c018))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(finish h)⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 36 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 1 5 (by decide))⟩,(up h 78 [77, 80, 94] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(prev h 48 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xc216428849)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xca13424845) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd45a1246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x140850)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbb56f238)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11ee36270)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe9dcc252)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x1696cb29a)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x119802)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110619268)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdedb636a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14fe9828c)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc7d8830e)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x12c651278)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf55e3258)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1568fc)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 52 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 45 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 61 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x720dc14827)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12f8ae)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd1d9c336)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x134e6227c)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb85692d0)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11ae2e26e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x1626bd296)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1e23b4588ad)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10d613266)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdc5b1360)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x149e8c288)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xc3d802fe)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12964b276)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf25dd3b8)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x19226444887) (leaf 0x154878)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 2 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 50 7 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 43 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 18 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 59 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1ce38c33863)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x105e04262)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xd65a5348)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13ee764ea)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x11d80a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x121e3c272)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xecdd23a2)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1706d929e)) (leaf 0x1fe3dc7787f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb355f2bc)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xe0dba372)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1546a128e)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xcb58f240)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13d84a)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf7de83ce)) (leaf 0x1822fc5e8b1)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x18ff182b0)) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 40 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 17 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 54 7 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 20 4 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12223c0880f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x12e8ac)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xcdd94242)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x130e5a4b2)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xb4d622c2)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x115623444)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe35bf24e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x157ea854e)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a31446885)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x10960b264)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd95ab248)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x142e7e284)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc057923a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x124e42274)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12b8a6)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x14621441803) (leaf 0x176ee62a2)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 36 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 47 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 4 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 56 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xa213424845)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x130830)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x123896)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x137e6827e)) (leaf 0x1e23bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x11c888)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x11e635270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe8dca252)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14d8ea)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23b4688cd)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1348b8)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xde5b524c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14685c)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc6d8630a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x13c848)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf4de2258)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1857032aa)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 6 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 60 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10218420821)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x18220420831) (leaf 0xfcdf23e2)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd159b244)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13466127c)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xb7d68236)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1378be)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe65c5250)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x14b8e6)) (leaf 0x1fa3ec5e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3745e89d)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10c611266)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xdbdb035e)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x148e8a288)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc357f2fc)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x128e4a276)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x13222443885) (leaf 0x17def42a6)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 37 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1021f43085d)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xca13422805) (leaf 0x1318b2)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd5da4346)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13be704de)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbd5732e4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x139842)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xec5d1254)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14f8ee)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb255d2b8)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11361f26a)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xe05b9370)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x153ea028e)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xca58d240)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12de54278)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf75e725a)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x18c711620)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 39 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 46 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1a624c29813)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x1821041f821) (leaf 0xfbdf03de)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x122814)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13e8cc)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb6d662ca)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x117e2826c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1288a0)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x14a8e4)) (leaf 0x1fa3ec7a8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x17a2d44e895)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ae0e264)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xdadae24a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x145e84286)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11e88c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x126e46274)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf0dda256)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x17a6ed2a4)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 42 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xfa1b42e84d)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x102dfe260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xd4da2246)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13a66d280)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xbbd702de)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11f637270)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xeadce252)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x14e8ec)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xb0559232)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11161b268)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdf5b736c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x150e9a28c)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x120810)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12ce52278)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x188f0a2ac)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 39 4 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 45 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(inc h 61 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x15a2ac1682b)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfedf625e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd259d338)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13f84e)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xb956b2d4)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11be3026e)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c8e8)) (leaf 0x1fa3d45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3ec5e8bb)) (leaf 0x3605c0a013225044018)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10de14266)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdcdb2362)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x108175) (leaf 0x1458da)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc4581300)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x129e4c276)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf3de0258)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x19226444885) (leaf 0x181efc2a8)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(low h 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 44 1 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 59 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1021fc3e87b)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x106e06262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd75a7248)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x142854)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe57523a)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x122e3e272)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xeddd4254)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x150870)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11a884)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x114621440)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x12789e)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x104a07) (leaf 0x1488e0)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x121812)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12fe5827a)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf85e93d0)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x2b5)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 4 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(start h 2 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35fc6c1891a9b2f243c4888d9588621f2a6c9c933127a25126bfcd7f182a241a6bfcd7f1aa223da6bfcd7b1afe239a6bdcd911af623526c8c8cd119e3636201804f0f9136266c58d891361362e4d18d5b134936266c48d871b06267c4c7893d1b16251c49a8937124e246448884530f95362e6068d891af635fc6a88d83182a267c49e89a11312363c4ba895d1b1623544738d8d11ee241c48d4d8f931e263440a89649b1b35ec6bf8d51182a263c4ae895f129a25144998d8b11aa239c47b8907122e121c4884d8b929a263c24488ce9b1330346c4898a981b25f46a9897e9b1336246c18d8712f225ec4b28c0d123224dc6c0895d1b0b252c409894c9b0324f44a34c0d92ca243c40889109b0f360c6c3891e9b07360c60a89089b07360c6a888f89b0735fc6c188e89b1335ec6c44d7f9af635fc46b4d7b9af635e44614d7b9af635f46bb88ad115e22944538897110621f43fb887e9b1336246bf8d831b0e30546a88963127a251c4b0894d11ae23a447c8909123e24dc48c891b1222241c47b88e711aa123c4674d879b0e30544854d879b0e354447d4d879b06361c4754d839afe360c46d4d7f9afe35e44624d7f9af635fc4594d7b9afa35ec44c4d7d912235344494d899b1224f44a44d899b12360c6c38c151aa235e46bd8939127624944938d7d118a236c47588fb1216247448f8911121223e447488d71186303444c88ad114e11543e54c0d912230344494d7d9afe35ec45888b3114e226465788929b13362460a8d511b0e360c6bc8d7f1af635dc4908923121e242c47d88eb11b2236c46688c5116222cc452889b002621f44414d839af2360c4634d799176353c45e4d89982a36244864c1591fe35644804d899aa2362447e4d5191de35444784d899b0e36244764d879b0e360c46e88df119a231c45d8c15117936266c48d8711c136266c48d79119536266c48d7d117136266c48d81114536266c48d85111d36266048c0710f5361e6bc8d83119135e66be8d79116d35f66c08d7d114136066c28d81111936166038c0510f1360e6bc8d7f116935e66be8d79113d35f66c08d7d111536066028c0310ed35fe6bc8d7b113935e66be8d79111135f66018c0110e935ee6bc8d77110d35e66008bff10e535de5ff8bfd10e135ce6b98bc89aeb2f1c6b9c7db178935a66b48ac09ae335a455f4d6f9ad22af26b6cd69157535ae55c8d698fa22ada6b3c009107a002a6b2c0091076002a6b1c0091072002a6b0c005106a001a6afc0051066001a6aec0051062001a6adc0091032002a6acc005101e001a6abc001101a000a6aac0011016000a6a9c0011012000a6a8c001100e000a6a7c0011006000a6a6c0010ffe000a6a5c7dd0fa61fba6a4c7db0fa21fb26a3c7d30fba1faa6a2c7d10fb61fa26a1c6fb0015350637c800a9a7f1bdc0054d3d8dbe002a69dc6dd001534e636d800a9a6f1b640054d358dae002a699c6d3001534c6368800a9a5f1b3c0054d2d8d9a002a695c00b0d960022694c00b0d920022693c00b0d8e0022692c00b0d8a0022691c00b0d860022690c68b000d347e34480069a3b1a1c0034d1b8d0a001a68cc683000d345e34080069a2b19fc0034d138cfa001a688c67b000d343e32f80069a1b19740034d0b8cb6001a684c659000d341e32b80069a0b19540034d038ca2001a680c64f000d33fe326800699fb192c0034cfb800e19240024cf9800e191c0024cf7800e19140024cf5800e190c0024cf3800e19040024cf1800e18fc0024cef8c5e000a676c62d000533ae2a4800299d3151c0014ce789d2002a672c4e70015338e272800a99c3138c0054cdf89c2002a66ec4df0015336e26e800a99b3136c0054cd789b2002a66ac4c50005334e261800299a313040014ccf897e000a666c41d000d332e20d8006999310640034cc7882e001a662c415000d330e2098006998310440034cbf881e001a65ec40d000d32ee2058002997310240014cb787e2000a65ac3ef000532ce1f6800299630f540014caf87a6000a656c339001132ae19b800899530cd40044ca786660022652c3310011328e197800899430cb40044c9f8656002264ec3290011326e18f800899330c740044c978636002264ac3190011324e18b800899230c540044c8f86260022646c3110011322e186800899130c2c0044c8786120022642c3070011320e182800899030024181800a98ff0024180800a98fb002417f800a98f7002417e800a98f3002417d800a98ef002417c800a98eb0ac40024c73855e0012638c2ad000931be155800498db0aa40024c6b853e0012634c29d0009319e14d800498cb0a640024c63852e0012630c2930009317e148800498bb0a3c0024c5b851a001262cc0050516001a62bc0050512001a62ac005050e001a629c27b0001314613c8000989f09dc0004c4d82a20002625c14f000131260a68000988f052c0004c45817e0022621c0bd0011310605d8008987f02e40044c3d816e002261dc0b5001130e60538000986f02940004c3581460002619c0a1000130c604f8000985f02740004c2d80ca0012615c063000930a60308004984f017c0024c2580ba0012611c05b0009308602c8004983f015c0004c1d80aa000260dc0530001306601c8000982f00dc0004c15806a0002609c033000130460188000981f00840004c0d803e) (q (ReplayFast.packedGroup 6 0x3d062f285e90f9e057c3e64f3f80de01a479d4f3d8aa615441114f3b858e0b3c6a24f398b361f3279bc52f0a4e055c0a24f3586b61da2747c3bd1d1d3cce03b807d1a893cc63ef86711c4a1db2797c7110c6e1cda796c7cd0bbe166a795c0ed01c23522794c70d0e263c9e1d087e09e4b057c0c94f2383f2179c3e74f218fae344468b862a9e3f117c70383eb0fa93c762f587cc9e371f843bc8e1e9e330f040f5821c9e2f1f7c3a787709e2b198c3348d469e2702bc10d4f118e1a1e8a787c2b3058e0bda738c0831ce23512786c0cb03293c2e07380eb0fc93c260ed87ce9e0f1f340b981b69e0b1f6475987350e6e1b843808d4a988309b43eb4e678f92006c7338c4119363522781c73910c61cda780c0f71a913bfe3e583e71dfb19cc22f4ed786920d1c76b87329df73bec1bc87e29df71dec3c487e106ee1f3a77bcef70fc13be63f087751def1bf43d44ef58fbe1bbc712876e9de709bc3eb4eed9dda1fd46df4ef18ede1f7a777ce250fbd3bb63e48c231852005a775c4690f953ba66908d4698db08b43ea4c5d98ba31b46118d449dcf1f7c33a8ec29dcb1da43ef4ee3859e3812770ceb31d4a383276fc63b0fad3b760da87cc9db7076c3e74d93819a364a76cc5510aba033409e4ed78c6e1f5a76ac5d31da715443034ed18fc61d442f487c29d9f0b041ce4ecd8166133410d4ecb8fae09fc764c22d04d93b1e25b884509693b1609e8147187a328c6a44ec38fbe1bb43b44ec18fae1c0c6a0862a9d7f13cc2b385889d7b07ac0f081ed0fc61f3c3bc87c29b6b36d43ef4ebb84a61f5275cc4b7109612ea75bc1e3044d3ad61a383a09d671c7438c8d4a9d6306cc3e64eaf88da11d43f34ead83c6088a715c5051c553aae1fa83fb0fcd3aa61d2882f07453a9e0f182209d4b1c7c38d8d4a9d471f8415a836d077a0e8a750c1b10f99369e6d387de9d3f00643e44e979d2e2d3274ace9517313a7674b8b4e9d373a5c5a84e999d2a2e6a74bcb491abe2d2a74acb951aca2e5a749c7cd03d606c271fc5291c7d3a463e7811f067a0dcc70b820903b13a3e16382b505e53a360f587cd03d6078c0f987cf0abe166272bce5716c13a2e72b8b629d13395c5b24e8796e20b6c5b94e8582b615540854e838e821d0c0c64e8182ae042a73fcd63061d39f62aa87329cf716d43e74e79885210ec6a34e7783721f3273ac6af0d5a1f8416287d69ce7096c3ea4e6f9abe39ba738c47d010a1f3a737c2cf054139b63a0874b1cd70e743f04e6986de0e82733c2590fa9399612b87d49cc71bbc37881049cc337fc3b48d370dce352a6d5cdab0fbd397e1d187e09cbb1d043a58e5b873e1f826a7cd4f001e00ea72ccd63068a0c3a72bcb5d1ac22d7a705c52f1c1539560f58226993b327465481449ca7327c6558144994b0ec465283b49ca3057c0cb4e4f82be1f3a726c76d0fbd392e34b86a71a8d392606280e10215391e39f86a50ca539163f187c30f8233a467787e69a1b343c2268d0d0f9a07ac721c7c10fc538fe2938d4a9c77358c3848e3a9a331f8c3de8d190f8538c60f181e11c6238fc37387d89c83325c6a44e3f8fc61f343a887410edd38f614287d90e0e1cca71dc6150da938c60f281e103c638c2701c3f3097538d639a87d89c6f34346a34e318fc61d043e687510eda1dbc718815703821f8c3e687510f861f343a88e371c6a380a71cc6b11a8d38de43287d5064e34d43e687511c6a352c71980cb021138d638c87d89c671f342b085110b3538c63e687510e821db43bb8e2f0f95380e70186e51a9538be3e6866b0cca38b66a3856308861662715c50d1a9538a63bb87c09c4f0f3c3e44e258eb21d4c3e683690fc5388e1b783a29c430af420387d69c3f1f843a087a89c3b1ea43f04e1b857e0bc270cc3710f121f8a70bc1451c2b045c08f8d489c2702340e481469c2301443eb4e0f8f96110c21284649c1b0edc3f14e0b8a6a046c6a58d651a9138263ec871d0dc21ce2703c7cb004e00bc3e4843308bd38161da87e29c071f3428285610b3538063e681bf01da06da6ffc76d0fbd37f612e87d49bf72fec6054d819b022ca26fccd81164d37de6c08b249beb36045914d559aaa28926f9cd55144537c66aa8a209bdf355450f4ded9aaa28726c4cd891385362e6c589ae9bd7362c4d64de99b1626aa6f3cd8b135137966c589a6981b30344c44de3981a261a6f0cc0d1309377e60689829bbb30344c04d879b0e25da6edcd8712e9360e6c1895a9bb3360c4ac4d7f9afe24c26ebcd7f125d365e6cb89149bab365c4894c15982a24126e9cc15120535466a888f49ba335444794d7b9af623926c8cd9111a5373e6c888d09af335e44604dcd9af222fa6becd7d112d372e6be88949aef35dc4424dc99aee220a6e3cbfd10dd37163ee875c9b871f6c1bd4dc18f9200543f880169b7f00743e44dbd8abe15ac6ddc1b70f9936e60f081b69b6f1f7c6dac7410edd36ce375876e9b631f6c3ef874306b936be6ca806b08be0f7c3e44dad8fbe36ae3a087689b531f7c6d3c7510ed536961768c6305e1368e3ea822d04fe094a6d0c7d90c6e1c443994d9f8e821d0c0c84d9d8b961de43d24d9b8e1a1c3c6ccc0cb1b27055c09e4d81963e355c5904d559432355450d4d879b06257c6c38d809b0735fc6c18d929b0f360c6c389369aff365c6bf89169b07) (ReplayFast.packedGroup 6 0x422e7fa8a2ca113299c534508794ce29aa842ca891515420e5448a8c9fe73fcc54c50819fe62a6a7f8cff116853fbe7f78b6a9fdb3fb45c84feb9fd62e827f4cfe917513ee67dc8bce9fc73f8c5eb4fe59fca2f9283fcff5145d41f67fa8a30a0f7299c536507994ce29ba83bca6714e141d65448a8ea0e72a24548507195122a4a837cff3153941b67f98a9ea0d73fc45a250699fe22d1a833cfef16d941967f78b6ea0c73fb45c950619fd62e8a82fcfe9175541767fa8a32a0b73fcc55050599fca2f9a6c5cd8b1381415e7dc8bd0a0ab3f8c5ec4d899b12276a829cf7305b61f1a828c7df0ce21db2827c34f06a23522708c70f0e16384409e504d80a2412e1a3813ca0933ccc0ed504786b61da2822c18d06b61da2821c7d90e1a154439950418fc6341468387c0a07f140c2798d4a9ef73dec3ec503b8cee1f2a766c28504fe405c3994e7d8dde39f2817c7511de140f639987d8a05b03443e450258f961f7c812876719fe1e6c0e0902d054e1f641c1838f0cca40f4059902f1d9940f61c487411ca21e743cd879f0fb20e0c1c6838f207a02bc17682850e66057410d855101963a0c04b813c9ca336542159003031940f61c68389071e12c425b8d8d1ff640243e780cb0326074409f50399b1a40ac25d8699204140960e0902d054e1f7c3ec8383071a21041c79025203a1f5c13f82ed016602bc3e5866b0cca40e43e79009200a055c06587c9085640f281cc38f070621043ec901d0fae09fc17680af01660e341c48373207239443e650299b2a40a2728c7cb0fb24074728802f200a032c3e483dd1b923a041928f2a9ca340743eb8157019639446ca903b0f5a1a646bb903d897636347fd813ca0771e8481d503986de1f8c1c7838310821f6480e87d704fe1f2c17680b3071a1d4480287c9085640e42348f590d321eb481dd02b1b3540e6065802f1b0e3bc281bc6991eb140d61ee87c8a04b07041c183890bb6175c2e590250f9d40ce1f183d90fcd40c63a887e2a05f057417682850e654076355901ca05b1f7c33887caa057363402884b0a053160c06e818c9a7734ec6a5502783d61f8a6dccdb90f9940960ab80cb0446408e0e28192a043332c6a3501f83760784111501d8e161eb280dc1e103ca1f8c3e690198ea21f0280bc70b0fad405623d8e7aa0270a1439d88591eb540463f1836f0f9d33066608e7aa01f330c6638e7aa01b1f342b884430b31402e0338d44a01311c423d8d46a00f13ec71d50058fae01347654fff82ce3ffa801c0d50f9140062ac855504453ffe06381929ffb0f343e44ffb9b1a0ffc2038ecb0f913fe60f685f30f9937261ee83e1019637227fbc4d309aa086a6edc42f1eb135de3e5845f08d219943358d769b0f07043778f7b1b93055c0804d779986351a6c7c0811a8935e60af816b0f9a1d446c8ce2b0b35303649e89429b1336246c5cd8b181a35fc6cb8c151aa235ec6c88d791afa22ac4538d8f0f9200a44524d8f981a35fc6cb8c151aa235ec6c88d791afa22ac45387cb07c22292606cc0d1b0624f44a14c0d981a26746f1899b1b1e25c26becd7d1aee371c436886b1b9221f43f9887e981b30346c38dd9129a252c6ed881312c93fd6513815d14513fce7f987cf152e079454a4ff39fe61f8c54b85ef15293fce54b81f315293fc659f8d5d16813fbe5b48e7516cd3fb65c68d63171d3fae5cf87d91ef62e727f4cba51ace2e9a7f2cfe50f9e3fa43f08be31c322f827f4cbe117c63f947f3c7830f9d3f965f18efb17c13ee63ef8bcb179a3ee43a187e09fc72f4c7778bd49fc306f47efc15f03213f7616082c31e953f6e2118d469f870d6c7e14fd998e635127ebc01b0ff200627eac1bf044d389671287511c093f4e07880e90fc93f46561860f15893f3e3ab8e4c9f9b1d447264fcb9f06087a7e4c5990f993f1e7ac87ca9f8b0f7c2314fc38f3a0e727ddc7cf0bbe3eea7e0cd611a8d3efe2b281730f993ef65f98bf49f77157c73d4fb997960d6c5e64fb78fc21aac7a54f2d8abe3cb27dac1dd0f9d3ece6158d449f63118c3e54faf81c6037c3f24fad84861f927d4c1bd1f513eae06583571f533cac0844fa781ca03d46a44edf85023b7a7d2cf4d10b21cea7d1c3431a913e861538ee49f3f06340ca835902c635127cec7cd0ec611642cc4f9b8fb21bbc7ba4f9987821f7c7c0cf810fc53e5e06a8049028d3e56492844f124d3e4e0a3880502893e4603782949f1f271428789c69f1b142c3f34f439e8605127c5c7d91ef63dd27c4c2b7057635127c3c2d31ec53e161e587c89f07078c0f081e50fc61f347c0c7511ee53dfe3d587e09efb09543fa8dfc9ef71bc43ef4f799af236427bbc169031d3dd639c87d89ee71f0c3f14e478c26391a786c15f037a3c327b8c0cb037a064a7b7c7e5004a041a7b6cac30c2e2b127b5cad115a608f412387e49ed3054c3f24f039e061f627b3c15f037a06527b2cf61056a0ae479d8d451ec70a8c1774f6185e20bb41528f3a9eb73d6c7a64f519ea23d227afc7cf1e6635140b481d69ebb019c0368f3a9eb70a143ec8f030fa93d66221844d1a8d3d5e6c680511e913d5615182a51e653d4e3e287e29ea31f5c423862a9e9f1f8c3df885d0f893d3639b87d89e971e943f04f498c521f5a7a3c7bf0fc53c7623087ca9e473c8c78e4f458f4e1f827a1c7fb0281))) (q (q (ReplayFast.packedGroup 6 0x3f4e7d78fd31a9144263e78e1920224422897c2311a8944b635c8d46a25706f40cb511f907e447a894c7cf1c164352893cc711a8944962208d46a2470b5c16e87e4a2432bf430f8afa9b9f2b8456e8dd31b9d447e79d82f29a3f1f5c2248f590fce347c68a86311e9144760df8e54a2371b8488cc74d1de1445e70591089b9f2bcc5778b05160241b482d8b331662373c83e8b831fe544566818d46a023177c2f49010a227043c6a4511186d60dcc887c7e30bca1f3a886cc5f1a89442e2a0813ca213157c86a51079b2a3ec2882ceb31ee5440e01387c8a14b18d4852510182ba3a144008108a13b00a484e87c8a1ff19946a350fd8f960f9c78e50fb87fa1f9a6bdcac715a935b65638ad8a10b42146b64d6ba10a35aa844ca45211137b66f68a389ba337444fb4fe393be27da7dccdd113f5379e4ef89faa0bf26e44e54de593722742606cc0d1bc937766ee8de49ba3374482f8de71f7230366068fe29e233c443f04d7d9afa35ea6ebcd7d1bad35fe6be8d7e9b9b35f46e64dd19afa374282fcd7d20bd379e6be8de69f7335f47dc4fe39afa3f8a7bccd7d1ef130366be8c0ca1f317e43af50f784060d826e3c3550699360e1bf837c9aff35fc6c14dcd9afe25526ebcdd71b993de67bc89509af735ec4a84dcd9af6255a606cd7b1819416682c8bee9ae72ef46b9507f977635ca831d06317653fce7f98bb2a0d341a483f5081a10241fa6e7d06916f535468408b7a9b032c2c6c0506f961641ba6e9cb0920dd30565728af69bab2b8c57b507195ca2be26b4cd69159d3a5e74b8acea0ef41dc8384e8ba0ee3a2a832d0651d15365e5208a4ea0af29045284d55940a35527f5ca051fd536266c489f09bc736244f74dd99bb2378a6c1cd8320ad3de67bc89409af735ec4a04ff597e22fd26e5c87d1b95422e43f8dcaa0ab21f482a505d90fe41527f6cfed176141ae835905ca0ff41ac5be507da0d62dda7f8cff116e941767f88b789af735ec4954d7f9af635fa7bccd7b1ef141665ef90589fcb2f747f24d73978635ca6bacbc11ae9418e5c390629fe72e148315069966e41a2840cb3520d1360658e8d80a0df2c6c6c04df9963237e2836cb171bf137de58a8df6a0b72c4c6fb4df5962237d26b4cab51ad13a5e5598d689ae32ac46b84e9d955e35c26b7caad1add3a6e5558d6e9adb2aa46b64e57954e35b26b5caa51ad541c654390709d172a148385073950641ca744ca8120e541d653f90749fdf29f483a508394f6420a833ca792105421653b9084a0ef299483b506594c641da83cca6120f13a5652f9078a0f7297483d4e9994b641ea843ca59210d422652b90889aab28546aa4feb942e35526f9ca131be541865088df29be3283c6f84fe9941a37c26f7ca0b1bdd37b65048dec9ba327846e889c8a0bf27346e8cdd1136d379e6e889ba9bd726646f54de9932e37a27dccfb91bcd37964c98de69ba337446f24fb99ba226526f1c9731bc5415e4b88de29bc325bc6f04ddf92da37827f1cfe31bbd37764b48dde9ba337446ee4fe392d637466e8894e981b37444a94d7f9afe30326ebcdd71819374649f8dd112513de66e8892c9afb35f47bc4dfb97f237ea6e5c86b1b9541564368dca9ae735cc82a4d759aea3f8a6b9cd7320ad35d66ba8fb8a0c7418c82f4fed9fda3fa2831d06320c13fb67f68feaa0c7418c74c4fed9fda3a52831cb8b20c53fb65c48feca0d341a4832506ba0d6419a7f8cff11fdd41a68348e88a0d741ac7454ff19fe2395a834d06916b541ae8358b589fe33fc45ab5069a0d23a6a835d06b1d393fc67f88e96a0d32cf4834506b967641aa7f8cb391fe141c6838905aa0e741cc8365075a0ea41ba841d083210142168428ff29aab355482e4df39be641f26f8cdf120fd37be6f7908a9bdb37b47fa4de5932237926eec9671bb935ee6bd8d969ba337446ea4d7b9af630526e8cdd11ba535ee6bd8d509ba337444718dcf115237326e5cdcb1b8e22027f3cefb1fcd40ee153903b0fa943d63a1835b0fc143ce5fb8bf91bf540e602890389d2331e47485091a1221f8278fcf1f0f95398673087de9f2335747c84e51885a394280dc1e3203538463868e109cfb39f43ec4ecf9d9e1f82878c6ed0fb13cd67bd8f349c8f35747234f2f9e5e1f62788c5d51e2136766ce87e09faf3f5c3e44ca5994a1f8a6a6cd4d004543be0ef87cea1db07643e750eb87621f8a874c5b90f9d439e39d87d89aa7354c26350e58b5e1f3a871c5b10f9d43862d987cea1bf09543ea50dd8f7a1f8a86dc0170f9143662ca87cca1af1dac3ef50d58b6e1f3a869c59d0f9943462cd87cca19f165c3e650cd8f461f826d8cdb10fc1432e6b0868ca193356420f50c79aa602a2862cd5f0541430e1d987e2a183075c3e750bf87721f8a85ec62b0fad37167778dc4a1771da43ef50b9874a1f8285bc3d10f9142d622f87caa167119c3e550b184e21f5a857cd5d052942b613a87d6a15709cc3eb50a988ca1f2a853c0150f91429630c87d49c17049c70550a382ca15cc3e650a18f9e337466f85b6a13f035409e509d87c21f2a84dc7df0e8e42663738ef0a12f189c3eb4e199df638643e750959aba194a849c1e103d61f3c3bc87e2a12307840f587cf1b3a1f8a847c7210e461f9a810c4b1097633f468a9020a11b35941904d7d9afa22aa7facff51455) (ReplayFast.packedGroup 6 0x42a294ec6710cf24a0a94dc9252302249a94cc7e11c3242e294bcac3046a2b1294ac2332527036c73f5049a0921f3a948d1811e394a3e2ef8606a51b17c43f351ad81a60c948d6528b9b2a10cc822515380d60632944c3e907ba451e3e4822d214d456606391589de73bcc41390b0996707043e58cb30fbe1f6493987e1250a451c10d822724024a1c823872f0e520b047938e19099a181c9448f8322a54a267bd9285242e1f246e4842b21694a1e3f082c11cd54a161a4870f0fc1451e3ef86710cf219cc3ea92830fae1c4437f87090e161f8476782c106ae3c9c17682f31c3209f414181c1044e480461c83ad228e356c065813d028a394c01f914118923f4c3f2802502194a0e13f82bf05d94a068d58144a4ff33948b04cb38fb249cc1e187e0a28f451c3f14cdf8e3a3dca66eccdd19bd48de91b87ce99bf338466f8507216e32cc872527d929a12044a54ff99ff217a4112527ba1c2332c86a4cc99992333473d51c98bfa472293cd0a30abe065293ad2750f9d49de0288148a4eb38fc86a527381963842938d1f121a149be77888651c9949b6065904ca4d705942be8190a4d3031c0ca520183e64802933ce2b0ade4342932c1c30329498e3e48d952491498608b80c7028d497e0648194a4bb013484f525b87fe10e42584cb399661f9a92cccff1a12402292bd04f1c1949560e990d4a2af031c8ab52539f5a3df2850d09303c24282920c6ab24821f5a928c27d0fc9493e08f8fb4a49b2b4c4148ad0a4972b0c11c8ac4a49303540c6524783d60882922c1e10441490e4a6847d129534f64fa8e0b13e5490613f9240a14334ec8508ebd1a7a352a920ce750d460bb27d2cfa50fb1372e57e882d15f5401e3749006a0ab41541e28dcaa47f03440c6523d958618445624e65a1be209c732523b8196063291ccad304822b4291bc15f1b7548d682a83c71b9548ce6468ca91a9148c6409809aa45f13b427d8d4b1d661b8c7ba522da12607b48f44d3ba14234ea915c235214d48a66c684b0a44f2bf41308afaa44b17b4911c75121a148866ad904ea42b11fc90a4c919d7632446a4521f8fc2433442f8f7ea43b18d484b521b8ef21dd46bc87cea4331d4477852178092427a90ace7108e6357e6af8d46a4271b8487352118dc21d54778520f8082011c3f2520d8fc21724905c7791c39328665090aaa4134024870520784563102902c7050e2a352a901ce2b0eaa4342900cff90fc547c628991f0a3d747ac3f051ff8ea237161e087e2a1f317dc87c8dc4a3fb319c76e4ce38fc639ec8708ce3228d47ee6638d091a8d479e8f38d4aa3f31dd46a551f7938e3e9c4e24e379a3638da8facb7116e60b2c1698d44a3e7450408051f18a22352a8f7cec7096a1f246c68d92a3db1d3c72151eb8b961de47a251d9a3b21f828f4c16502be39ea8f3d0e119c639ea8f2cbb7209e2ed28f1c6990d52476a8f0d02b08721f228efc051027947763f187df0e9e410472651db9a8e402421384baa3b3424c0f08f450b961f3a8ebc7e303c61f3a8eac1c3028d474e0f087cea3a340243e78d4702be11cc76d51cf88fe11cc6a351cd9b1a12e28e5c7cf02ce045c7da51bd88d646f28e4cff90449471e86c8cc721a1471611288250435470e83f9058a3832b0c1178ac4a37f27d409089f2a37b11bc3f351bb845a46e602690a6a36f1bbc3ec51b58fb20f043f187750e323e627c6c5091f193c1e2aa80cb038244026decdbd1e0e1f3a8d9c7cd1eb2351c2b890d2a36317947a087cf03f236ea8d7cd95216946b61158e7ea35714d42978d4aa15f08a48574f7d9efa1f528d4c7490d36184c84a51a787fe469621584b0a34705148d0c1d10325467e1fb84b908de11dc6a3519d87d242d28cdc7d507fe101c3e487d72333009c6d1518d8dde46328cbc7e303e643aa8cac1f30fc530863e681bd06ea057c792819506ae0d647958e771b7630846358d44a32716fc80484baa32316fc8048eb89a3f111c7ac84831a3d463e452909d114d46367bd86ed230e381c3ea518b938e03bc4e2518985aa09f417b51878202206c08351858f9e045c0b790ee9f5b08ec7d6510d8faa437c75d823f2219459e08e91669c731acc71c5183a152460603980711a8945fe76f903c9d931f5c0268ec8a2fb36540359035216945ee4a6807f129545e6569824515a145de76e8c991ced3b2676487d6a2eb1f8c3ef87511da21cac7784cd9831a20840c74cdb99b6336486a517389e214047594dc399b6335c8684e359c6a3dd271bccc31c6d360e6c18dc2a2e33b7c13f903d22df1bb43ea516d8dda36a28b5ccdf21b145a67058144a2cf00fc09f4f698dde3dec06581bd1e16398c08480251ed145967e98106a2c73cac75051618f923ff442390b6a2bf1d447e4515d9eb21d5c7e4515b837a3c92885cd8d221545660b08194a2af05840c951558ea21f327edc4351fb5454e2de87cea2a31bfc6a5514f96e244b45b9514d819604f269bcee51a6e39328a3cd4b1d66451a8a5c7170f5945263ef86731d85451e3a68f72a25b1aec896514598d639da8a1c0cb2255450619283231a9144fe5db8725176944f66a48f2b0646041a89dc7471c771b9c71d4e3590ce38d289cc6951a8d44de179882b05e144d63358d46a26718d43eb51319d663d326c1cd83040142963ea86730faa183437683df2149)) (q (ReplayFast.packedGroup 6 0x431c9284e338fc61f347e48e331eb23acc68c530d80de4c329c5c15d0aaa086a9c4c4d10f954dce9b99320a70f0dbc7c05385a50a4de29c1c7e30f9a457c3a88e371c85443e1b68375221d4e061419250a6ff34fc721522381ea03b49115247877e491a9bdd37b0e821f849b983c326414df628a90d2a6f713343e553798fb218dc73e4ecf8fc20f0c7675377a26640f29bac3470fad4a1694287d89ae739d49674cdd8f96199422690a899af335c66e4fed9fda35ca6c5cd8b13d94bae6c589ea9aff35fc975537389a21f2a6c1c3ad1b0548be91787d898430dcc6104e9198fa3a429b8c3dd0f9544062aa9100a26344c43ec533ba6761f7a977c5510fb14ca699487caa4d74b6c93552afa55e1f82912d2250f9946a633391a8a2ff4a148bf4d0da402343287ad0f525dd4dbe2df9320a35b0d048d6510b81b2442a71ace350fb144ee281913aa46b48d43e44f858f9210ac7c2536d9f7e3ed27c2c3dd0f9210047c2536b8dde1f629b4c6ef217545463849150a6cf1c2c8664d7b95d62bb46bd8ae8a6cb1f843858f4aa6c7341c77853238f9a177c2af9322a6c310e49afc40109614d7606687c89fa3492c7e887d6a6b7133421684b0a6b340248c884b50d2e39e29abcec5190e04f29aad2db07123f9c70e51b183e606b48d887e2a6a747a40ca4ea589ae42d2910d2211d494d463f181f31c094a8e95187dea69f28d48518a36a2c7458c3e6534d9c3e344c866534ba1ea1d040c94d7b95ce49346bd534985aa1f929a3c2d9218d4d163e68f59219d4d0e3f0871719831a547a5516b8f9a1d448b5915ea447488c3e64cbf997e33026c7c0791b1d4d0671f90e121d21dfc2b78d4aa67f3cac086533d9bf241a45988df7a0b637dc6e58afea6771d3c3328e4ca673207c2a253379eb2436299ace4326670b4c999515fa2be1f32999c2cb225a35646a253318f9e1de486a528ba516390a86fc7c921be1f52997cfe71f69437e6fe90df045e0f847c24d278f5e3bc2695cd2b1a4e1f343a891f11e714cb63e480d10096009c116806b214d47f663491fca40b1f849028d4b0eea3872995c73d1d654ca6266842b216946668cc87d4a64f13348d34d89a5b63622613cc271a894c964f2918b20bd4c8e8688d0f21a54c860e0815704354c7e64c8c971c194c7633887caa637373c3ec4e71929a252c9218e710f9d4c665c092ed9fda2ee26f4cde925d93ff6116822f0f9221147fe5293846e4a4a98bc2390f914c2e4fa852b13e541a6599906920fa4c2a98ac42f1a8d4c4e38687d8a6231f7c0df87cd25461f2a987c6730f9547060578cb2a2a703448a9524ba49647043e4530d80d23512985cb831fe532f685a8cbd1e394c263e690d310ba433a983c06700da449a982c7cb1e3a21347d85303868e39aa899c34722661f6297bc7cb099a4bda7e0c4451f814c060f08226a5ff112422387e6a5fb1f7c3a092faa5ef4bdc2aa87d8a5171ddc7ac52f7a5ee181c94585d70fc14a2e94587dea5ef1f2c2ff92f71b2a1f7c97d928b0fc207040658e829f8311447e09180a5f71f7c37a86731dc93b7e76f87d8a5f31afc17652f79dfe1f7a91fd23f0f913e8e19e8fa2a5eb12c497184baa5e7181c978d201044d40a672584b4a5171f2c33986f51dfe4a2c3e681bb208e3624772528b8f963bfc33986f525160704814528b8f961bd433983e71e3a14942c990d6a053411c81480d925161f22654cc3d19514bbe7bd8ee49bd70e8c3f04fb98fc2404472f4d7d8fc61d3c35d87791c854b9e0a392e70279355616382f29b9f3b7c31b82eca55b03548a952aba5564ab46e7506ba55a41aa6f1cde31aa93fae6f18feaa31f463c6be4dd7a31e375a7bcd18f1ef148f68c7923d1f71379691e8de4981b463c6064d7f9afe37aa6e6d18f1b9942069569080a0d34ab48345063a556418a82fd23d20bd3fce9558ff29fdb4aac7f64d51a55a354283ed2ad20f93fc69568ff09ba3463c91e8dd0a5db48f44de52eba47a26fa6c5cd8b13b14ba62e285d10f9e38c41105017857e405c97252e79946310c6a450a1a40238ac85087cca5cb0b0c16090cca5c7330c68a8d46a5c3428c0af8f410f9a4b7e3a88f591f914b76386928502794b6e87a87dea5b307cc3f185e90bca1f340f087cea5af0d6c3c88e191cbd4b5609e8145182631243f252d386923dd2968c5ef0bca0872967d009096d4b360268d92a5971f7c33287571bfd4b2690090931a19478e2e591e29b0730e46388d8303fd4b1e31b87d8a58b3bbc3a88e0ca587187430d87e6a583164478e52bf8ef24a6295ec5550c0d39063f1875121b932a66548e40a57710e427b8588a57312e442984b0a56f1f2c21583dd21694ad66c684070279305e7ac8d470eae3a32889c1132225370686d8dc1182e1f92959c0c1019e3522958c609212930ee70c87971e4d329e6c68ffb2162050409e8ca718763522957c6991bb31e047a54d8583763c926c4cd950b0e48ea851c16b21461f3a6f1cd8b1bc627746c489c5103a271a6bfd18f1afe25946c28dd89b972c346e58b0ea55b2d4c81d8b54a5571f645d792851759362e6c5923d936603644da4d8993ae36226eccdcd1bb147068e0923d0fa946b61ab91aca5530424400810a9a7b46fc69e87cea54f179430352a58e9e435a951c75120a132ce0ab8cb2a54345243ea529f9086) (ReplayFast.packedGroup 6 0x1f541ad91490f954946942870b1e4d312e3778ef0a5b34b6426687caa5b31f2c3ec87df0b9e06240be818323024b6462592512402181c108820b1f420d5c1ad85550aa24b2c9f18145028e4c7481d866b067a0e546c6842d05e60bb461c827d05063f4c608803f23264302928cfb50bbe181c9ef815d07221f642a881449f433e847da85df0c0e057492892a89f43082c90092a90c0e15543ec4c4b830606241ab8c4b19523e840ae92a90aaa1f627d0c5cf0c0e060c96c92010bd21f8c1df91810bbe05f476d87cf18960d5c65487df03120d6c7d087cb0ce23b9497787d89f431f2c3f18357195246047d09351192a38527d0c5cf0fbe060c0c4835906b60b3c79d8f33010610b475c84b70fae39d413f82ed0fb240ec7d092ef9c0e398a625d2d92302173c3ef818302fa06241ac835b18964bbc30392010bd2177c68f8edb0fc61f3c1df92c51c1a430c7268c671e7640ec79987cb010610b475c84b70fae39d49f052ef82ba4bbc9544d1f8fbe48042f487e3077e4b1482887caa5df15543ec531d82ba1f7c98e8ee50a424f8a625c7df0b9e0d5c0c5818323024b64625860702ba311c61e81890786089c97787d90aaa156c2a693e3263a1f2c81d86650cd6347c19e8347072a04bc8a08d490fae4f6c21682ed020203c461c827d0506009c9e187e50f923bac60c840101364bd268fc66b207606a41e1813d1b1a304c94093db05da3c9c61c827d04fe0a0c71892d51fa61f5c3e780f3024e1c2c2af90d31a3e43a2940ce7505824d6a625d2010bd2177c3f187cf077e4c7c70a52d9a302173c3ef818302fa06241ab9389041e085496c87d518964aa49f192810f9e3b6c7da8c2f183232a46238c330202307c01280270f961f943e486650cd610cc6ab93bf0892111c3ec8e1519324e2410c80af1c1a4bd42f483f307f2181c2a687e698670c8c70a52818312060c3ef93890b9e085496c87d518964f8c954820f23020d5c1ad855f0bbe0864303928102023dec1918ef10fb2341c71292c50aa230cc6298c9d19524d5c8a081451b1a306c4028faf0fae00fc74f8cfd26b14a0610a9389004e1f2c3e486650cd610cc2c480af232646449ba910aa7c743d49f14c4ba5b21f542e79181030605f40c4835903160d5c1ad93891896177c30385550fb1309e73a86ab1e4d3a7e9ad87ca98971f7c62587511de21bbc3ec4c4b8fbe083c7da8edb18324e2410a82190fc61f642aa8ef50dde181c70693511de232a46258c530b1a3a7a6a6d25d0fad3a7e6348c73059e30bc6a28c2925761f24013810d1d3e36fc1248c1b1a9a1f92634cc7318d2309a96cc7df06b61f649878ec2a30346043ea835b25b21f62884cdbb02123bbc9f5cf7b1de14b663ef930f1d8546062e79181042a083c9c4818302fa06241ab835b25b24fac3e691090c0e44449f387d91dea3cac6dd51098f9a1f642aa85511ca64f9a9f5ce192022181c8ba87d8a5b34b643ef85cf230208549c4838503120d6c1b793eb0f9e40443a891090fb2181c84d8ef10aa21b8494052d98fbe173c8c08215041e4e241c38381070a060c0c4835706b61f8c1b7836b0f9e4fac80891090abe181c96c92a91e6e4eb477793ed027a051460d8c1319521f6429a90eb27ca398461987cb0ce246247e953ed9e7a1f6296cc5550fb14fae3e6836b2302083c0c1817d03120d5c1ad93e70fb23bd47958dbaa30346043ec53e79e564aa28c0c35b23021f548a487caa303173c8c0820b070a060c0c487cb099a4f9c9f592d90c0d4fae2a885551ca605140858101187a45029f3c1830fbe173c8c0820b27ca1f2c2668387070238640c4835906b6381c9ed86710cd60eb417687e304a24ccc9f38ef10ea21f3490086070aa215549f4ce531f554f9e3b292d91c854f963ef818303120d6c3e584cd20763b9487a86ef27c7381c08051818f961f640c185cf070213349ef91810f9e17943f1911120221f341c3817d06ae0d6c8a487d51e5636ec79883a9226d46060c185cf070213349ef901102fa06241ac835706b60dcc1ba87d90f9a1f7c7958dbb1cee3bbc8c08ef11cc610b49e18eeaa7c309fc17653df8c0e057411353dd9c9a3bbc8c153db8ce240ec17953d984fa0b3417a53d7877a0b3c17953d58fbe1d4472653d383f207cc3e685f30fc5460e3e691831db94f463398f1e9c43173473a82c11c424d6c3e553afa75e3e9a9e7c42d0f954f3633287ca9d4b1f2c3388ea4a7973634028842b09614f261a2833f1e5635248b18c8f02114f1e3ab90d6a78b10dc958534780ea02ac9a353c387c20fac3e493c1804e1f529dfc3e108663baa9dec40709614eee2eb84cd0c0d4ee63769376a3871f8c7fa913f23853bce3eb8ca3195a3bca87dc3f721f54dde9429376a24f319c89353b7a01e351a9dac699259d4ece3e58f5921514ec66908f58a75f359c8f853ad9e563e9c86853ab9c9612c29d0cd8d27414ea62ef87cca74f40447da53a582d2065a65bccb709754e8e67587e6a4e349c43e653a19cea0264258539f9c420b04258539da1de32ac76d537ba6f61f7a9cdcae9249a2b9a685cd0b1e8d4e660e8813ea71b4e343e7539782ba1544028914ca72b1f3c694877f24e94e4e3f08347057a39aa9c8c7e125ae20bc94c538fa71218049008220a02b1f3c3c09014a71b1de42f28e7aa4a315543ec50c785ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3faa79cc3bd1e7644da670cce119ce3ce284cc7df0e7a4262a04cfc11d41501e28f909d230d39a63f083bd1cd143f63e587df0ce6435c2c890fca80b4a141a38e1e9aff35fc94bc98f27122632897d12f214d3db67b692970f9146ee8dd87c8a8070eb489b5401823a04447d68e14a7ff1bbc3ec53fd8582026a9fdc7cf0abe40242e18e7aa7f312143e7524d95c22bcc57a8ae7249a2b6a958cf152562351a98cd07d1fe22e0c98c53f78f0a352a976d2ed21e635d47f28beca6074c0c3f051d78f021ddc8eb52899b2a4a229fac4d70cde36ba805c06d20154fbe9f787e0a7e70f7c9944cad8b821f3a92bd2570fc542c68588cad02854fc60af8f70a7df394c19e90b8a77b1aac9de53e5a3861f629f6cb2d1dbe2caa74fd20121dd314e77790d6a213065c96c8194a51f16f49475289885a0632934c16724d1437e2aa8606a6eb10049ba53378f9a1d5c67b8cf1266d45c68b887d89943328462052ef89624bbc75c504b8fc23d144348e1ca4b712c468192f49d8b324c09e8c831d8936e66d487cca3c30fac3e553eb82ba154410d4c2f95ae416c5788b009da717947694c1f8aa217343034c1783d6305c3e6518d9e660dd476d53e18ce240ec33987d507860af49f053598f5e3dd296cd2d926b20f0c9905359a7124d643eb92d90fbe060c0be818906b2062c1ab835b231a307c057930f19fa1f5498b8c2f27d647846dc84bb1b1a496c0ab904a9b731f3468a90091a8e1f3c6ac847303c23b6c1b983751e5635148a28db8a3c31f342e187cf02ae0f0c80f53eb8fbe4c5c617930f0faa02bc9c493eb02ae0d1c92e813d028a1f246c68c1b008247842bf85c30f9e385c08883230f9640ec056827f1f5a437a8f0c157027a363467e91e109764bd42c492bb20124a2428192a90f9e1f8c9d78e170ea203b486753eb8fbe4c5c617930f0faa33f405793890bb2496c8f08589097613f494487c90fc6009c3a8903b27d6368a617c42d0f954c5e33287caa3c315ec810525b9b1a0ffc881d103228d4a2668a90092511307e0ab9389030606241ad87cb085a3c7c85a8c1f0202148c85d4c1fa1ea1f7a8c6d38926b21f5c0c4918d0aee17642e1884f02ae0d1c826813d1b1a307c25c518da7124d643eb87df0312062c0ab918d24b60d1c09e92cd23c146361ad818b0312060c96c93590fae46343e681570fbe37fc3ab87510fc60efc11181e30f9e157c9c480af0f9610b42588f1f216a16249678d8d0792425498b90a6a4b74e24057930f24b61f543e48027228e3634258842d0f9546369c492d9030606241ad83c3015e1f2c21687d91866055c21684b70fbe088c80f87cf259e19ac8c68c2ea6b34d64057815703064b641e1821aa79f1bbc71a5359a5b21f7c0c193590aee170c3e793cf22121a9c34b83c302ae3f1e7568223203e1f8c90087cd1f8e457a9e7d38907864c82748c1e1044944269ac85c30f9e1764427857725b21f7c0c1818906ae0d6c88484b91b1a10043e487d90f963a4437783c302ae4f3a6abc7b90f6e354c84753cf8fbe3ab480f93ce9d231f7c1ad81571b26051c1c88e151d5a088c3f19201244645249f1d2a90fa944269ac85c30bb215dc60f53cf8fc640bc3e64c1f8f9e4b643ef818302fa06241ac835706b61f2c60f87e3279e055c3ec91490faa442495493e30cd648541e18e910446407c7d39201185e1d9479c53cf8f961f643e787df0dde42ec6178ef51de219ac3a883c3242a4f3c1104c1f8f9e0efc0ab8eac98671f2c3ef86652152343c6ff52899a8e11cc3e781e306de3b6a9e7ce9123014d669ac92d903060d6c9e792891d720f0c3e58c2f02ae088a617c7df1dca3bc4332866b20121f3c962c1e103c640c43e64ca78fbe347e3388ee4a51310b43e5531d8f9e348480d53cfa6b21f7c3ec8f7b0306062437786ed0faa4f3c0ab93e30202009c3e587c90cca19ac9df840125e9442696c81830786086a9acd2d927120f0c9905323a6464d62958ce4b256146c61b682b51e4d350e6a190e8a5df1a9c80451818f9a3cac6dd50db9b7e1fd486d52d98fbe0d6c96c8ee523021bbc3ec53c38dde1f628c0c1570fbe4b640c1818923021f549f184cd0f9546063ef92d906b63b9437687d8a5b31f6496c87cd2302173c3ef818302fa06241ac818b06ae0d6c3e591490cca40ec33586710faa4f0c7e092ef23624e2488480af04324c7421687d71dd609fc15e928905ee363463491931db5442610a91490faa1f3488493e701da06bc10a9389085a347c30380af04324c743eb827f057a0cec17b8c691db617948c98ca71c19347e9c485511d8a02bc19e8d8d1c2e464c3e751b18786055c11352efa7861f641ad92d90f9a173c0c1818906ae069c0d592ef236215542668606a7871f641ad92d90f9a173c0c1818906ae4f0c0f087cf0bce4bbc2aa84cd0c0d4bbe0f087cf0bce4bbc2a884cd0c0d4bbe3ef91490faa082c9f392a901da03ac1078ec5067a363494083c30ce240ec17693db04fa0a0c710cc3925a94f0e3ef87d906b645243ea92d90f9a46042e7818302fa06241ab8e771dba45dc7778ef51de2426c7bd86e11e56359c6a5815702024f0c01387c9086640fc75f85890f9e3ed46738ca3216e458470b8d8d1c423bca98ec4cd085a464475c87cf242a3b6a96cd2d90fb149be93787de9f4340fc2c452d9a5b2) (ReplayFast.packedGroup 6 0x3b3e96d80cb0f9a0f0c3f0915b0f9e172c3ec92db01963b3c0e0818d03264ab43e487cd078602bc8ad87cf0fc21f7c3e5873d0ef2055ca5690a31e9652bc24c938ca95f428c0e08157019637a411290a524021f5c0288147027a0d1489454ada50a32cca55c09102793fe609e834325cd45ee56e8ad715be2bd45778aeb22f53b3e76792db019607047fc8192a0ab41543e44ff99ff20f043f14ff98fb21f7c3a887cb214607040ab80cb22da1f5495481a5078602bc3f0873d1ff2529e1e187e1236a49c2767cecf07821f8a767cecf0a7a14dc0ae92db0f9a3dc485181bd0196456c1e180af0fc251fc112920126613b3e76783c10fc53b3e3e68ecf25b63dc485180cb22b61f7ca5394a98f9e1724704947924021794057940aa94f0f0c3f04ecfa5b64a149898ecea94b489c8345309a75e4c22a51cfb110a23baaa4fc7e10baa1334a4b4e0188a2351a7f0c7cd0f9e36147f0815f0186034c0458e01293d47fe8ff8ef0a9433d648b58d4aa93f4e746a45435924a249ca1a949d888a351aa4dc7e10eee3d2c688901aa9334e2485454978bd2181a640cc81292d3de649e8f78a92f030c9f3548382ea520a98ccf7b0201509e3f185ed1f015236a46941c9b971f2402591029b0304049548325275d41be8378d811b962c12a0dc6731b5d37d66c68c40a2db1f7c339916c9e071f647598f029bef35b47e88af116062bfc6fb8df52836509c98c512588964492a4acedb00fa4f72a49c68f0d36351aa48d201044950267ac9408a91f3054a1652a58fbe1994952548d9d123a72a45cf311b754b0696090d6a06b035481a505fa31e417a825c5c1209552267f383831c39521e03d811d21dd363e06b8357031943e687c85f49bdb05740688deca8f70f0ca3d527da4fa363a6f4c1c102ae502ca41c19b255151be2e487790f5951ee253947b28de520c6f487d8a90b3c343e64de98382365406581952146055c6c487e124e638743e587790f9e3c346f493d3015e0892a41c3c10fc53f6e3308fdaa9032bf457d922704c6097c7e94ddf9bbe4a5aa3dcd9528de0f0c3f0947b28fa06f40658f0d032a428c1e087e3092a4e32a34d4690fbd37866eb8de0a8ff428c7a09330a8e30cfca38547d8b823c343e7547b8f961f7c3e683c30fc21f64a3d947d08ae19cc3ea947f0ea217a484c90d91e0e46d48f8547f87821f8aa3ec7cd28fa4f541098d88a8fb0f043f14dc59a3a351aa3dc4a70f961f34a3d845d0c0e17a46e2547b8f9a51ec0e08d8927a951ee1e087e2a8f31f3c3bc873d24e951de7d390d2a8eb210c78e5473907e396aa38cef3027d51be21687ca9eaf34747ab4ed980923b62927c373249d35ee0248d7aa8db0d1419f8f2aa8d7040c08080cf1e5537663f086911bb15046a0887dea8d31d44937514b8d3e452a82fcddd20bd3ece6398fb29aab0adc6aa54679fa604226cbd34f2111417e6b5905f1b2e4222a32d2971bc33784a31d243231d416e82d941aa8c3377482f545fa712135c10d536da6da1f3a77bc77f1ded51763bb8f44a387470c3ec52a789ae4a9aa2dc9251f82249aa2ccf3b05ed515e4fa811b13e551563eb8345046e3102858c7d7067e42c2a29c7cf209205c46a250f397da43ca980c1bf260150ee71c943aa8a3343c6a3544f9a8a3cec15182f6a89b08c4853508b8f924174845800d00221f926afcd6d15e23f448bdcb0722f545763e6915d1a8d45ee6c0933c9b1f252c6c7917b1abd512e61e8c3f1f69512679d83baa88f2b5c5c08aeb1fe22bfca22cdf5284d510e3f08777268551067f7943f9d36507aa1ec9f5235627caa1dc66f0c661b026c7c94d1b1e252a9a4c2d9269150e66f7942aa86f3fbc833942f9d36395ca0f942ea22f1f3c2ef9116a0971f843bc904aa86b24942288926a867395ca145431804e42743ea8f151e3950bea149068a85b379c6f7942b148e421c83a8e9b283e41a4a148e572107419c8418a73211246fc6cbcfe3269d436e86d87c89bdb012409e4cdf8fc649d43ad8cdea103429c1188f3a9fdb2efc7f64de98f9a1f7c8af875108ae37fa6bdc15d019a051a89ec7df0dde329a6dfc7c9004e36fc622913c9fa33f446bd5297a52e37a291ed2972479303694b8c0c9bbb4a5c6ee4d699fa235a29f6d3ed210135b67e88d6c9aa34fb46a84dd1a52e374274bcfd11d2d4d3e9a78dec9fd73fac9a78d96a0af4d3c7f59056a8574d3c51d54299fa22b22a13d3ed165d362e6c58a009aff35fc4ea54259b16280aa11d34f147950869a78a3ea83f3f44565541d9fa22b32a0dd3ed166150669f68b329ddb35fc4e951c3977e470aa07caef15ae2c1ca0753f986de3eea8bdc94d22f64fe2614c7c918523bb2a0bc23f1ef930be0ae855522023b140804fbb8f9e16ec7dd52ab8a0213c46a55069a7da2b8456e8af5160a41b46c0906925562cc49cd8c2ea82b032c70b5145a28a36eaa09d33305ed50463368ec2a81f2bac99ed3ed267950362698606a5f33b7c73a92f8a81707040ab8224a67b2c0c99e4f6d8f9e05a46f1c7cf00ee3b6a957c5cb255d3d8e7b18f891ec13d8e1678f62a5d73e5494d87cc9b2336443e64e659cca1f527f5cd8b1fd64bac3e78de32616281a975cd8b237e3faa6c5cd7f1b16274c975918b0f994bae6bf8d8b13a64bac925cf8f13b93f467e887d524963db43eb4feb9402)) (q (ReplayFast.packedGroup 6 0x522a882c7cb220a19c43ef51058fb21f848828de11c524a5c0e092db0196057493991531b1248ec3e490b527ea42743ea8c2f0fbe014439f94a8a52f38a40ae8cad03823c4a714c7d90fc24e540e08de125b6441471487d90fc2454c3e492970196362491d90b5283242743ef92c10e7e181c0ab94a91b923a042ea80511d894b0686b8591253e4b02a54c7d70c6e1a7c7d8d4750d814a5e71487cf195a36a43f180af1d4d37867148ee4a20b32b49c484d72641482e30994749c53070471454758f963d4468b94749c531f2c71492db22a61f249058f7b09ae44146c48dc92169441633887de9c5307043e592a30fc61f3c6568157015e3ada905cf7b0fb21f3c3f08cad03821f7c37386e10f9619c490592db0ec21cfc8a987c91c5236246e490b49c534e249c792451d4e38a43f1916b29424412a3ad3b31eb251d2905c7cf038232b495187e3015e3a9a9cac15724e5508e92b8f9aa8431bbc3ef4d1f9a3e1f7aa0fcefb1efd50763be8d46a83345f43e55061a55a1f22831c3651a914fb69f690629aa335448314ff3a7da3fca6f9cd511fe55096a128df29b17362c8305429a84a41826bfcd7f13d137966bf89e69ddb3bb44f34ddd9bba3792842d085285137e66fc94189ae335c4a0e4d6f9ade507a6f9cdf32841418683094209be337c4a114fe99fd2508a991c5bb2645529ea5387cca7bf4f7c1104c2f8aa230baa41c19929054e769ce87d8996b32d43e54fe582ba3f928ffd1ff0fbd320663d8c80a6d34da43ef4d7b8aa235ea9e2c669278946c68d887e0a78f4f1c3ef53bfa77e1f2a692cd25272946769c4919ca18f4a141a54e47886a391aa51d4a30f95412e82587e0a90f521c3e752afa55e1f82a03c15d280d30a66118c28a68f07f49a35391a5b64e428d4c43d23513f0e73a8fc2a24f1f842eb9366a73b1b9c384903ca6cf1f8435593669e133f9c80e521b99ce4582a4fc9f5024e27ca91bc7e106ae0d0c72d540f8faa2ba491c940ea45f1f843bb8e40a4fb2dc49998b729c831a547bf547d8e1639f2723c66b1c8d31063eb82bf0fae014413f8c409d9f4f9c63e8e16995b1f2c656821907861f8465987d90fbe0f043f18ecf28fa1f342f491ff27aa46d43a886e10dce19ac6a594a122d63dfc7208e42a8fb32b410c83c319660f043f18ecf28fa01ac3e4927d0fbe1f643f08211042615547cd8ef50dde0f7438c91ff1de248bc3d785251c3a03bc2e09236a4fb3b3c656821324fa0f0c1e087e304321f84659947d00d61f2403680670fb245243ea933b042e0844a3d80cb255203b407580e701c2527c2e085d50c061f3c0af915b290e4d5c0288045012a02343eb921b1e124e7434a86a52282351c6e48cbd1dd640ec7ac8fc11dba449c863549fa4fa1f647678cad22921f54109821701964aa407080e701d603b41e183c10fc608643f08cb328fa01b410894891c3a405c3bc87cf02be456ca438fb51e12412408f808d00ea3d548a0935702021544a4f802d23fa1f9413e82f4a8fb1f84786947d24161f3a93ec7cb195a3b3ca3d87d91b231f7c26b86711dca032c6c3909d216932b665687ca996b19c485a4cad995a0f043f14cad8fb202bc0e08157044a32cc90087df1d9e0f0c3f08cad0f9a47fc3a891b50dce1b847268d4b0cd645aca508f590d323dfa656c7e12122424c2578e1ca4371f84767921f1efe1f3c7f3815f1e1135d63eb8f7b0dda04243ea946d1aea3caa720cd111eb14936579924d15d13f9629b8127028935d63eb80511de649da767c7df1d9e1f2a6fbcdf71aea3f929bfc7e30ea24dfc72054b3a1463d048af4cd981aa01ac66c4cc18eee3302767cecf25b652cc10992ad0f920f7410c83c307821f843f187d90e7a32cc37785551f36032c38c8193245e3d04292921b1af232b469d54b3a9661f2a714c7e308863d6471c8e28a9670f04a5950bda17a32d484b54b383823b3ca5983c30fc202bc3f1875128161cf490091b51b22032c9a54d91a146067c6c854b38fb20f0449e94b30e7e1cf43f192db0f9a06ec9568a5515463b3c5218feb1bf6032c0ab918b22b63dc491d92731dda1f3c53990a3184a01b43bc906528b649f474b8de1252e273c4f494251f6219c433980af0ec62dfc5ed87d515d2502c75e83c323ea1c747598be9295250f491a91c3140e27f460690611fd24c94a10942313f2292c5248def1d2a3a64a158e891fde291c74e8e9b210e5074a0f9067182a2b8472b8af3285241bc56e8aef160e4cf45758ad722f252bc2e58fb70fad3ec60ab92730e7e1cf43e483dd0f9a51ec85a8fb12712502c90092c9296a1f5c3e483dd216a3ec466887e30f9e1de41e18cbb0a36458466292af1a8d32ee37787c91f3640f439087230e323acc65d922f19ae1492a54c15724e6153ca5454b5a712502c90087e32146055c06586ef00a21f3c3bc873d21ae1d34a3c94af028e31dc2e59128a8f31f3c2e49478a9670f0c3f05337a66e46ca836d06d283152c674e941ca9431ddc3ba94a0a9233b7c17a52c38fae111c2248f59258634447a8527f83264aa49d6d0a32759336e66d927e9d9f3b3c1e087e29d9f4b6c06581c103263b3c1e187e1214607040ab87cb01961f7c3a8873d0fb245b43ea92a9034a52442f494a6a9231f7c3a881c102ae02bca4894a69d9f3b3c1e087e2a95f014409e834525cd) (ReplayFast.packedGroup 6 0x1dd47a34cdb83263d043ec855b214606346ca87c91a56336c8ad819b07ae501c3e7947f271a4f7c7bd852d199e423c87352138fb2352c759921299b73d048518d2b22b61f3ca3f877919b53f763eb90a5220220ac76f8e471cea405c7ee82df1f1202547a8873d1a823474617909d0496441c0d181a12189441e3e691f11eb24d143b19106a5e31f843e58cad02ae4bc297cc7d901964a9c65682bf00a24be4176903b099a4ca46d7815707c21f5461792f0a5f309fc3ea867307be4ca2a4cc0af1965487e33987d4a58f33147755203a40632b40579320a4071f6490185510f9602bc96352038fb24b6c3e592030aaa1bbc06580af0fb23bc477291490faa487ca4c92f8a40702bc06592db24061f643e591490faa321c94281572552386c036806702f236c41af8dc7253e1f5c863904b1946327c70987cea53f51b494f87cc9c37032c96d87d90f9645243ea81951c361f6489387d69c374a9c65682bf04fe4a0c0288e1b0136369462d8fb2a43f1f648a487d51dca487c7784e418fc2475c72052f1a5e24eea825c7e1254e32b42e0904b25ca1f8c7ae9136a5474ca43e452f9a54e40ec3f087d9195a4a743eb870b1c6a40f476f92f91ec63dfc3d787e2a43f4a9c81d87e10fb232b494e87d70e1638d481e8edf25f2487c7bf87cf0f5e05a47b187e2a4071f6496d8cad240605747899397224e1f5a917d04b245e482e97087cea40702bc901529fa54e32b413f929d1ec640c46ff52c78fc232b42ea84cd0c0e48040ab8226a95b47f482452038f9632b40ab82270fc232b49908f232775436e4e78d7e985b30b486d4d298f9a34a490152a7a54e1f7a8a9ced70fb1443e19e8373074d46363e7815f03c246327efc1bb1fbd517e0dd92449f5717243bf914aa4cf1f349338d4aa54f1f6465692a7015e4c82953d2a71f56517c887915320223b52887ccad0382443c0ab8f12a21f517c95382c1195a454c8878e5f038215442ea86072402055c0578226a8bf133c3e55153a54e443c0e091530f921f2c7d58671195a4fa40658157031a1f5ca2f8d9522fa506ca5692c7253e42d43ea920b1b924aa46c68ec4992b3254861510f995a1f2c88787cf25b63eac95392a30fc60dbc828835903c63db479d8e24a833472c92b510f815e1f648878fab195a50649479320a833133c3e5510f815e443ca0c87c90382454aa0cc7d90f9619c49538cad2642135c160910f1f564fa4a0c8637214a4a7c36081c119664de4a3a91f31c8e397a94fc68f0d363d6494f51f382ae032c91d81932552365461f8ea5213a47ca887c0af1f561f64656910f1f624a3c9904fb18fb21f2c33892a7221e3eac96d91490faa411ca0c8cad01964c840ab926d19663ec43e480271b0d3ec696d8671259618dc6c88423086a524c7d8520b8d82482c84b510f8f9632b426b9372a83302bc7d587d9254e1f5c9f49419251e32b499054198f9632b426b9372a51f154494753e982ae49b27d5cfab195a02bc99053b79a1a4eda831c7e320c6495a7d5d2a71f564fa43e780cb18431f340f08c20a7d3032c7d587cb09ae1f340de8671254e4fa48a9818d03261f246ca94191b5e058485a87d5213a47cc3ec85bd09ae1f340de85510c0e44448a08dc8a3e7055c72991f2a7d33eac3e592a70fb24b6c7988671208e43d41ac83570f9a06f4a0886ef0faa4fa42de85510dde135c3e686710c0e443c8888f2b27ce398c84e820b0f9a4a448b153e9837a055c9f44fab8fb2032c3e584d70f9a06f43388fab0f9e3d9c0af8f251b2a01b496d81e129293eae3e584d70ce24a9c16087cd037a32b47d5818d074e50646d787d51aeb055c1a1833d27cd3eae3e584d70ce24a9c16087cd195a4b6c1ab90471e621b9c7d585bd0aa23b4c30387e3240238346ba92211e5d35d637781bd02ae35d27d5c7cb254e4b6ca0887d50ce2411c3778dff21ea0d5c26b82c1037a32b40ab8fab02024aa46ba926d18fa0cf484e80270c6e49449ab8f27197a3c743e48d8d0b821a7c7238d0f1e9237143d64fdb9dea508aa51d2db27a94a7e3e5929f29454a9e9538fdb27ba4e543ef91c126961f842e08dd90f96135c338815d295615443ec54ab8f960704065923b03263654a0c8daf27661f543e6948329554a9e06593dd1fb61f2c26b87df0ce21f849ca85c10c0e48042ef87cd29564a9c0e091c1195a064c0c681611b2a50646d790b50faa42740ab82272552461c049809103463dec19291411f16368492b87d71de6327c93b54ab8f9607048a987c9195a032c0ab923b22ae089c6ca8daf2956024485a87d5028e37246519140a957032ca55923a9adb35b47e853dd815e4b6c3f093951fb6170465986a321993f6e0578fdaa6971f8434e873f243d526603381949fb732b49905451997a5142a38d4710fad528ea518fdb1e39522e3eb8ef3067e0502709cfb51c264302882ceb30eea3dca9cac7d90fc24e543e587e10f9e44143e6948b2932135c3ef86711b2a42a403681bd02be0784065934b1e624f7476e8c591f82412434e941ea9333c343e7548ba20a1f340de87cf02be1f846569245203e07843ef867129163654036808b29323b6c77d8fe126963cc47bf8edd0d3a3f027f0c7df0ce21f3c3e681e129163654a4c806d037a057c0c280f91fc239dc798873f1f81522e3ef87cd037a057c7b38d9f01f2))) (q (q (ReplayFast.packedGroup 6 0x632799c0cb0382063292ac0af24a93f4e3f182f7217e3b7c82790e6a4ab1f646d2920325b60d5c2a880cb02ba49541c28ded027a1f24022803f1fa54f5e8ba87cc9fa71f642a88555240605740658e531c324a9c8db903b195a0b0417982ed189e49b43eb87cb214a35d43e6917505b23f4c7835255a54e46dc81d8cad24060b0417982ed189e36943ec855102ba155493687d726364b6c7788eef06b20d5c065925121ce49543e78f0d0f9a1d443f19419058e4f5c16c81fb1ebe3ccc08f811d022e4ff402280490f921f2c6aa90a4a4ab1f6465692a724060b042a8815d0aaa49b43eb9251236e40ec98d82f31a0e0d641ab80cb0f9619cc33587d524aa1f343a885df0fc63cec61581c1032930ae6ac8d47195a428c615816927fa40249b78e4b1eae39ea92ad2a7236e40ec656920305820bcc065815d037a3a3c9f381950fc60cf47f290a325a21ebc79392550289369605792a7236e40ec90182c1195a0bb476f8cb3207946de06591b69ecf1f8c1b182cf217d46de8db8cad015e4c828dbc0af236e3d9c2a887d89ecf3d9c90187cb1b4a528c3f191b7058232b479a81c103263d04818918d099a397c3038e190b7a390c3e78751184146366d28f670f96528c3f181c103263d049dd503185960b4c8054f35a54e480c1608cad226e1f54266941aa947019c03692a724060b0479c87d5099a506a6d2cf67038206327b6cf231ed9430e0de8f9e9ecf3d9c90190470dde1f627b3ccad1ece05fc86181571e25430e05787d921864b6c9018da50fc6393477794a30f9a3cd47b3817902fe36541ac91b7206242d484e81010416460c8fe918d0b7a3b4a818c4cd0f95430e90192db254e0b0465691370faa3b0c3ec4da5815e4a9c7b3806724060d6496d82c11e721f5476187d89ecf02bc7b34f6d8bbe3db27b3ccad2642480c8db92a7058232b43e58f670fb14ac66a3842f25613d9e1ac92db1d861f5489b928f0fc6528c3e68f670f9e16f42668ed2a51f3ce416782c7038206547cf8169099a1f3494787cea36f02bc65692a724060b048db8da505e2430c8188e5f18e2402c0e0923aa06332b499080cb206243c43ea87d91b0e4a8e84e8027254535d60de93e6a063411c90150618dde411aa01d403214930a6614809aa91f52c4a4751b7995a46dc0579320a36f02bc8db4cd9a0b23ef28dbc1c1254e480c1608cad218646dc73592851dbe39f406587cb26061f5c66c8fb902ae0cf41a1818d20c201b40338f39206249fa66cc0cb24061f2c3ec87cd037a33643e48d75214946de90187cb208e43d48db80cb0382055c8308101213a009c99487c8a187430c65680af2641430e05790c328fa07049538cad24060b0417880cb28a61f643e592f10aaa1bbc7729047208a1e6c39e873f0f223624956806722fa3d747c387c909961f8c3e793710bca32eaa29c0cb0faa43c4a2987caa18702bc861521783a205129f4c0cb0122055c09e50c3a54e430c3e580cb28fa480c1608cad05e236940e0815727d2089c95487d7242e4ab40c9923b0f92066c7ae900b1c8e1f343f182cb1ed1485e901815701961f641cb9047242e361c3e4909d2651443e9998e42a187032c3ea90f103821f2ca29d2030faa4114266941aa8fb51f43e79203058232b406580af0382055ca2982271d6e4c048618f230fc61f34a518751221e064c93f81c506860e9aa29cedf196639f27b4d28b2965459e90187d901961f3c792839706b20e248b38f6903ea0b241689452a1871f543e58edf20c205743ec86ed196640f2a3ecedf02ae480c93687d728fa4a9c0578157195a480c0e082271e4649b43eb80cb0f960b0483087d904fa0a0c89b92a921861f349dd93cd0f923b641cb92aca79b1aac26680cb0b82391c2158401280212f474193cd2011430e06581e901d6066c96a83971ee14186901926d0fae1f5483087d8993b3274861540180da3d743f1875128013a3e95382c11eba3a3c9eb8f9ea0c3480c37690a5208e4182a00d33325f137ee7f39422a387470c6fd53e5a7ca37ea7decfbd1bf53fd67fa8dfaa407070490153418f9e17249a0528b8bd21d449454c89827a051c6449400a45f1f6431c855b207935568a08f6f9fa63dbaa4cc27f29321f5a7eed16b1b863384905c45b22c1410e76f9042a5e34a9c65682bb054a0bb297cc7790bca390aa4ccedf28f936ce39e8db2a4ab170492a547da8fa1f627e7c2bf00a2026a9e6d3cd1f9d3f163e586731f89480e9018cad015e4c8271dc73d1c75480e05787cb240613343f08cad0baa1f642a886072402055c1135203995a480c0ab8f12a40702bc90187cb0fb2032c0c9818d00ce01b4a4c87e1255a1f249538cad25f21f5c72390a525e23d8c3f1920b1f0e1f3c2e08fb69f0f064c3f18f411e4a4b843e68d610ea235147c38e42a4171ddc3bc920aa5e3480c95687c90f961f643f09499019606340c992f90fae429472390a31dbe0a0c13e882b25e2156c2a691011fba17042fd87cf1e4a1f346aa922f296634ac3a8878f25864cac3e34d55a2020574033806d254e32b43f18f5d1aaa44dc6a28095028e30bc0e88c47023a070c01287e51c0a31ac9a34fdd8f961f640659203255a1f243f09499031a064c97c87d7214a4bc48808edf1c8e428c033806d254e32b47ee91371eba1f8c91793331e821cf466d8eb32426) (ReplayFast.packedGroup 6 0x32b43ef548581f63b126d2c7cb0886108c775513185da0bcc76f8f3b22621f8a893d1270fad32b66568da5015e4c826d2c0af1b4a521490191b70eca459c70c948320224a9c81d8cad05820bcc81881c1247540c67ae90311c85520e05787cd1b4a1f6437781bd236e21943ea9485195a3dc491d81572906089a8b3c0af254e46dc81d8cad24060b0417991670f9a52146d287d90eca3a3c3958f331eba40c43f185e921b93a3e95391b72076480c1608cad05da3b7c17991670f9a52141d392851cbe36943ec87cb0cd61b9c7478f5d20621f8c94585e922d644c2747d4851e65459e05792031b4a1f643779485037a32b416083a71cbe46dc43287d522ce032c1a1833d026e4f9a8b3d2a7236e369443287d52076480c1608cad05da0a0c1798c4f037a52143b29167019648ec747903125f21f8aa42c0af240652143ec87cb099a0d641ab8e21221e404476a510f8f9a369437781bd254e46dc81d8cad24060b0417988650faa1f2c70c866b0eca032c0ab8e8f1aea1f8c888910e9c43480c95391b71b4a21943ea87d9195a52141c2903b05820bb414182f3189e055c06581c11b0e089c0128e20a90b02bca428cad254e46dc81d8da510ca1f5494187d70fb23f4c2a8920305823ca41768f5b1dbe0bcc1ac87cb0dce1d9492a928f1b2a01ac7ae87c90fc645cc78285e919c14a3e6d287d901964a9c8db903b195a480c16082f310ca1f543e5928f0fc617a42668ed4a4ab36943ec86ef019652147e9920306ae46dc43287d524aa494490192a7236e40ec65682c105e61f2c3358f2728021f3c0ab9300a90b36943ec86ef0f9a06f495391b7207632b490182c105e63f4c1ac835710ca1f543e5866b0eca032c74787e3266649540bc8f5f1e4e494619e81371ae93d7e3f187cd25f21f3c0f094aca4ab480c6d287d90dde46dc65682c11fa615441ac835710ca1f5492a8f27067a3d7a7e9c0af1fa54bb65c092ec9fa7480c1ac87d9236e36943b292a720760b0465682f31fa61cac9288f5d206205fc0bc87e31ea643744308f230bd252b2928cda50fb23f4c39592a7236e40ec656920305820bcc1ac87cb0cd61d9492887e326663d4c86e88610bd252143e752519b4a1f648db88650faa3f4c65692a724060b0481d92830fae4944179835701960d643e586650cd61d9416382cf1e72430c6ac87cd1a8e3db46f6833d0382032c0ca93ad220137b665692a7236e40ec6d288650faa4a0c3eb920305820bb476f87671e4e37b434a87c91ea234742eb87ac9fa71f6465692a724060b048db903b1b4a21943ea92830fae49441768edf05e60d5c3e586e70eca3f4c793833d185636540358f5d0fc644c47b785e922ea3f72670cce1241645aa8bac6ef0196055c6ba4f6fa36e369443287d524060d5c37780cb0f9a055c6ba4c2ba40632b495382c11fa63c9c19e87d9236e40ec6d288650faa4a0c3eb925105da3b7c37780cb06ae1f2c373876518561f8c8988f5f0f9a17a46e18ce122d6115c22d9161004e361a7afc0cb02ae35d2615cda50fb21bbc9018357195a4a9c1608fd31e4e0cf48db903b10ca1f5494187d724a20bb414182f3189e032c1ac8f7b05b20b1c1678f3902ae430c3e68f6d18561f3c7af811d02223dba615d1b71b4a219490180cb254e1f5481d82c1195a0bb494187d71dbe1f2c332866b185607040ca4fd38fb232b49539203058246dc81d8da510ca1f5494187d724a20bb414182f3189e3b7c1ac87cb0cd61b9c3b292551eba40c40bf87e325f2459c7e99130a4ab1f6465692a724060b048db903b1b4a21943ea92830fae49441768edf05e6032c3e5866b0dce1d9492a87e3266644c497c87cf1e1a3f4e3e6928b0bd245aa92ad2a7236e40ec656920305820bcc6d288650faa1f2c16382cf1e72430c3e68f6d277536966d2815d254e46dc81d9203058232b43ec92551fa645d470c927f0fc639fc78980af03760bcc10f87cd2062480480c4e7f8fc6480c70c91b70f9619cc3ea86650cd601ac3e48d9502ba15442aa854d0ab61334065926d1ca61f5c73f8091027a051c94283431aea1f348088ed10ea21cb472192c322be43648b58eeb1f4e3acc84e8615020e3c841918d471c2a15c43e74e7f8fc6480c70c91b70f9619cc3ea92a720760b0465682ed05e640c473f87cd2022406273fc0cb037a455c6ba9141068639fc127946aa4ff46dc92a87cb0ce61f5403692a700ce480c16080af1e7145d66d2815d195a45d40e08f12a2eb45d43f18fd3195a480c16083a70fb246dc3e586730faa36940ae855501960d0c19e8d750f9a1d442f481c124fd45d69539203058246dc92a87cb0ce61f54033806d015e3ce27e9d1b724aa1f2c33987d500ce01b43ec8da502ba4a9c90182c1195a4b6c1ab817f030a3c4c2a885551fa638641c28e53027a35d404887cd1e7245d27e9d20324aa06146d2815d0fb232b40bf8f130aa241343eb92db236e1f2c77886730faa155495483570cca19ac16092511fa61f8c3a887cd27ce03b419e8fe5282a3c9c9f487cf0b821de4968927b227344e43d64fd38fb232b49539203058249540c28da502ba05fc7898551209a1f5c92892db236e1f2c7788eef0ce61f542aa92a906ae019c036903b1eba3ce417b80911dbe051c8738c3d0f763f4a92acda502ba32b492a81c11e25495606592550382)) (q (ReplayFast.packedGroup 6 0x844708547b815e51ec62f8e1107821f8a895ce1d25b20ef489593d6a7b332b40c0900b020200949ec547b98be032c65685d11c2251ec2c490a329121f7c80b87cf042207049b68edb290e044403e80750f96452499d87d51eaa39842b0856d295a065c96c90cd269a1aa46a354ad8f9a402ca56914505ea03ac9c04e6198be1f3c65685d11c2208440e083c322361f7c70e934d0eea39846a5866b1ac642649748e151dde1f340768dbca42715540ae911b01b21f7c65685d1072638743ba92131eba455484c4dbf81b21f7c6568d63213213e428187510f921f340248dbe9bc71f543e78cad0ba252241088edb1eaa01f46f180d923f2047c3ea81172282358c69685031c2a38f43e48027221947e662f8cad0ba252241088edb011a47e43ef511ba2361f7a909c7df0eea484c6a58731223147e62e891f9042e04f28fcc3931c3a38248fc4c4d989a0bcc1768c4f18721f92983cfe706de38729ecc02d27b21f92a56c06d295a47f49834c5f995a1f7c3a08c5f09de13f47df920d28221f549028e611f564cb43eb520d9f7e32b462f84fd0f9203643ef87410e1a15442e880af202e48346e5914b0f9645249dd87d50bca009c89b8c2921021f8a8a5ccad18be13f402487c89b9732b462f84fd00d61f227dfccad18be13f43e484ef01b21f7c3a085d11f7e50443ea802700d6372c3eb914b0c6e1a7c9028e61281a48ac76052058ce21f2aa06ccad09fa01243e45211a4221f7a7dfc7cf195a317c27e87c909de13fc06c87df0e821c342a885d1015e405c7df940d013601dc90287cb22921f54013944d226148161e183c10fc63824902540d995a13f402487c89f7f32b462f84fd00d61f22898cf552261317e62f8fbf195a1f7c3a0870d0aa21744a068f091e22151262fc7df195a1f3c71887411f7e1c342a885d10d461eb47f384d31e12317c24a932e9e1332b43ef87411f7e50443ea83ff080e4cb43eb532f995a174425e842d0f953efe65687df0e821c342a885d11f7e4cbc60f8f110a8a129425685890b4e1eb2788ccad0b4a16a42c484a90f594cbe656849f093612842a285890b5a1eb2906c3c3078248343f14fbf995a17443ef8741202e02bc3e78fbf265e18047888f092462026c3e5842d22921f547aa9241250612f420387d69e131f7c65687cf1c621d0438685510ba23634028808f26721f5c78490ec9e231f7c65687cf1c621d0438685510ba20f0c9b68f11095a4ce2997c7df195a1f3c71885d10e821c342a8932f0c0d4db6656947b29124db42c44fbf8fbe32b43e78e31015e06047df8157044d3efe7df8cad0fbe1d042e887cb22921f540bd818100d61f243e78e310e1a1544a4483c1078641243f182a30bd23d327dfccad0ba21f2c2a884cd0c0d4cbe3e78cad09364cbc7df8588a65f127c2509339265e1eb262fc7cf267212f403f90eca0933ed482493390262317c2028c409e9b32b42e88551015e1f8c3869489202e38743d987b50f6201b47a68f5f29213cb679687cc9c5b38b43e6526da152212477552e5a90a042a708d3210fb238443e587df195a1744972874122921f54936818702ae3f3c653913725fa40ec94e866b0cca480c3eb4f5d995a352c81f8d630f92009c6bd918706463852901c7df05da3b7c9018cad030e3654036806b03023d742bc87c90fc638ec99991391ef61d94080909d243645843958ce7199a3d4ca0e9212a2731f7c2e887411de2439c75987af0ada44e2901ccad0ba236543a0858900da01ac7ae87c90fc6140c2798eb32666484c87387750eca3d4a97ec7cb195a4b9493681571b563dec656818700d606043e48101213a4ca2653c7df0e82061c8a487d509ae329c3388e071ef60604080526d8fbe32b43a091490faa174480b926ca4373654656806d00ce01ac2bc921b226138463ec8cad25ca061c0ab8e109f9f39d404a90cd073604f2972d321195a1f7c3a087cb25ca3f3c97e87d50fb249b63ef9499236d3f3e0ab8fcf24da1f5c35587cb2406459c3ea92e524e643fc7e787d9195a1f7c3a085d10196055c19e83431aea1f34965926d0fae0e3489b842d0f5a34dc81d866b05da4c6c13e828322761f2402480271f2e026c8538c19186e09348b2513b8fae1f7c89d8f511a8234746a38d3f0ac61b847d04d37a26e32b43ef874101964f543f182c7059e34dc3e48049004e30a48974d37995a1f7c3a093d50fc634dc7268dab0ba21eb43eb842d1c8e318c7a88edf0e623d8c7b693ba98c7350468e903f25d216227e7d1670faa4b943e5927321fe1f643ef8cad0ba2387c3a090cd1f9e1aac3eb4fcfa26e4cb49418fcf0d5231cc63150ff995a1f7c3a080cb09ae329c3388e071b0e1f62a41c5912151459e3e58cad0fbe1d048a487d8a407480c972927302ae32b42e887df0e82032c09e80510fae1aac8b34d3f9de2439c69f8d39207e520c6a54c63995a10b43ef8741054a318c7aa8d450f9e356475f90fea2cf43348b387aca4e7055c93987d8a5cb1f7c65685d10e824b9494280cb0fb21c2c3eb815723bd4a9e0fb87e2a90715b42c451679c320e9a8dbc7df227a1bbc176903b1dc943fe3ef877f0f0243fc73052e98eae158c6a35203a4061f549908cad25b21f7c3a0818325d232cc866818924821f643e587df207636ac6c384cd1c0d480e3ec8cad0fbe1d048a487ca995b) (ReplayFast.packedGroup 6 0x342497a51a58802469267accf519f2108496752b18886113495850378d5240da7ebc3ff085612ea9e2cfa90f99425623884931e2a42ca8d4c7e10bae4d9a926cae124994fe63e48d9501aa46ea6a6d2850e1a1c2c6a65113809a1f2426693caa41f405c907880522260512a49c4cd251212da76bc69923ae3d2aa47ce97291d34168048e371a0a42a2707c569219144ae587826916194f469428e7ca50f4f5c3f083c3250d327e1ee802b0f914a1e65693d70fc24a1c96c87e10582397a943c7d9250e327c9eb87e1195a1f2c9e884d70fbe19c48958e0f085a33748088ea51dae42748548c1f02ae0d0c1a387d70c6e524c36093f90e9246a484a93c50f921f5402480cd046a051c7eb9311188a4502988c101020e399c654820726220b9479890eaa7f3386471c8e3727f21f8a943d3d70fc232b496c9286a25744ac76b87cd037e32b43e593d1085a1f7c752909d1916055c64f87cd19063cac065810a9917427464f81bf02ae04040818c8b1e5544ae9eb87e1195a4b649434ed78fb232b43e593d10fbe19c49eb87e1058215543778ee51dae39b29cbc5df21bd4f4665685cf27a24f5c3f087cb272e44ac3ef83c3195a4f5c3f082c102ae4b646f58fb91c320dbc1ba80af0fc61d4406581c11c86089c0e281972836402c3ea82d3226d44ae65693d70fc21f2c216912b25b24f443e7855f0b1246dc3ef83c3195a1d243a387cf0bbe157c9eb87e1058237ac9c98e6b25ae1f643eb83431f76445c9c1932d02ae02bc0e08d7b044e500c3e451b781964f5c3f081bd0fbe0f0c9cb8cad27ae1f843e5842d25b246dc1608e6b0fb2055c9dc5397899a1f2a9e8d3d70fc232b496c93d70fc20f0c9eb87e1058232b473593930fae4f442e79396a7730cf41a193e71d0a4ee43ea53978fbe1f643e693d70fc20d0c19e87cb099a055c9cb87cf03c23f529cbccad0f9646dc0ab8f2b085a179430381bf272e3a1406692b30f920c8c8524e859e563a143e55397819604229e8c7cd0fc6055c0f58fd49d0b4f9c74293d10fa944ae3ec912b0aa232b42e687cb272e358c3e684cd292d358e9eb87e1078613346568c1f02ae3c8c7ea5397a256154465685cd27ae1f8416087cb0fc60ef40578157223a1f3499692d91bd544ae3ec912b0f9a4f5c3f082c1195a1f2c9cb8d6306861f7c91287e30bd21d446e18eb31da2346470c8e5d290d48969eb87e1058232b41de92d91cd54e5e89593d70fc24e5c1e193d70fc21f342f492250f9e1f7c65687cb0ea2370c84d8eb3270e0b040579052a70f38649c350538f9a1f7c3a8909b1d6645b43ea85e9226e37ac82992db290e48449fb52258f9a32b43e585bb0abe1f7c8b68751244a1f5484d93af099a3c1ca4b5397a7ae1f841608cad0fc60ef49cb87cf06de4b646f55397a7ae1f843f183bd058232b49cb92d91bd54e5e89587cd0fc64e5c65687cb0b76177c057860727ae1f8406c8157209a1f5c1de82c11c320dbc78f9137075a07041134f1f8fbe32b43ea90a522921f243a391171af54e5e26687caa25744ac9eb87e1058232b41e192d91bd544ae0ab93d70fc244ac1a187df272e46dc06c8cad0f9610b4826813d0fae012401f80450f92429419291871e3e009481d82c1078602bc0df8227189a04227eac0af1fa93d5684e8eeaa25703643e591b702ae394c89591491aea1f52895c5851959391e68790d6a72f13343e54ed996023f8c82d934f1fe642245c18d6b1db241aa6d1c3dd07ce1f243ea802b1b454cf66c5905720ca3a5c5258e951d1252c460a8dcd1bbe436c4fe8fe914923a647f7943f15c22bcc83789cf161a1f5c49e87cb15b62bbc583906d267a37cc5758b8315ae41f4a19905b20ce2c048439121148e50d4a1c918f25e727e4a3089e4a36f055c3ec8cad0f9646dc2e793d70fc202bc1e18555099a4bca909c7cd03c246028dbccad0b9e46da976cbbf16fe1f54574917915de2b5c5808aeb20b62bfca22906b17064fb48e1907f1d0e41647f892eca36f06f43e693d70fc20b043e587d90aaa02bc99683c3236d4cb626690110c0d38363f181f71c1946de3ef86ef1bd63c9c96d917f236d4dde3799376a7af4f5c3ec4ed9a88a35b457f54878fbe1f349ea87510bd238ba6c8c2311f2138463e58f1f004e487a716cb7116e61ae435d8e2ca7af32b49eb8e110f9610b46c84de3a13a405a6c8cd910f95405e97281009cb308ac72c4e11995a1d043ef5489819a522262fce0b21c53b867f38ee0a7af02bc9eb8c5f195a17443ef8e1107860f043f18cb31e354f5e0578cb3195a4f5c3a087dea4db49b43e5547b9be62c045c1905b20f94f5e05793d6a9131f540138f7d19123aea9ebcc5f1c224f5c1e087e2a7af4f5c3e591490faa32b42e88c5f1c225224a3d80d9202e1f3c6f194871db20e4c99692129db3446c06c87df195a174476c93970f921f5c81f8e470eea1eb4895869525c1521e2aa815d0f9e32b40bd8181290e3b6c7da910100fa01d47aa808d022252149ec4de3a7ae1f2c8a487d5195a51ec2bc85d10f9e378c9b6815f228636fc96c932d89e64cb4893536d8fbe1f342f4860727aa11648af4dbfa23645243ea8cad0ba2317c70894890f9e057c8a18fb525b2047c70e87751a96085c6df4de3a7ae1f2c8a48cad0ba2317c708948928f601ac0bd87c91f6a13cc6f153d798be))))) (q (q (q (ReplayFast.packedGroup 6 0x32c2e587cf26be1f34a0594a7264136ce6d993e30f9536ce2eb85cb0f9e4d7c3e585cb0f9e36cc3ec87cd2712175c3778c4b1b521e3c22c916b1d663e647e553e3a712175c2e587cf26be1f342ed937301960704a0594a7a3b21f640c9909922da428ca5393e2a39348048e4881704454ec62e587cf0bae1f8c3e58d8d07e60fe43ec93b102ae070480b909d216a19ac9af87cd1eb211242238777211e3d3c7c086b525194ec63ec85cb0f9e175c3f187cb256e1bbc33593b102ae366c9af8f9b207a1f34676872325fd4ec63f1815d0a964d7c3e68f590892111c3bb908f0fce1ad47a7535f8376078480f881704494c260ab93091b2a4d7c3eb91270fc61f2c0de93b107ba0f841ef93a71b7e37229d8c1571b2a4d7c3eb8f93261206f489387e30f9642d4775866b0cca4ec47988ef72942450c9428345222a07840af93c91cee1a64a4e4c5f8446205ca0551158f9e40243bc91151efe331c39e8c5e9b7f405c3ea8323064a4a946df530982ae1f2c89387e30f9a1d446ca8cdd26be1f5c9d88eeb215249b41ee83e10cd61f540e093a71b924aa480b8ef1064a40e439e9308a2871f5ca368ef6a7e74fcc3e55127a24e1f340f581c11b2a450c3e580cb02ae44749e486990d5244941e0936d295a4adc3328d471e621f6421f8e031b1a0fe496e90011f3639f49d193baa95b4d7c3eb87cb295a19cc33287d51e624aa4a368ef6a95b4ca484e93a7202e435c7728e619b1a42ce687925aa7931f346ca935f0fae1f2c25b84b129423bdc94290751e9643347f38d2125b61d048e891570cca114495b93c8a23b055c06591270f9a07ac0e08d9522864d7c3eb87cb223a12dc258902b29423bdc94290751e963f9c69091d10cca4adc85983e1202d44760ab80cb0f9639d435183c1223a02c405690a91dd649b481d83dd07c21f548c490171d0201047855127838236548a1935f0fae1f2c66e80cb02ae4ec4775926d07ba0f846e487d5202e0c8c1928dbf9b1a40ac64591e30f9d4ec681b8f31096e528477b928520ea4ec47a5514382ae175c2e587cf07820704756536d83d606ec11153d98446066c0c95485a7124ada6a1cd431cf531366c6804d20521f5a78fccf319e21f2c98a90b49beb12ec75c8df4a09b1f8434c8f4b25b64a1c3e58d2129253c1e86b93a7a13a3dec29181009e5b15443ec50cfa19e3cb486c85651e464e9a622cc450f594fde8af87e2a0a715443ec5387a5ea3baa9d5c4072755521e2a887d89cbb13343e54d1b9a36348472152098ba61f3c2f28e3f0ef24822a50d3751ded32c68688cb122bd3bde6c683ff0279408e3e780cb204547663ec91d925b620943f192010fbe1d441e187e11dee424c3e5911b1bfe426433594a09897312c3ef4ef7904a1f8c3ef92011f023dfc394902e9eff1f8470e88571efd476696d9201104a1f340f087cf07861f848ec87d90fbe424c2e58ef70d5238743838ce323ba4022a52c7d7161e5292768d1490f9550be96c8a42a10725348e7894a995332a46468108a0eb1cfc35490cca3cf1e2c37e91e6a8bb1a64a2e54639bae377c4e789e313f2379c8df946128c61f3a701c46f1c0550967768dd71bbe273c4f189ff284a292c74a8df114923a6483994b12872291c8439075210650ba6e1caf115de4e6c56b527d9d0e49f43f152258f0e39ea993c5d3264d45366c6815d250a14fc8a64d639cea38643ca8e5ea6a7365424993529c1f1f3c66492cf0d32351a664c7cf1992403c8048e0ea14b4ad49aec40126b94ace0ab82229fab428c0c94e719ece4c32a01c5bf2805497e6a2930d02da497a65fc7cf19f232fc9774e238fc20d6415c8e22a8e71f84a398e6aa807500c2df8e7125dd357e3eb827f1abd4f1e4a6894b08fe35da87cc7e1068e0af472d52378fc20d0c91b88372171325664a9350a907520c86b4d3999d634e487c54318f9613343ef81570d321aa43558f590fae3e4c732842b08424c543e494310cca4fe48b793c69ccb047c08b87cb1eb23bac9d9926d213a40ec3ea827f2282041c7328ebb193608ac70a531588424c5273ec7d90aaa39f46768f9aa8a3435ca289304a7e719cc9f94e239c461f829dcc231054a3e42a07d27d281d3ad615e8eb4a72f1f2c26685bf272d500e21792eea0bf4a1c2df87cb099a464c738c4212051493e92787ce9abf1f5c15e8ec8a3cb2efc83f834323c9503e6eb8ddf1bca27f47f48a491d323fbca1f89cf13c627e4a1c8a47210e419ca198add1b16292c74a8e8929623fac7458e9715c241c4926906f281e357c738905ea42f485c85c4f15a4da1f2c75c86ab08f6330c2588f151b1a378c85a4c8b9c2a506c6458146a76b33cc9da4cb7a13a363480b5115a55e387488a8f4a9d573aac65b87e69e633cc497a5029a01240a29d2cf3f274a3cea6bdcfbb1ce532de65b8544a22f3dec7c58ced20793eee73a86a305ee42ac6328c6f261946de2498eeb236e42d296bc7cb250e133499383ff08560f7495b84bb1dd646de67e8d0925c5402e3fe8190a107419c8418a7528c65182a0dce151f254d7e355935e9f73099c13282f6a6cb1f84355936499173634875c7d70d5612c2798c6a9085e12c2622cd2109693f663e585d70416424c3e690df1eb23b54936842b0842032c3e4804d2862405a8fecf231e761f8c2f48f410bca47f47ec8edaa623) (q (ReplayFast.packedGroup 6 0x30cc3ea8d471b4642a47728e07198e3dec377858901b204026d1c6a90d321a8c72a87cb085a4e240e086ab0fae17fc8b88c331a8e45243ea92011cea3c6ca53903b05ee368c2c48ec5257613e42758ef50f9240147cd8ee128093b1606c87d50d561f5c76287c923323dec7c58ef10f721f8c0268f3f22053b1606c92a90d521a646a387cb085a1aac3eb94a709fa3e4c61e8ec51b1a476c79887cf1dd6047c8a08dc89d8b1f2c762813d1b9251b46d287cc9b4740ec3e591490faa10b461987d722e2428c8108cc70ac615a46c68eeb0f9a1f3c6d18c81213a3c4c3e483ff0196405a789c7d50fae08b48cc8ca12281368e8a487d50fae0f746d18ef50f9208b47658ca11906484a72ac1c11caa1f3c71882269cab070411386a90d32480472a87cd0abe3c4c67c915d0f953c4e7898e550f9a38c490081c10d561f5c354869927f61e547e287d51cba3f6272ace312402070435486990d4639d4a5390931caa410473c8cc91a8d41063f190410e9e35f43b9913722dd3c4e0e0821a9e3732b49eb87411e360704057815704353f169f081c11f8a4f5c7894fc5a94e4d9c3eb80cb27c21f2c9e5903704fe37a47e287c9193e009c116914727f249b4854903b1af53f169f087cb1bd2529c9b387d727961a8c13f90370d521a6473a80cb038210ac7e290a919ba3bac81d8d4707c24e9c1ee8dc924820bdc6ac92a9064a0c8c81780ad0fc6462479d82291ce6303c907870d07fe387425d91e31fce473c3e78e1503c643b26f4c4cd26e54f2ea5393670fae43346cd8d4d0f92444c9b993caa7c30f0c9f04cb3a012338a9f0d3e107821f8c78d88171d863b9472687d50dde07043a887cd1966055c0658f7f1bd23dc2659d3e11d861f547728ef981964a8c6c353e1a076529c1e087e326ce1f5c40b87cb267619ac9f08ef9250a1c3465992cd0f9132ce65994a726ce1f5c1e087e3102e3be488d8db30e1a4a1478d8157019607046cd814528ba1e4c3bc911323e21f3aa2ec157294e032c0e0945d238e1f3c23885751e6e438a77cd4a726ce1f5c8a487d5102e0f043f1945d1df238743bc87cf20a6013406a8ebf1a4e057474881c12332009c9724e9182ba3a42693cd272331414e3bc87cf294e32cc99d9315102e446c78d87c920a6349c0ab80cb038237248e383ff255642dc2a28ce51a961b9c9ac9098a38f529c7c991f125c213349848194a0a745243ea9053238d3a4662585551d221f328e3c15d1e3632cca5380cb03823e4c8f892e1099a4c240ca51f1a8163dfc0e18192a0a70574829854f1d221f3406581c128161d449549201213247c48e34ebf8e1a452475f903f02ba3a443e691991ef640ba81fd1991a4f3dec6938f8a9d7f3cb49dd87b31f16466278dc3c1294e1f8c78d87cf1d7e40fc40b83c319ce387a76cd49f244e3b6270fce1f23fe3bc43e687af1eea05747484ce7a94e3afc67383c31c3e1aac3eb86a90d3240fc3f18e2b1e361f3c71882171b5636dc109902f22363bbc68387af0f9a39e47ba90530c0a40e4a36815f1b7540e6a5380cb259a04f43e490391f41339ea538ebf0786433281fc6e10dce1f8c7158d4b0dda1f5437794a7207e10b43e5503f8382055c0658f7b274e040408480270f9240fc673858908023bdc2b087cd28da1f5a715d4a707863be2673c7c909e6162467390b69d7f529c942870d0e161bf43eb8ebf02ae4b343e480cb1c563bdc3708db3207e16240e08ce7274e42da715ccb30e1a4a140ab870b0fae4b343e494a71d7e032c77b86fd0fc63b9488d8ef11b6640fc6838589204215b49c48ee50fae1f2c9f0d4a70cd64f84a2e8d469d7f10b43e54f1b9e3610b43e54f1b8fc6529c1e18f1b02ae3afc6a687c89d7f529c88d8ebf1b6532ce656881707860f0465987cf1c624f5ca054cb3a94e1f8c6568cb31e35441628291051c554f8e81283a6a91f41cca4751cd8892111c87d51b9a94e48040f19014993f01349b387d69b671bf46d94f0f9cea1a6435590371a8e1f5c7758d5904fe3c3c64f83dd289e1f24118806f01aa46e2774d4a7096e1eb46658ee8a94f07046ed80af0b961f3c6ed8cad0bae1f7c7188157044936ce3838d4aa5e73a6483d8a55148e3e3c97994389af304ac8764f7f843647641124c4b8fbe1d446254e9183763a428d0d1a11f25449e03791270f9137ee6fd8f7e9bb7055c2eb85cb1bb61f8c1e087cf03823ab264ece5319393e467c88f3a9d931f5c1a38ec89bb7055c6ed51c98f9213ec30a8f849bb7175c6ed81c1239136466c88f3a9eef01a47bb4ddb8bae172c3e7935f0f9a376c3a887de9bb7376c3ef543ba8762dfa6edc0cb1bb61e3c39f92db1af2175c2ee85db0b961f3c9af87cb1b66215ca5381e3040a39448e654a78bae35e440b81c10445376e6ed94a6a39b064c85181c3270647340a34ddb98961f626bcc5cb0f9e175c2ed935f294e4c843e685cb0f9e46d43ec8c4b21324b6c6bc80cb0382064aa53c7cb0bb6175c0e080cb1b66172c3e7935f0f9a529c40b92b31d5a376c0c9819525b636549f18eeb274e3bc29f1cd9503821774065885727c636349d890170f924274013921f235d376e3e681c10bba032c42b85cb0f9e428c0e1915f1f2605140a387d7250a36349f18d891ca2376c1cb8e40a7c712e468d8f591aee19ac39f93a70ee5529e2ed85d70382) (ReplayFast.packedGroup 6 0x50e4523908720ce35bc570924d20e241bc693909d216a3bac9e386730cd6463c3ea8f5928c245e495491211fc62b6c64b8b05269e2ed48369089210a4bb2693c1011926042a8b1d4a707861f82641c1c10fc2320c41b8e5b0196468a641c1c10196485e90b81929ef341547bc4fbb82be3dc2764cfa32171445660d8159202d4b8ea5387e09b47278c4f289dd1f1e51829fbc5d927554c0e98187d6a47f10b46ca842b247d3cf63f0870d21df1f846e090cca8e74a14386871128e61f8415e87d6a67305540f78222a90f07c40569430a14f157c7ea543182ae089a9d1c15704454d8e9b18ee4a26b1f2c66e9134a8973cac3e68f23202217a4a2593a29e1f4e2485a51d18dde1f7a9cfce75273d4d567578eb90966132487d541ba5b6506a6d8ce7d1d5d43de3e5842d2152520c86b8d0f1a7148563e787e11e9612dc7f3921521d93aa675487e0a7473cac6a487cd20224c7a676cced2745318696d87411b0937ee332866b099a4a249675287a50e1f2c72e8665232130b66128c2ca83740ec772530797b6470a629c0af18a5454e377915298a7314c943932098a7314c1e187e098a7314c3ef4e05885a1622629cf1b0fb134a64e280e5138d479e56e8dc2a12b123484a4d2fa94e34ba660ccc10fc14b5e2e992d6a15733cc8554e1d8fc2529c70e4f458fc2529c7a250cd8fc2529c8664f4b8fc2529c7a55425a8c65092707d4a71c1d425668a9094989b01246264c45a94e3112697cd2f23cd449e03691269e63529c7984f65877a3d9269cc7b91a714286a5390a0a7f310ac9fc5075a0ea1f8275aceb50fc132a663b8ca89983529c660502fa05e1f7a691cd231a513f367e687dea45b529c916501da94e4072959c1c1256546de24691b6a77b529c9de4d25a94e349280ad4a720294cc6a5393309b1307046c44c75a94e1eb2a32cdd728c942ae67b9082a30f376c3f0524b9bca492c86d4e49804e06f47249141230d403e01387c908561f2a7b0d2010bca088a78cd389099a3c628b8c7e303d6370496d81c10d561f5c35186a90d3239d478d94a70dde40048b887cb1ec21994728900e9ec31f2c3f187d71a8e4c548048d591dfe12ec3ea8d8d045a3d848558f9120760b8c152944f18ea314c7024f919f220bda807d0a91a1e435a6e0cdc1271249040e0900f1df2088a807c6a90d32403c3e68e551c99403e90086a90d32529c0f0909303d647743e58d47262a403c8544e558f961d5c98a93b29b8349040e0821b1df33b0c7728ef90fa9490692087d50ce61f2a920c0cb0d521a6481d9241262e351c6ac86ab0fae1a8c73a827f05ee02b49c48dc103823c6ca538e55260e363424b813d068e3874a0d90931f8a1f32a0dd4a70d561f5c09e83471c3a0d147c987cb28361f3c3bc8223294e38747f387e31e76449c0ca8c431bf64b9aa0dc223294e38747f386ab0fae3e4c3548699022e0474a0d8c611bf74c7c95491011bf531867f3877925c23b6c0c9819518e6021c630808921ee36c2983cdc11caa1a6481d9241262e1f2c98a938903821aa478d94a7204212ec80491cf0f9e3f1c10793070fc64b8476d935503254c1e35186a920121f3c34c87cb262a49049c494a7260e47443e68f0f2861395672a86992076490498b87cb262a4c3c9c481c10d523c6ca5390a720423cc425d9009239e1f3ca4393391f8e083c87790ed25c24c1c3f15487a90e3cf480f920103c64fda853c6ab0fae09fc6c683ff0f9208b401390a71ce5395635486992076490498b8d471ab21f2c98a930f271237040e08f1b294e036472a8da3206e4b8c79884450f9a363488a87c91d9214e47dd8e750d561f5c13f822d19423b2c64191629f7748040f090e899071aac6418c871efa3eec0c651638f9a4f9c77a91629d9339d435587d70d4609fc1168ca10f9a0bdc920938903823c6ca5394551d924f9c70e8fe72126088c80086071dea349c8fe8ea10fc6449c857931f26ad4456a5386ab0fae1f2c34c93151e363cc46c690370f9a1aa497180d904fe37040e08e7507fe42c4984910b068e45640ca8f93068a057c91693e7222a088c2aa8dfb9dea37ea6d1c0d90d321f2c98a9241271207043548f1b294e3bac6d183dd07920f84080810b23b612ec19283230f9e473c64592112556359c6a493e71f4e30f461f8e9f21a548463548699294e446c90887e30f9a4c1c0f591d09b47036435587d704fe1f24116802b1ce60134853c7c90d56429a72ac0d90d321f2c98a86a91a8e40ec92093890d561f5c13f94a72042331c6c68eeb07921f24116802b1ce6429e7dd90a69b83370472a8ec30fa9395672a87cb085a37049c486990d524ecc3e690a91b46070478d8de3085a1aa4a53822326be424c6868e0e9bc73be47724dc19b4639543e5842d016202b49c481c10d521a6478d94a720764c5c9878d470faa37042c48cc70ac615a48108eeb0f9a1f3c6c6901f183e181c2aa80cb1bc537063518e750d561f5c13f82f70f9610b40e086a90d323c6ca5380d91b8238c41118c1f0c0e3e4c2aa9101023e047473287cd1e163a14a368c51045642b26e0c57901b21a8c73a86ab0fae09fc17b86a90d32351c6ac94a70f9e383c8048779097643a43f18d8d0a72462479d8f93027a08a48938115068a37042818e0a9b47070490082231caa1f2c216938903821aa434c94a72292))) (q (q (ReplayFast.packedGroup 6 0x3c8c1e087df22924b2c77c87d51f8a40948e5932722261e846e051139b1a13349eb94a7222612c43eb93150e163112993d1490faa1f7c0e0815727ae4b746e0932718ee0c8c98f8fdb02114c9e7d1813d02924c9c08f8e150f9245041ab9294a49f05742aa80cb0382493c73a86ab235245243ea91010fae09fc79690b128da49043e6546d8fae51b490393e6a48345243ea87df2352493c0ae8fc51df2366c1e19240a353493c35587d70d520704a5385551e5a057426693d71b1a01343e4842b097646dca0ac04d0f9210ac4028d8d019613349eb83df213a4e9c3ea8d2702024d8c1929193282a1f3a927d4a701963cb40ae924f235243343eb9285222604f2927d24f0f9e0704a53855501963cb40ae84cd27ae3f3478a84b1096e3634a50914d027a405c3e48c75068e0e5c84e80271a421f5c9f88eeb0faa4ac43e64f15838215540658f2d02ba3654728842b1b1e0e5c8a487c91c2e1f540138d26a49f0704a53855501963cb40ae84cd27ae33d49278f151ca210bc215839722921f2409e87d5189a009c98c93629e2b3cb40ae84cd27ae529c2588d8d294204f480b87c9068e009c3eb8f150fa9493ea5380cb1e5a05748d490cd0fae4a14889813c9f9b13349eb94a7085a4d6c6c694a1202e1f2470887dea42750c49f087d8990707047564dad8382394472e8dad1f76520c3e64ec98fb23b24641921302ae0704a5387e125b232b47bf938906ae4b6c3ef80cb1f9a1f54954924f0f9a0f0c3e592b31d5a4f4c3f1902f0ea21b9c6c38dff275e403c013866b21b21f247ac94a11a3612e46888d132035493ea5387e11d920d5c641921302ae032c0e0815f03c2407c6ba8391249e171c7674fcd9d924b6c3ef86ed261e3b92764d4a70fc21f2c1e187df1906484c0ab80cb0382529c959901f1d5a4f4c3e687e30ea245b43ea92a91d9215dc2c08fcd213638ca764d3d3019607043f08fff032632640e280f51d9138ce3358e32a427484c0f081e30f9a1f8c6d492db189536a6a5387e10f96484c0f087cd0786078c3f180cb0fbe1bbc8178da90b0207049c987d7195a33fc3e687e30ea24f4c0c98c992512428c0e2850922be3e746f58f591cea346468d8721239a12e2909cc83294e1f841e192b29907032c64187df0fb2529c3f092d9195a21544b281c117b60d5ca1792db02ae174c50385bf14ea2fac8df9213068e0cf41c883850fae2c3483091f7282243046938ed11f52294ca3487d5201e362aa34d1490f953ea66ba8fa90faa323464794691c193b463e68d751da21f52860d4a70fc216fc64187d9242641843ef81c125b6055ca0890c120763b9c608541199061f7c3ec81c125b6055ca0891a318231f5487a92a3020143060ab85d32426529c3f08fa324c216fc0b38c83070a0d5c70a90c118224b640e092691846472c61a93d30fb241841ca8391067a0d6496d8c1d183632043e6911b0fc63ebc3ea91490f953ebe95491891f5d446e6ad87df223651a481787d51ef61b9c95494671a96037c071827d23124dfc89182f6990332043ea91490f95307660882ed05e630746278c6918e63ceca338faf1a8a1f8c7bd8c67205e3ac2830c3470fae0e141ca8391250a1f7c1ac835725b6155483086ef270a45fc81d82f705da31fc7d1820f239531fe3ef8ef50aaa070463f917718961f8c0f19422a2ef1f340af81e122ee31a476d5213a94e1f841e194a70b7e174c3f08c8325b20d643ef81c106ae055c70b87d9028a047c9098ca923624b6c9f98dbb0f9a3d9c3a8946927aa17a43eb87d52076468c15e827f0f960bdc61d8e690cd64cd26ddc1c102be35d47d48f2b0faa323ca348dba9ecf529c3f08c8306ae055c2e98145023e47dc0e08e171a4e04f496c8cad10aa25943ef942f25b6281c2df8a7517d646fc3e6902f28d24f547bd87d52076468c084900f1ece326c586912b04d637f29f9d4a70b7e174c50387e119064b64a1783590fbe0704656885506ae055c70b87d9027a051408f92131952349c8fb91b112ca4b6c53a8beb237e070c0e581951d6a365400987d7161a1f249f987cd1ece468c9ea53f38fbe35d49f987d49ecf2f6c3ef87cd14a6362a8d8c7e10fc60dbc8d88e691ece35140b4819518ba078c76d52138fbe1f841ab92db0aaa3bd49e1921318961f8c1b78eb50fae38d40f19418a4273bd40e087cd02be484a641cc830fb13266792819321464342641c1c11906529c2e781570ba61f7c64c80cb22b648ec3e68d952346369c9d38ea49b4f064c0b48fff0fc2369c3f1836f077a388c79d923721f2485c85f87d7250a413c31b90e6a34719c43e54c9999323ffc3f08c8f1f46468a64cceef0fbe326437790d70ce21f2a8d1c0cb2346505264ccfff0fc2032c0848c991f46385c8d1d1a3246d320e3ec94a70b9e32b44b28a4310aa055c2e98a070b7e29d45f587e1237e1f7c5ed81c11ffe320c9428343068e0cf47d187d7161a458c3e58e5101963c940c9818d0f9a294c0b490a323ee362c2aa86ef27a239f47cd922f28920f743e48e712966116c6d44e718fc21f8c1b78ea3209e39c2a24c7cd19ba1f2c3f090b51dd619ac22484470886392c8cf8f8d19da1f9c84790d10e4e1f8c7778e2303c60dbca244d8b9b16292c74a8e89127a1f2c7ca8dd71bbe492c4fe8fe914923a647f78d7120ae3a2c6b489dd28c6) (ReplayFast.packedGroup 6 0x19943ea92a9189a12c425d902123264bd48db87cf213a040469383251c2e0cf46ba9476989b032c6ca842b0842403c6c781950f9231346938d911c2e1f3a65cc7d92526055c0e08cb901964a8c0808f7b1dc94a8e9518ec30fa932e662992931cba1f2c0e092db1ca242d484e90a90fb2055c93087df0196361c65c90b321ad32be6298e5d0f964b6c72890b52152498492d80cb197332e46c68caf213a1f649d38101202e3cb476a854307ea3e2c81e8cd519d94a4e94985550fb148be73a8e190f2a3c9a914cc53031a04f46ca9228a6531d8c3ef5293a4c24a4c72e8606a52717fc9498f7b26524b6c7788eef0382480491787cb078650c43ec92cb190a3ad479387d705c238d43dc9350990b4a4c7bd932925b60f0c7788eef06b232140e09201222240443e691811e8205840b187e31a923cec6469196a6534ca40e087df0c0248bc0ab92610f96394406581931e821f8c1df87d91dee39d47e190051cd53bde6298eff0faa12c495a8ef71abe1f22994c3c30fbe1f6499487d7245e39b615e8e6d0f964b2c96c9392a6534984949922f07864ca292bc11724ae323c70a532982ae4ca407f92b4a653314c3e5935b25024b64994522f83821f2c3ef92931ef61f642aa83470fae38d41e1833d068649842668607240248bc1ec90610bca177c3e691851b2a10b47289159070a418a8c2cc531d7211ec6bb506198a648bc1ec92930fb2155493084cd0c0e48043ef93770faa0d1c3eb833d20c245047288eb91dd635dc224847f230a1f32917cc5325263dec3ec855524c213343039201068e1f5c71a8ceb0fbe4ddc3ea9285245e445c19e94030f9e45048308e511ffe3ae466991bd21f643dc25893171c9541863e790610fb1500e62984cd24c2178c75790fb1d72500c72892db26c54a4e94987dea6531aac73552939e0e0f0c72e926103824a4c3e593290f9203543ec855521be525c9cb932d240243f43f187cf239650c43ea8d5f208a388c7be90611f464e9464a5045a1224b2a7bec3c31e4e42e417092db1c4a524a994ce5d26514a4e3e681c11e0e0f0c72e815724c21f2c99487c901aa4a4c6ca842d085e3df46c79159208a065496d8665205a057ca4987d50f9e3bbc3ec8d5f20be155495e92b524023d04942838528454a4e6298e5d03824ca43e480d50f961f3478383c32526498477f87d50fb2357c2aa92bd1d7248046699431015a02c471a93ab07c60f6492984b10d4e4f447e18ee529264d8c9438d38a7a31aac93092bd0aaa38d46758cd3240203540e083c3250a0d0c9e88e7d19da46f475784791c961f3c8c292a502be41847d18e71032d494e0ab83f7256a33b49e853ab98a649843ea8d5f1d721f643e581571dd642d46bb91b71a12330c335928708fe12c49d587cf230a363495a8147023a04447d1917f24a54ca662987cb02ae49842158dc926523bac332866b25ea032ca50529398a61f6481d92930fae397461787df0dde435c7778ee5283649843e687cb1efa3bfc75c90a90faa343c92d8cc3054a3eec3a491911a8e1f3c6b091829f77314c2038d8d0f963df485a83e3215232bc9308eb9256e1f242aa860702ae3eec84f87cf250a17846d85293a076397461787d90fbe1bbca0d92610aaa181c90087cd02ae0d1c1e182bd074e07048889431290a1f2c3e48f7d01964674949933e9efb07047284c2fa076397493087d921be480480885e90fc60efc3ef81c10dde50c486b82e31c493c1e37787d8a9274dac7784d238e9a409c69152618b7e3b243e74dfb8f9e0dcc08f820f21d940b63e586730fbd41a66298964a0af50a482b8a4b1d2a41947448e9729623fa460a8a491d32510483451838f9a07840dd937b02be460a6c8cd27021630fc7d14f91a07642ea636c58f0b16390a86cc44921b1357e3eb83471abd41a63eb8b0d224241a4a199067210e291ca1c91bf13f138062228e00a76f48049db4fdf83763c943fe8fdea087410c86b903b0ce631b47c84cad8f9e32b4a539289259d32961e0936ca253078c1df8222a1231f2c78dc7d90e8232b435594a7234a1f2406881c10e7a1cfc96d870b1e36055c0c9923f21464ef425b84b11b1a4ad40a38c5f2402070c3e7900919ba1f348489093068644a262fc1570382317a724c7e3255239240d18ca505c20b8c6c84f1b9e361aac3a0873f25b6529c3e591a5205a3c6c6fd92610f9e1aaca5381c1292648fc80490a9216a343c0ab8f06a4c33c6c35581c1294e06346c28d950f9a4ef425890b51b1a42740ab93a7202e520c86f4dfb9e361aaca5391a50f92070481d86730faa009c6fd87cf031a36146ca87cd277a12c46c6815724c2405c61781472932525c08f87e322820f047be8ebb1d6e521c0588c88a6173fa46f88a07261627e2a37cdc128dd32ce65987cea00b4b2c3e551fb9e1e47ec77552cba5961aac73a81570fbe45249f087d503823704942870d200a1f24065842b0d561f5c35484cd27ae529c09e8ef7097646dc1ee9414a5971334a5393d725961f3492793bb0fbe4c9c3e791130962363425b91490faa055c791815f01963be496e866b0cca43348e790251db5444e6ca842d1e194c9e266924f27761f7c0ab932708561f2477c8d4d0cca31d43c09314a64f4f5ca5384b1096e36342d58c7501964b72965d4a70196493c9dd85df0f9e1334a4b87e302ae)) (q (ReplayFast.packedGroup 6 0x529ca4d53eb8fc20f0c0e093eaa7ef11c423d915ca93705746d1904d25b6070411291c524021f2c0f087e30f9a0f0c3ef949b0e821cfc3a88f591f92032c7ea4da383824faa834d0691b45314e62993f6a6ab314c9aa4fd798a63f5a984cc5326113cc66298f309beb314c6fa52f3a0d24bca6edcc531bb53ba66298ee899eb314c67a540fa0d2503a65fcc53197d383e6298e0ea053314c8145425a0d2509299ed0692679518683494609bbb41a46ee4ddfa0d2377a9decc532779496e629925aa5df314c977535b98a64d6a9b0cc5326c14bd662992f4a3c7314c8f152cf98a64b3a95ccc532571476e62991daa3df314c8f7519f98a6467a8d3cc53234d48f6834923c9ba341a46e84ec798a63b1a75ccc531d7130b662984b6a92f314c259548998a612ea6b9cc530969327662984b0a7cb314c25c53b58f963d6477553498fc6310c9198d49217e048c9a4518798a6461c3f08cf72769489e8348a730f9e490c6e68ddf21b6273c4f189ff2616292474c8fef287e50a45258e951d1252c43f1922727c93d0685493291f91391662991870fc240dc22692ce9a170f6c1f2908f1a163912909d3b30f994c0e73a86a30d424c0a791cd8d080e051aa4cc51d230939f662992b909624b5e76487cea5970d1c9665387a526088a826c7d927c21f7aa52c7df294a41349c387e0a09b413496d92cb0fb14136a52904d270e1f82826d4a5209a4e1c96b504d98a6413473e86730faa5264a5281c124c213343ec85550c0e3c8c0ab9213286202b4058866b0cca19c481d8e510196064c0c693091e821f243f190eb1e7e051c64e82f7188635cc3e7914129114b5e629904d1cfa19cc3ea94a50382498426687d90aaa181c791815724261bbc33586650ce240ec3868f3d25ae3e6c3b1873d0f92525c3f180cb1ca243ac0c9818d277a30b403787d7208639d46b984b11e9632b490a8fe723360c9492b54978fb21c3473e866b0cca41342aa94a5099a4984a4b8e09257a4822909cf23038208641e183c10fbe1f843f192131e824b6c0658192a167314c85990a89cfb055c73e52bd9fbe1f3273ec7df209a39f437787d89cfb032c62990d71dde3b9496d94a5038241342668e7d24c21f6495e8f23270e1f840c6923f03263c6c39f8c251e821f5c3f1912707823ceca189351290a46843e490a929061f3c6a68d0f0f9a45c49674e7d8ba6133479686071dca4b6ca5281c10fb239f40c98f4128e61f8a73ec5d3099a3cb430394a5209a39f47ba8ceb25ee4e1c3f052f798a613347728f1b0fae174c796860725b6413495b92f70f921f540138dad27f21f3c85a85e307c60f6428e8eaaa09b529482687d925964e1c3f0504d98a641349308157294a032c3ef81c1099a36248c990b5215242749d390171cc2435a8c9cc5303824b6c91d8d890196498426686730cd61f548c993111b1a37ec80b87e1004e4c243e4519398a6032c0e092db032619cc3ea92a9187e1d8c33586652146362493084cd1dd642740808d27202e0c948a08d8d1ca612c425d91931a2a473c3e78e1527e24b8487691951f9141369308157294a032c3ef81c1099a3cb430393870fb23c8c3f0870d25961cf4826907525b63a0c6c48193214630947a087e3078250c472386730cca4ca43ea8e490f9a4d147ac8f551b01392662980cb03824fc472487cf0f920ffc8c94e47a94a1f649c387e12596362406581c102ae133485a90a9274e391c65754a5a5261f84a5292cb0fb1529694987e10e821f7a913d069161e1f5c913924d160a41b46e9949f1b9a377c4e789e313f250e4523908720ce50cc8f394a51db2453c7bc9460a1d7314c6c6804d21d54e86629842d1cea4e848d290171c221f22736c1011c221f7a9f1d3e31cd54a4e6299293270e49843e583c30fb239b49ad92811f864b649658e6a9cdb1f7c3ec83c325264e1c0ab90a51cda1f5a949c7df0382397462983470fae0cf41a1929319724e1c76a902d02ae49841e18c1f1b1a04e409784b125524f9c67e86971f4e1f349889323219e512c97490d2983f314c9308157252632e49c38ed5205a0d1c3eb83c3183e4d742588cfd262234243e493bf0196405a60fc7d9067a0d0c76a93872526055c09d8c1f25524f9c9d4944a9a13314c65c9293270e3b54816926102ae0d1c3eb935d096233f43ec833d0686009c06690171d024f9c60f8fa72646512a9aed37526ba101c3e48027202d40b621687ca9dab1f5465c87df0ce61f2a9c3d3871daa17fc90092930196070465c81570f9640b43ea8dfb1a1236546808d890856403c6c7819523764d8c7788f410fae417c77787e31c6a0f0c3e7836f283137ee0658d8d29421f240139017080e357a684cc53252607040ab80cb197240b43ea92a90f963b54300920124c212c425d8d0919fa427408083250fbe199480491cf0786512c6fd9430a70f4a4c06581c11972055c9308f7b274e040481687d5201e009c3e494a11cba34266298eeb1a124bd467e84b09dab3b543ef531198a64c4276aced50fb131360c990b92532428c0e290d49dab397476a4ccb9996330c8af4ed5a526032c0e08cb902ae3b546268d8d2942405c3e48027205a1f52626ced52526032c0e08cb902ae4984626901718a642743e5902d0cd619943ea900f270d31366298ed52526032c0e08cb902ae49843e5902d0cd6) (ReplayFast.packedGroup 6 0x3272877c7df0f9610b40ab83c30f9e43bc9c987d7230a4bbc2038cb6a1df1f3c3ef842d078643bc3358e0f1ac64b3a877cf0f274e43ba85dd3a7217547ae3e5842d0fbe47ac7e292d925260f0c96b937b0fb24d849c48c331dfe1f540e0936921de36d4812866b27c64a141a387d70d56407475c92cf1dd234848e787cf258a35e47e35369a6c24e2496b87cb085a4b641e193930fae3ae43ec937b0fbe30cc8f58fc52526055c9b487cd205e1f8c6f587cf2932368a9b4c7df26be1f3c9b4926d8cd640229b0d29307864c827e2c7df057a1f5c96b87cb085a3f149c49361273e1f2406a926d02ae07049d0526d9f8a0b849c487df24da1f3415e83c325ae4dec8f5902f0fc630543e781e306de3894a494c158fae1f2c21687cd0fbe368c28e91849f8b4a4c1e19320a4db1f643e587df03760af43eb83c325ae10b49368157019637a49cf93a0a4db49b40f087cf26f61f7c7e287e3267610b473a929307864b5c9b4866b26e64b3a936d29307864aca7e2d293078607ac9595105a20a1f8a9e5ce4b1cf94b5e2e192d6a3d73c1c3ef5265843e208c10d4d4d98a6281a877c7df0e823b92826d04d0f95400e21590031fcd4d9e6908c2ca09b1f643f094a5209a4dcc9b387de9fcf36542168194a6cf4b8c9b387d70fc252948268fe70f9e3cf40ab87e103824b8c11190ef1c6235343e480cb1f264c249324fe78fc23f9c3ec81c1019647ac3e594a518be41340ab920103d637a49e587df0f9a396c3548fc524da1f52838d071182a4e6c56f51eb8fc21f8c8f586a90ef238743ec8fe725c6055c3e594a518be41346a68d9b240237a43e491dd23b53cf63ef81570fc2413479e87d8a86b50d43e551159b2a04d40ca4fa79abe1f527b9c34724b9393621694a508561f2406a815d1b2a06347bf8e4d102e088a726c42d1b2a10ac3e480d5031a4b6c3ef815d1c9a115c87a8ee51e0e040401387d522921f62726c42d294a05746ca842b0f9203540c68f7f041a480472692db1fce1f7c93c8cf722be3f2486987e31dde07bc7b987d923771f8c2168d9508561f2406a94a5031a363c96d8f7f032a2134210842f22921f5401392a9020236448dd8d271f4e03cc3eb836b1e0244549a481449ee7365421587c901aa49e4900851721a539363ef842f0842351c33287571b123932780c5c7080e40a278ec7cb216a3c7468793149a53271c4e28d291e013c7e3358f1e996b1f2c2678cb49c0b163c2c890149b47157c6d18e04a7f71f2c2178f5927f64c5293ac7cb276a19ac85a53fb8cca4c1272dcd9524f2523a7c1c69908f6525aa47c421085e45726f8c5150b3d469e8d38fd70d5240226f3cfeb1bce37c4524907920ee50e4523907b291d476e6c691daa29f3a1c8a787e2a0374c347cf4c179abe1f227dbc7e10e163eda6a5c52d0a62352a689d2db26f63dc2658c4010fad4d8673a82bd26c21f5a6f5c36f077a37aa835cd6d20d551661de94589bef463ca3050f386d63c9a7fac3ff0b8e476a868cfd50326067c8684fe78fc21a647f3506b95fe51148358b8327da41fc82c8ff521e63a1c6fb4fe78f023d1270cce191fce1f829bdc7cb1b471f7c3a087e10786368c90081c1294a4e8a6d1cda326f652940e081570445368e3ef874107861f829c8c7e125b64e446b187d7080e32729bdd37b0b02368c3ef87410e92161c2be92db1962344c3ef8c170f9e078c80d8f830f6e1f8a60bc7e10fbe305c6168eb91cf639d43eb81cf068e396a60bc47b08e2402460b874f0fc532c69bd85811b461f7c3a087490e8e161c2be92db19621f3c9fd81eb0fc6344c73d92751ee6402469a92a49a271f8470c8d13193a101c1e18ea90fad344e3f083c31ac534363e78e7b1a1a4022912c7cf08f648929fdc7cf0f9a3f247ac844d27f6344c9674cb1a6f616046d187df0e92161c2be81e303c21f8c3e68fc91962111c7ac844d1a324bd41fa83fb211e1f6292dcd0d24b5471696787ce9c6f3d647a04da39b461f5c71b86ab26f61f2c8e283c325b639d46f585870b023ae468a884b1a06358c2be87df1cda4804682938322ba0dbc65f4d05a4023ae40f581e10fc61f3c9778d0523d939b63e583c3294a4aca71bd1c5078607049bd85811b461f5c9b087c901aa1f2ca5285871c6e055c9d18e6d1ef64c5a71bd37b0b02368c3eb93610f92161c64e8d8d1c6e4a146c94e379b461f5c9bd85810b0e1f2ca528eb90fb238dc99491d10fbe1d2466193a29c6f1f6471b91d121ad38de71b8da30fae1f2ca5287d9284240f431893a31b461f5c3ec94211c6a161c9bd85811d7215f49aa81e31d1a49643e75355a4023ae43f18d1b0e464d546bb87dea6ab480464e83fd0f960f6422d935523a63d0271bc7d902ba21648009317a40247143e594a50b0e4dec2c08da30fae3ae42be87df0e92330c98b9329259e1f3c8948d1b1f8d330e3ef90a921ae330c71b8d0f259e4c746a351c58fc21d043ef4da39b461f843a087de9b470f0c06583470b024dec2c38fc32056055c09e526d8f96391493653eba5b615f4805cfd52146402a796c15d1e5a4fac6d1904d038247143f1822524024b6c3ef874129364d7c29b80cb1faa4cc2a4dd3eb10b6368c8268f2d02ba1f7c39f873d078607048e287e3044a1f2c90094a70f9a46d4a4d87cf0ef24abc99b8d3b1f31526e79693eb10b6)))) (q (q (q (ReplayFast.packedGroup 6 0x400c6164c758d321ddc3ef8c75209a529c3ec86fd0e0e4a4c0dd8cf319ee11ec98391e919c6517ca21d3890f96400c9675307a09a4a4c9008c5e9e1b4a4c0f082229e7b055c79e4ee386ce0b3c0f58ee307761c949e74f3d83763cf43ec92931e1a4c1c9af9387194a48043e787e30f0e3c345ed91c317d61f3c23d8cf719f6392ca53870b18ea510c80a4f3d8fb23cf47a28d20a60f0f0c1e08be9260d4d9697187e121264d92786cf0d03c21f3c786847b1982393c93585c720524f94a4b92a784123dcc3e5842b0f914f9667b8cfb1c964f949c4949799824a4c1e1815724c940a61a384010f92055c92e526b8f9e330423d8e4f19ee33ec7258cf324d640a4a4b884d0f9549ae20384010f92055c7b95443a7d6510c9354cc18fc2330438587d899833c349578cc1254e1f3a786cf0d0f9535ce3a0904c9e1b4b5c7864f0188f63c02786d4a525661f64a5283c31a41393e96b8e4f252606ec1e18f0d0fc607ac9d14f0d9c9e4a4c1e181bb1e1a35cc0f593a29e1b24f43e58e4f25260f0c78687d903762a8c52192fb161a448467b8cfb1c9642ac6e68ddf19e6453c6b089dd23164dcc0ab80cb1bca273c73e87df214a50a44f18d8d08024d746c98a4b13fe1f243ea8ae716fe406c8b68c5514aa4a6c6fb8de69ae7393c94983c31e1a33dc67d8e4b1ae61f2420093731cf935ce49e87cb1c9e4a4c1e18f0d1ae61f640dd8aa314863fac97d8b0d224233dc67d8e4b215637346ef8cf3229e358406a901b18aa4a6c8c78ddd24c21f7c90e8d7f13fe4e24a148fe91cfa3bfc5258a491b1a1f545749079247241dc74b8dd51ba63e343c392cf1d9229cc74494b115be2bcc582906d25e627d42d08d9316fe37cc5c1907d20b62c045778adb287e3fbc74c8a55284e1d443908e431a2e432a6c9ccf719f6392c67986371c7219c436052f3a5262a8c8558dcd1bbe358494d918f1bba35fca148a4b24c227fc7f48a4920f23a24a588adf15e62c148368feb20ee3a5c6ea8dd301aa06ec67d8cf3229e4bcc7f7943f02ae364c0138adb067a0d0c5778f2b1602043482d832320fa3fe49f68d13170644f45bf4f8d8f9e07849d150cba24242ac6e68ddf1bba35fca148a4b1fd641e483b8e971baa374c67b8cfb1c9639f41fe8cf3233e453c23d8787259e432c76486b714e63a24a588adf15e62c148368df3170641f482d8b0115de2b6ca1f8fef1d324bcc52a89f5284e17b43a88f8d19d2168c8e6859ea43b393c94983c32641406e0dd901a9e1b393c9498d611e1a1f3c90e83c3037636548ac8fa31b1e0e147da87e326da0d940998ee31f3d363e72887ca9f6b032c7278d6107860d647da929b1c9e4a4c5518cf719f6392c7868a7314863fac97d90ab1b9a377c0dd8d951b1e1f3c90e833d1a52436ca148a4b1d163a5c884819f14aa3a5474494b120e2066c90091ef161a4484679914f0f9624f421592250f9227747408027284a50ec3ea4fb5a52606ec9d14ee38fc607ac77151ef909a1f2a786cd951e19487690e884d0f9548766b9921d08f633dc67d8e4b094647ba90ece4f1ae60f0c0ab921ca44b400c8519224a43b33cc67b8cfb20523b2423d9293037636546c787d91c964e1c9b692010fc61e1c3e58e512006428c0bb819b21ca48940a292a91c161f5430587092439393e79e8f450fb2348669087cf26be34843e781e10376393c3e7815f1c323ed40948f2525b64132727d2e31f6d34863f0878125c634827a2c7e1209a1d043ef4f3da94a1f2aa21c7c91b2a1004a4b4d219f6e1f626b9cd7308f61f3c67b8d21080e33ec72587d928863cf496d8f451c9e4a4c0af945f203e06ec96c9389222a3272727ccf719f6392c6b984070916124473e4f3d8e221f3c0f084071e964a4c3e58f3d0916124473e4f3d837e08849c4923f19394d0e9719364a4c327948c594609ae7101c67b8cfb1c9635cc93092930382525c3f093431e7a1f7c6ca87811c9e367a6b9c40719ee33ec72594430f963c043e7945f27123b246b94f01880e33dc67d8e4b19e63c042e3936aa5f733dc67d8e4b140e101c97d85d91a3e4d6c3e54d1f940e4bec68f87cf037e33dc67d945b18a64e24a219244a8b710b43e54d1f8bb2101c67b8cfb1c9611eca4b842d0f954dae4269496a8870f041e187e325c6510a97dca07080e33dc67d8e4b25f64dac73e8d951e194dae50392fb271207049f892db1efe4a4c8264f7f82ae3dfa8ecd389294a37a48ec940aa5f7101c67b8cfb1c9633cc3e7847b1e02171ca4b884d0f95489698a81e1244a4b8c0dd87cf0b8e39443ef92db085e40545f5908325f64dac68f52fb885a52945518a431fd6078453981bb2006067c52a90651d2e281c6e68ddf0336271486d942914963a5474494b120e2394496d92fb15d235846ca842b0f9203547cf87d524722b7c579906f139e10bc1ac945b17b61f3c0f58421229e2dfc6af9121160a24f48c7946113ca27fc9858a491d323fbca1f8adb15de2c046fc81571ee62c3482d907d17064fb48e150efa712133410d4fc583823f128f5ccdd25dd3f1611194a50f95484e9bd8a42a1b31f347c690d90fcd38be900842d258a07847179212a5af4dec82692d726f60f0c94992d90fbe3f148f581572642317c0e09373019648043e5842d186643bc718901f258a4e4c72f8dff1c5e1f5c0e586971e46) (ReplayFast.packedGroup 6 0x1a5ca1a942f127a2dfc67c89dd23163c340d48d750f9e29cc52a949f1f8a281ca074fe7819638bc0e087cb0fb210ac7f387c921464f0466e929303821f2c9d1920119ee4c54a4786651e2e409a67bc157252607043e58cdd274648043ec8cf7260e1f3481787e322524ce43e790471de2115c77791bb21a538be0658157252607043e5923f19ba086c9c493a326ba39d434b86a70d5639ac19e83431c5e48ec0c98d91213a1f2c9c491af1dd64c3c7ac87d51aea1f32717c6a70d2e1f2c7178c331fee1f3a9aec1572526070410d938902ae39f4203935c99bb055c94981c10f96086c9c492db247e33743e68f0d0f9e3f146eb87d7019642449ae92b8a1234a4c0ab81c104364e2466e87cd1e1a1f3c7e28dd70fae424496d80cb27de4c1c3e58d031f860d0c79593e7021604243ea909d1ef619cca284dd7a5b64a4c0ab821b27124e4c1a394a70e821e74065922899bb055c94981c10f964b6c91f821b27124e8c66e8dd70fae4e4c15e8347294e1d0439f879d074e4b3c8114dd782ae4a4c0e087cb25b648fc10d9389274648046eb912903d61f3c7e280cb26ba47ac95c85c30d2e340c7ea8e36a6bb1f2c6c690a526ba405c3ea909d1df9375e62692db2526055c0e0821b271242449c98beb13ba24f43e58f951bae377c6f2923f274648045bf8bdb0fb21f8c8e1916d0faa2ba490980cb25523f540c99223187e3e8c7e190a51cf9484e3a8893d0f963e546eb8ddf19ba484c900815719f21d247fb90830f9e29d48c78f0d237e38bc6ee906914a638b44fe8cfb1a9a415a7fbc5c320123ae2626d2932566070462681570f9619c47fb87cf03c63c346dc87e29fef3f1462680cb0f9619c40ab8ff71dca411c6c49303196d31360ab8ff70fb23dec37687d50f9619c406593a70202403c85a4f0d837e3c3272dccf70f961f3472d8cdc996f39f465b90b49a9f1f8439f904c98df31bc6a75073a0e652c294ccfd50f9e4a64626936790a643929e5d1cd279540de6168eb91cea1f5c1a393e2a5c71f2c97187e121524ecc81b93671e9533e69498aa29e031f2c91f8efea7230a94a274f758e323dd27e2d1a70fb1361e8d387d8a17742ec85a53c18dda4f046c351a782ae1f2ca5291a70fc20f0c7e281c121de48049c8936d0f9a3c0467c8cf119ee3374801915c9e031f2c0ab87e1078607048778f010fae4e4c96d9149273e1f5423d8d5f19413c0678092eea7231f2c0ab91a70fc20f0c0e090ef0fc64e4499d939f260e3c0423d87cd248e1d443e4926f1f4d4e7e3e581570fc20f0c0e090ef0b8e4c54977939f0fae4e4c1a391490faa357c7fd87c929123fd46bb866b21ea3722977c5c7262a4bba9c8c7cb02ae1f841e18fc5038243bc2e392db272639443eb9391080e4bbc92d86652151469e3e594a502ae171c8d387e30ef234943e483ff08563e0c9f08fc5038251bc877873f1fea496c33290a8a7c30ffc3f187790e1a055c2e393e10786205c96d873d1f6e3cb43eb8e091c7e151406c84f509e245cc9558f031f16509c6b387d51cb24f12692c7e30e1a4b5c0ab80d51a4a4f8440b8f2d1c12070496d93eb044a064c90081c728f134963f187790b8e3f140e0920128de4b6c39e873f27d634940c9546f8e1a51ba8d3c7cb294a055c1e0936d1f8a07043e681f321de469c3e480d51906365472d92792371320e0ab87cb294a0f049b687cd038243bc8d387c901aa3f140f98c830e1a171c87593bd0fae43a496d904d1abe4a82874c7cb02ae070487787cd19ba171c85390e9068e413483a8e451e8143a60ab85c7029214ac86a90e91c32402483a939f074d469e3e585c7085633748d34d25838e337e66f8d251965400e85181c120061f2a977c40725dd328692387c8a60f4b5c9834d739ae61f82739ce7319423242983c1bb260d39763f086990eee3d2a879c33b21e54c1e98383c30f9639740658cf319ee1f84971904d0d324b6c7928fd525121f3c80a92cf24024e24a054e5da94a1f2a983d30702ae397479e526399e633dc23d92cf1d8e498a79ec1bb1e7a1f5c6798cf72726529c34c87cb294a394480f91c49cbb4e2472e9264a60f1f6496d9307209a0d5c3e587df209a4a4c3498f3d0fae33cc67d84cf227a19c406592b302ae07ac0f087e30f9e38e43c38c750d8247a475a863d0b8e1f547298d74a60f4c1c3f187cb294a055c9b653078f964b6c826929303763dfc9838d151e7a1f5ca2f8eb51c324b6c826929303764e24a21815726be3d849ff80cb2596171c87093530a765222965c0cb0fbe4b6c826938903760d5c79e92cb1ca63cac9f3810b0faa478498790b4a7ff517c3ef92db209a4a4c6798f3d06ae35841ac87d71d6a4c1c15e8d152712510c0ab936d03764e1c7b08d111c3233dc9ff92251f223bfc3ea827f1abe0bdc3e483dd1dd63f0492380cb0fb2394c77a902f1e8e3cac3928eb102c605846a28d492282319484652478b8e3f5aa21c7cf03c2317a983d2db209a4a4c98387cf03c2317a983d2db209a4a4c9b98f3d0fae517c75a8e1925b641341a387cb23d2171c9658e7d1b1a3662965d2db209a1f5c21592cb0f9147a623d81bb19e633dc967900323d2055c7b0545fa5b6413494981bb19e633dca5386990eee0e24a2f847b260e31d48f49443248d517e34c94a703761f3c0f0815f28be3b6c9c487cb08fe)) (q (ReplayFast.packedGroup 6 0x6740ae8f610aae152c9c493071dfe1f5478786650cd63f046a34f0fa7123c3c85490d71dca0f64819874f0f5e3abc21f90e51a8e1d148d55445868e1f5c1e187d91cb64a14267863726063e948e887df0ce2511493a5037838240dc1a387d7078652949c48e9701b203543e48f850c4a4dd274bd01f0fb2396c96b8e97206e0d1c3eb86310fbe1bbc89483c3294a4e249598193214e1d442f690d1033e142480693cb22bd40de72d901f1d2e0d1c1e19285206e1f7c2f687d90dde4a4c3a8903d02ae435c8948fa519fe152c2ab87210e3a1c64933930703763d646a390ef1dd615c46f8526790a61f5c80692671a8e392c6988f21212e42f424e91cd1aa6436274bc1c11ca140de3ec90370fbe1bbc74b50378fbe407c2f683470fae0f0c3ec8e5b250a1bbc94987510ce619ac332903d02ae3e943ea90090a96155c390871d0e3240dc9c484c924ca403486c92671c9634c485e502f8fb247449c5903ca03f36243e74d859b0a04cc80f4e5b8fbe396c6c487cea74719c47724e5b8fb2396c37792db2746199477253a38fb2396c37792db1dca4e8c8049243205e0d1c3eb87d91cb61bbc19e8a07072e2fac6438395072250bc96d9285207619cc33887d515d22dfc96c835923ee49f43f191c324323bc43e68a551dde4c1c0dd8d291a8e4c546e78eb91d9229cc95981e703d2055c7bf80cb1e5602c47e0917f279e0bdc392908d1ab6515c0b08eb31ada3ac48e48f6b247231a492f803d023231ba846c347067a3e8c8a09179211a35b47d689f5024a27ca7e0c7cd0376146c28f8eeb1f823314758916102c2009c8a0810ca3ef4b6c3ec8e5b0dde0e4494291f724323bc43e687bb037607ac8008f9aa3ef0e44a52839717d63ef482c86710ce61f541ca903b072246245bf92431b9a396c19e93a3190e50bc9c480ad016224f46c481c102ae47dc99c92b314e64db486d89cf24021f345298f95231e41a44ff930b14923a647438cfb27f614648d94e87a85e3fac832902f140e373486d942914963a54a469071288249348378e87068e2c343eb93a3072e2fac7258d4722424dd4845923d2872291c8439067286e50cc8f291e728ae37446b55375a6ea10ac73e502f8fbe36247e287ce9cb70e4471787dea7474e8c3ef83911c5e1bbc3ec53a38fbe19ac96d8ee49b9f1f649c490ef1b9e057481e52938dde4862990d0591f79479e5ed91e6a94b52949904f7fa94a3dfa66ed4a504354996a5292649d5b5294756533da94a087a99cd4a526714d7ea52935e98bf529462f4ca5a94a32929ecd4a527b14db6a52936ca567529495952ed97b64bb26b6cd6d267950ce6b69432a3872f6c8e15245a94a49127e3d4a51f8d4dcea5293729d4f5294753505997b641626b5cd6d1ad5407ea52901e989b52947564cd9a94a088a6cbd4a50435346ea528220a7730ae41ac93b8a25319943ab90d69b131f7ca528f071b123bc49628c5e9b13529478383c31c5e055c96d937b0382032c76492b326e636248948eff24024b143ea8c9921ae40dc28c8d1b1aed3c1e1e18f071c5d377e3a890d69d2f1d4486b523b838248ea6c3d3891cea39f46c692d703261f7c1b18d8702ae4b9a93ac67121ad4c26a539308a8134c1ca044ecd9d9a1f626c1ce191b054fee9fd9274a79f4f3c3ec5095a12a1f2a78fcf1f0f9543aea5390ea9bb7376c3f050779ada41dc74b50659ada419474b4dcd9b9a377a839cd6d20e552366b6948ca88335b4a204ce3a5b64dec0c64d2f8f9e1de43ec9201294e1bbc6974f758f9e1de43ec9201294e50843ef8d2f8e7a1cfc3a8874f0e9a1f3480481eb1a5e3dd46714dd19ba2365aa1bcd6d286d4fb6a53873f259d41ae717904c9fe30af413f82f69b874b5c52154458f6e1b026b6caa3294b52943e551e795ba479c583906d1d0e35b457f94451b862c0c82d8ff117022efc3ec907d20d62e0c89f93ed1fda3362717c0cb1c5e1f5c1a38c4d19ba055c94981c104364e249d18b7f1cb640bc3e68a551e1a1f3c96b8fc51486281c95392cd027a363473e8cf914e63fac8328e9713ba462c776942914963a5474494b120e21f243e787d90fae1f2c5ed8bbf1866452485d91e30faa19ac5f592a9235a489c795502f8fb2396c3f18e2f0fae0d1c62682bd19ba055c94981c10f96086c9c493a3240240bc8b687511ef64e9c3ea8dff02023c7c6af827f2076403c3e482f71dd652846d2912d262230ec7214e5b9c5e1f5c1a38c4d057a2c3c0ab9293038224f43e5821b01624e8c618938924022dfc67c8bdb177e277489481eb1d0e1f3c53987cd14a6396c9218fc51f2a463c50392a7259a04f4a3292d71bba41a43e48d8d1bca290c4ff930b1cfa50a47f58a4d1492478c8328e951d322fac9c98eb521e63a5c744835707560eb41d791f729622ed47de946120e2416483f942d15f652047dc810b207642747874e2f99ba31340ab929303821f2c10d80b1274630c49c492011c5e032c7f3935d1cea1a5c35383591866392c6ac8d75225207ac3e787cd1f8a4cdc9d9844320764c3c77594590faa427413e92a91a4e03940798fa325a935d60658fe726ba337494981570382086c9c48c331c961f2c3f18d750f9a40bc22193a71dd535d60ab81c101961f6466e8c4d25261f2c3f191490faa4aa47f3935d0d562fac5ed91c31c5e4e8c1ab83590d4e) (ReplayFast.packedGroup 6 0x33140dd936d24ca4984694906520ba4e1c8e180ad21b648f40f38f6b285227fca1c8dd514963fa45238e951492421c83d948d20ce5104a19917a998f0f0c7e293b507ba4fec77587cd198e33140dd938724024d9c7138f431abe401c7054e279c4e42dc69980d922d13ae69da8eb929121f5c6af910b04fe1f246fa83dd258e3ff280ec3c3294e07048778ee50ce61994335926d0faa407498a92cf0f42370280ed4a70f021a6480e8ec7182d4936a20924d160a41b40f781f11ed6422c56d923d15de50e45808a4720b6421c83e9067286e2e0ca1994471fd94d9e9b390d49963529c9c9ce6b272639d4658529988024ae2a22c7df288a0f0c717815d276a43bc94c93c325b632d43e4909f1b1a3dcc95c8ee51c9b199498a93071c9a1f327b9c15d078633649da94451c5e4a6465a87c91e8607345398f730fae427c6098c4906ae0d6496d93c327462dfc6cb80b1285e30c49008a07248627d4353922f0d56309c93e8beb1956411c339866524da1f545748e4b21ca3dac2b887cd14aa07ac6948d6d238532d62159445078638bc1ee815d19b248048778d97276a521465a8eff1e3e3bac81d866524da1f5475a8e75245e43849888f311d923c9c8728cc723f6392c9838d110f9a31b43eb83ad1fe143869008d8d095605040e690e09d6b480495c92cf1b1a1004a538ec902821f5c62482bd1d6a3fc4a458c3b1b06439498391faa53351141e18e2f02ba43bc9da8e511dfe1f5496b92990f924adc9f18e75057a32c665892b8a53333649008f43213e03540e690eb253149b6332926ca88b3f143ef53b5a76a0f0c71787de9cb7402473d53b583821f7c9da8e5b1ca251143e683470fae0f0c3ec901f250a40dc31b930322a619c43608fa52572152c8548cef239940de80f8fc51cb61f641a387d723a24b5c9da8e51288a1f3481b87e31dfe3a8c894937526ee1f240349248a253396c72893b51dfe1f54a2287cd0fb20d1c3eb83c323a244a480f86970d4e4fec1ee87c901aa055c6128cd922fe480428a91b2a6ef1f549bb8e5b0fb20f0c8e892d7276a3944a2287cd206e1f8c1a1901f26ea4ae43e48d8d01aa4ee4853819302ae30946a292e719b20ba48bf823f06c64804737844f26fa3baa751d1291ac23a8ca5386ab27da33d489a8ee4984b396c96b818d032630943ec83470fae47449da8e51288a1f3481b87e3203e4b4c3ef912918ad4b4e3ec92d30a9e055c72d92d7031a064c6129377068e1f5c1e193b51ca240dc3f18343203e4c3462a82cf0546513c73a838b1b0e4dd495c90bf0f92363479192e7188648cca0b52d3868e1f5c1e181571cb64b5c0c68193184a4ddc3ec91d1276a3944a2287cd206e1f8c1a1901f25a61f7c7e2912918ae4c3462a82cf289e39d41c58d87257242fc6c6835125cd315e62b82b51d46516435593ed20763b929bbce5b0fb20f0c8e892d7206e1f8c9c580cb26ee35729dad0370fc60f0c3ec8e5b2712133c877938b02664ddc96b91d11abb064c0c687d522fe30947b2530da88a1f341a387d7261a35143e48d5d07ba4dd434b93b4a88b40dc3f183c302ae4db281bc7df206e2954a228dc31fd6396c3e683470fae0f0c96b8d8514e641947e0913315d206ec8ab8fa30faa45e46ea87d923a22dfc728901f2486373419e83431a52436c5868fc5140e50a45258e95291a2b7c579906f25da44fc6ae80cb0cd61a9c0c9818d1dca309439f874523ea2fac69e89fd1fd2292474c944115b62bbc583906d1bd24ae43118afd1602416c83e8b831aa251ea89fd0370f9a0f0ca228a55203e3f145038fc10fb244fc8048de91cb60d1c3eb81bb1ca23ae4a538beb260e50d472d83c325ae361453981bb22ae3e8c9218dcd067a0d0c6948e51139e24f48c79261261651ea976c6650e9e435aa3dd1c302ae4db2985c347161a44cc57487d522f2370c9218dcd21b650a45258e95291a2b7c57989ff2616292474c944115b62bbc583906d1fd641946ea906f16fe1f5ca3d86ab0c422fac57e92ed160250cc82d90671fe6421c5c18a4720fa50e48a7927d247a4ee482a547ba2661f541a38b0d0fae4dd495c87c90c464ee457e927d28f53f063ef83470fae3f0435392851cb60f0c81b87cd037640bc9c492d71ca24c1c6b18fd5206a47ea6b1d0370f9a396c0dd944525ae455c7d19285068e1f5c1e1902f1ca24e2477f87d522f2407c7e0884b1ac61f648e8903d20021a9c682885315d205749b686ab17d6470c2a78a071ec235946c28a731b862dfc19e83431a52295492190e52066352c29991c913e64ee493e8d6ca06740dc3e68e5b0376511496b91571f464a141a387d7078640bc72893891dfe1f548bc8ae91f4a1f648e8903d02ba4db47e086ab17d6470c353854f140e155c2a58d8514e6370c5bf833d068634a452a901f248640cc6b689f3025a3c3a819c72116e22dcc8a786bd211e40cc2208eea9e1f396c81b87cd03764b5c3ec83470fae0f0c8e89285207a05749ec8193203e3d848178fc1109639446b190010d4e4e2468288531b0a439477f87d51f4a455c7d18d65067a46ac78793b923913f0681b87cd068e1f5c1e18e5b0fb206ec8e89285207a057480f854f205e4e2496b91571f4635946c28e51067a4dd495c87c91b1a0fdc06a814703263f540c693d900de1f7c7d28f0f8fb21c843e681bb2002))) (q (q (ReplayFast.packedGroup 6 0x529c826879924514c4e85c87e12626055c85c87e10382337434c8f4b23ae336266ed0b9209a4dec6cb87630fc207040ab8cdd271219ac33294a71a8e3f143e7935f1d5a33643e687e324023d646658fc91fae402c3e44cdd838233726cbd0b90fc20704826937b0e7e365c91d923f26124c4c0ab90b91d5a4d7c87787e30f9a39749d9530982ae032c9b981932612475487587c89b2f42e46cb904d26f61f8439f81c118be055c06594a52476480495493891b2a3f5480a93d927661f326cbc7d91b2e1f340e08e51248a1f3c6b090b90fc241348e8942126f6455ca428d1b271607ac7ba87e2a90b42e43f094a7271252148ce8eff1a1e42cc3e48e750d56363476587d7068a08b413f8e729b2f070472892450f9e42e43f0904d0e7e365c9c491872765365e0ab8d96a48b070485c92450f9a4b143e494851d4e1f8c3ec91d11bbd4b160e087d9217249143e68e510fc2529c82691d128424dec39f8ddf258a1f8c68d80d5271238bc0c690eb21664b8c79f8543250a4e647125245a48a52143e48d731fbd5086a1090d69ac307046b087dea55f480485c87e1209a1cf43e7870d255e529c83a90930f9a4fdc7ac93410eaa3f22849d4a72402424c0f58cde9ac335843e48f770f9e42e43f08fc501aa394482693eb19c601bc81d937302ae009c8759016a07742e43f087d9209a1cf439f8f770f9e40eca5386ef21ae42d49c4938f28624e2c80a8d2f0fc607ac9fb93371a86428285ad03b21721f8437790d71dde1f24826873f26f639447bb87cf1f8a529c8c390eb1a1e42d477f90a91caa20ac73a878d0d5642743e6947128aa4edc3eb9157281235241168c931ccd35867bb87cf1f8a42e4826937b1ac13dde3ef92d71eee10ac81d93c1256e4fc40658fd520d54ade95b815721dd4f063ef92d71eee358685c87e12476032c9b993089eef4b5c3e48fdf0f9a394406a8f770fbe35849e087d89ac342e43f0904d0e7e40ec86b8ddf258a1f8c68d938927663584175882b05ce4e428ead1d519b141ae85c87e126261f34a53906b0e7e4b8c9c48d1b1dae1f3485c8ea71a361f8c9008d4f25bd42e685c8d890f9d38be0658192a1730f0c9b981c121721f5471787df23b2394477f4e2f8fbe0f0c7174c7b8dda1f6285cd0b918f631e48ec93b51e0e1f248a092949e0f1f7c8ec93b507863c1c7e19373078610ac8ec93b5196235da85cd3b523b20f0c85c87c90856357ca5393732725357e9da83c323b21f7c6af8f071f864b5c9144d7787861f7c71783dd085630b423d8d76a453055c0659373038248a26afcfc50fbd42e63ec81c107861f7c7e292d701aa47649da8e51031a064c03490b91abe1f8c7668e6b1cea4dcc95c8d8d1b313b368ec8e510fbe38bc37793b51f86343c9c484cf27163b347b24fc39cea3f0c9f18ee49a1f529c616926d21ae3b948548d0f27d942e60ea81d3038e42e409f9431271243aa6afd1d90fbe357c1e193b527c639d47288fc526e64ae46c68d989abf1f7c1e18e2f0dde4b5c8ec93b501aa3f5472890d71dca3f0c6af92bf1c161d149b986ef1bbe1f3498392ed1a8e42d485492b9233e0f641f1843f256a423c0ae93cea57f47649da92bf0fbe38bca2293670f724f3a705c7df1f8a4ed470581571e8547663ef91d9078638ba8ecd1d925b61f7c3ec901d0cca356473a8fc5276a4a643f192930f9a4c1c98a92b91b1a366294ccd591cea4b6c3ef87d9057a1f5c94c87c901aa0e645f582b5070e4b649b687cd24864a4c990536d87861f649b6901b02ba3b8a921d2431b9a0d6496d87df0fb21bbc9d18d59056a4bac793893d231e377405882e11cea0af43eb92990f924074335927d0ce62ba43ea8665161a0e1c1e18b7f1f8a281ca178feb276a1f34529924b1f1e4a4c834942913fe292c7f48e9520ee292474c907320e236249598157214a07046cc8a732572393401e931522423bc471a924d1dde0d4c85f4f278786529294cc42b253140763ef87d90dde4b6c7724d59a5b61f7c3ec86ef1ab219cc7724d59a5b61f7c3ec86ef1dca35641ac92db0fbe1f6437793a30cd649f4332903b0faa0f0c9da8157203a3c9c5f5893d1b1229cc5df8fc5140e50bc6b0930725d61f347c792930fc63ef48c4905923b24cf405680b125664c1c52992431b9a1f34925918f1bba41a44ff8fe914923a647f590652852292c74a948d20e233ec1e18b7f276a0eb40f783ab1fe22ed43eb8b0d20fe392c8909437210e429452392b9287210ac845923ca67b4cf41d693da9ab31f7c335866520764b6c3ec86ef27460f0c9da8157203a3c9c1ac8d471ab238649c49265223e1f3494987e29c331f7c332866b1a8e4c543ec86ef25b61f541e193b502ae40747938e191b123f141ab8eb9198e36346cc4eb98fbe4b6c3ec86ef2746055c3ea926d0cca4c543358d471d72490ca1a8ef106b249f41e193b5203a3c9c70c8beb1b1229cc5bf8fc5140e0d5ca1787c9213e03547a1925d0086357c01e8e5327f634a49598665262a19ac6a3926d08b643241ec83e31ab240ec1e187d924024d9c6918ce50a66382c8a88d57194a516499b8edf0a2a4e726abc7e31aae3d1c80994129a532ba43ea83c3248615c42d187cd14aa27d40dd936d24ca34a49c391c3015a079c7b58d6ca7f7373449e918f1bba2ba43ea83c31fd64fec77587cd14aa) (ReplayFast.packedGroup 4 0x396c3e753738f9642e49b9904d0fc21f7c39f83c10fc648fc9bd92db24c61f640e08c5f02ae032c9f88f71240248b49b28fd50f9e4cc43eb92af20123e4c3a791ab0e3a3af291fc7cd247e1f8c95487d50fbe31ec3398ddea5531f3491f87e321724dcc826937b25b61f8493181c10fbe1d4462f8157019648049548fd5236a49c291fc3c126e742e40e09373247e4b6c8265373a6e6032c85c902b209a4b6c6cb87d525ae07046ed8d9b1faa32946ce8c610fbd36763ec90b90fc2365c3ea87cf0ef23674354815719b23d8468693311cf611d484a846d1a164022652d0b91b2e1f546cd8157194a1f3497187dea0574dcc85c8d9b1b2e1f543f187df25c61f340ab8ca49b37376c3f087d90e16366c3eb904d0f3240aa630d0b90fc2413463087cd25c742e43f0904d0e7e19cc9715263a4c6413493187e10e7a1f7a931d0b90f95365e85c8d9725b641326cbc7df02ae42e46cb926325ae070462692851cba1f8a931d0b90fc21a64a5387cf25ae0704931815721dd365e6cb866b0cca42e43f094a7262a351c0ab93130f9e49b485181c119b243bc9008c2d1cf61e3482650a38ae215a43e690a31ee14c4e0ab8d970cca19ac6a39315262642e43f08fc726be1f342b1923b03824c227e3c1571b2e19ac0e08fc6a50b4c4c94290b90fc2)) (q (ReplayFast.packedGroup 3 0x1f2a9b9d3731a9e1f7c1e0921f0f954dce3f08d4f0fbe4dcc1e081c11d4e41343e58d970faa31ec1f3930521ae3bbc9838f591c023c7407e8e92a60f4c1c70287cc9e3b4dcc3e58d4f0782365c3ea83e7260a3d6478e8f190f9941363f087df0e7e4132753d3731a9e1f2c1e08d970faa1f7c75393891e024b6c826521f9b2e487a6a7c7d903821f7c3f187cb2172353c3f094a7209a4b6c9b986ef25ae1f3c8d3877925da4d0c7c987d6a5af1f2c85c904d25b64b5c62f87cd02be38ba62fd3730f961f7c3f190b9209a4b6c3f0873d25ae1d4462f9201220a032c64c4f93a5ae055c0658c5f1f263f540c992010386) (ReplayFast.packedGroup 0 0x13732172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000000000000010000002000000001010002000000021020220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000000000010000002000000001010002000000021020220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000000000000010000002000000001010002000000021020220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 53, 60, 65, 97, 112, 120, 157, 184, 256] 0x10000000000000000010000002000000001010002000000021020220001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

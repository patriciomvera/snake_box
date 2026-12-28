import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x130830)) (leaf 0x17a2b45588d)) (.fork (leaf 0xc217c2e821) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17aeee2a4)) (leaf 0x1d636c6584b)) (.fork (leaf 0x13623c4688b) (leaf 0x1f23dc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12d653278)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfa1e43a855) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1ba2f44e895) (leaf 0xd85a9350))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x11662526c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe21a424829) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23846c8d7)) (.fork (leaf 0x16e2644b887) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1458da)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1fa1f43683d) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1ca2b452885) (leaf 0xecdd23a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x10c611266)) (leaf 0x1e22c456891)) (.fork (leaf 0xda1a432863) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2bf)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x13866927e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1f21e43a859) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1d2394718a5)) (.fork (leaf 0x1822844c891) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x122e3e272)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3846e8db)) (.fork (leaf 0x13a26c4988b) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x15eeb6294)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x18a23444885) (leaf 0x13225444885))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1d22a444829) (leaf 0xf6de625a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 57 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 35 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 29 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 26 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(start h 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 38 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 32 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 49 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x107607262)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1c218428821) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1887092ac)) (leaf 0x1a233c6588f)) (.fork (leaf 0x19a27446885) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x13e8cc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ee1e43b837) (leaf 0x43))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023846e861)) (.fork (leaf 0x17e27c4b88f) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x11d633270)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1b43284d) (leaf 0x2023f47687d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1b23244c859)) (.fork (leaf 0x1b22644b889) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x153ea028e)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x19231c24847))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15229c52889) (leaf 0xf1ddc3b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x111e1c268)) (leaf 0x10d1b3)) (.fork (leaf 0xee19c31847) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x16a2644a885) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x141e7c284)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10317b) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c62cc51883) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x128e4a276)) (leaf 0x1f22e44c839)) (.fork (leaf 0x1e21c437831) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1ba2844e89b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x16ced229c)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1e23bc76871)) (.fork (leaf 0x1d62ec568ab) (leaf 0xfb5ef25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 24 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 61 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 31 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 46 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 27 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 41 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 34 4 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 53 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x131832)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc21742c851) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x181efc2a8)) (leaf 0x1da3346288d)) (.fork (leaf 0x15a2744688b) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12fe584ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ea1f43a835) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x10714b) (leaf 0x1c237c6e861)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x119e2c26e)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xde1ac3182b) (leaf 0x1fa3ec7a8bd))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1b235464899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14fe9828c)) (leaf 0x1822e4588a1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ce2a453827) (leaf 0xefdd8256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x10e615266)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1131d1)) (.fork (leaf 0x13a2644a893) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x13be704de)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c629c528a3) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x125e44274)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe21bc36869) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1c23746689d)) (.fork (leaf 0x17627c4d81b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x165ec4298)) (leaf 0x1ae32463847)) (.fork (leaf 0x12e23c44887) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15e2b4558a3) (leaf 0xf8dea3d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 59 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 36 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 30 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 45 5 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 39 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(inc h 33 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 51 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x109e0c416)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1c619c32863) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x158900)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15e23c4380f) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x134e6227c)) (leaf 0x1fa2f45d83d)) (.fork (leaf 0xf21dc34859) (leaf 0x7f07e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ce39471863)) (.fork (leaf 0x1c23045089f) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11f63746c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe21bc3382f) (leaf 0x1fa3b46e87d))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1be36c698cb)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1576a754c)) (leaf 0x1ca32462885)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1622a452889) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x11462126a)) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21a433829) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x114195) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x146685286)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xc216410819))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f23c4748e5)) (.fork (leaf 0x15a2a452885) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x13c848)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1e21c434831) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x17a2844e88d) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x173ee02a0)) (leaf 0x19e3346584b)) (.fork (leaf 0x15222442809) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1131ab) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 25 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 37 7 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 31 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 47 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 42 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 55 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1025fd260)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x1c21842f859) (leaf 0x1181f5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x17e6f52a6)) (leaf 0x1ba3446688d)) (.fork (leaf 0x15626c4788b) (leaf 0x2023f4608bd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13d84a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ea1e43a835) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10d1df)) (.fork (leaf 0x1ba2744681d) (leaf 0xd95ab354))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x11862926c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xda1ac3184b) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae2644b817) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x14d69328a)) (leaf 0x1822f4588a1)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16e2bc548a7) (leaf 0xee5d53a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x10d613266)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xda19431825) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c234464851)) (.fork (leaf 0x1a626c49883) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x13a66d280)) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea394718c5)) (.fork (leaf 0x1c230450891) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x124641274)) (leaf 0x1f23045c8b5)) (.fork (leaf 0x10716f) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1626bd296)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3105208c11021441004) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0xf7de83ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 23 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(bitC h 57 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 58 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 29 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 44 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 26 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 39 4 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 33 2 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x108e0a412)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1578fe)) (leaf 0x19e32c6388f)) (.fork (leaf 0x15a2744680d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x133e6027c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x73))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x20238468861)) (.fork (leaf 0x14227c4e899) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11e635468)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21bc3582f) (leaf 0x1fa3d47687d))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13225444819) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1488e0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xc21742884d))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1622a453829) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11361f26a)) (leaf 0x1161b3)) (.fork (leaf 0xf21c434867) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea354698c5)) (.fork (leaf 0x13a25442815) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1438d6)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x129e4c276)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe21b428831) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba2744d895) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1706d929e)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x15226444885) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x2023c468871)) (.fork (leaf 0x1d62b45582b) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(prev h 25 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 37 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 31 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 28 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 34 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 54 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x105603404)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1c21842e821) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x184f022aa)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x15a2744888d) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x130e5a4b2)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe1e43b837) (leaf 0x5602c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1c237c68861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x11be3026e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe21b43284d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23846c899)) (.fork (leaf 0x13225c4a889) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1478de)) (leaf 0x20230450841)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ce2dc53827) (leaf 0xf0dda3b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x10fe18268)) (leaf 0x1762dc59833)) (.fork (leaf 0xd219c31827) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1b635c69853)) (.fork (leaf 0x13a2644a885) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x13f6774ec)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1de39c718c7)) (.fork (leaf 0x1c62cc538a3) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x13b8c6)) (leaf 0x1f23045c839)) (.fork (leaf 0xe21bc34851) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1696cb29a)) (leaf 0x1ce35c63847)) (.fork (leaf 0x18e23c43883) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12e8ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 24 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 60 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 36 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 30 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 27 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 40 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 92 [96, 124, 28] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 52 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x10ae0e41a)) (leaf 0x1622b454831)) (.fork (leaf 0x1c619c31823) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x2b7)) (leaf 0x1e2344678c9)) (.fork (leaf 0x340580a012223044010) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x13666527e)) (leaf 0x1822f45689d)) (.fork (leaf 0x1f21e43b839) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744c821) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x120e3a272)) (leaf 0x1822e45b899)) (.fork (leaf 0x1de1fc3886f) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1b634c6589b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15b6af55c)) (leaf 0x1ca33462885)) (.fork (leaf 0x12621441803) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d22a452829) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11562326a)) (leaf 0x17a2d452895)) (.fork (leaf 0xf21a432829) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1ee35c698c7)) (.fork (leaf 0x16e2644b893) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x148e8a288)) (leaf 0x118a2f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x820f41081d))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1d2394648a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x12c651278)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x17a2844e81d) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1776e72a2)) (leaf 0x1d63346588b)) (.fork (leaf 0x1922a44c889) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 25 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(start h 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 38 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 32 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 48 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 28 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 43 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 35 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 56 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1015fb260)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xc217c2c851) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1538f6)) (leaf 0x1ba334658c5)) (.fork (leaf 0x15623c45883) (leaf 0x1822fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x12de54278)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21d432835) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ba2744a81d) (leaf 0xd8daa352))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x11762726c)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xde1b435863) (leaf 0x1121fb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x14c69128a)) (leaf 0x2023045f841)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x15229c14827))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f23a454869)) (.fork (leaf 0x16e2a4538a3) (leaf 0xeddd4254)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x10ce12266)) (leaf 0x1e2304588a9)) (.fork (leaf 0xea1b432863) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e234466891)) (.fork (leaf 0x1a625c49883) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1408d0)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a42c839) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1da394718c5)) (.fork (leaf 0x1c230450899) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13a844)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a26c4981b) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x14b8e6)) (leaf 0x1131c5)) (.fork (leaf 0x3105209411821441004) (leaf 0x19231444885))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1da3345686d)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xf75e73cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 23 2 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 35 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 29 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 44 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 26 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 50 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x108609264)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1101f7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x188f0a612)) (leaf 0x1be3446788f)) (.fork (leaf 0x15a2344280d) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x13365f27c)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x64048))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1c2364688a1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x11de34466)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023f45e87d))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x1b22844c895) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1546a128e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xe21a428849))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1622a453889) (leaf 0x12c828)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1358ba)) (leaf 0x1111b3)) (.fork (leaf 0xce18c23827) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13225442815) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x142e7e284)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10817b) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x12964b276)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe21b434831) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x10e1dd)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x14f8ee)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x19226444887) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1e23b474871)) (.fork (leaf 0x1d62b45588b) (leaf 0xfbdf025c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(inc h 25 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(bitC h 58 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 61 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 37 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 31 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 46 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 41 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 34 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x104e02262)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1c21842e859) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x15587a)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x19a2b44688b) (leaf 0x2023e4708d9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1306594b0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe1e43b867) (leaf 0x4c018))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x11ae2e26e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe21b43584d) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23846c8c9)) (.fork (leaf 0x115197) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x150e9a28c)) (leaf 0x1822c450841)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2bc53827) (leaf 0xf05d93b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1348b8)) (leaf 0x1762dc598a3)) (.fork (leaf 0xee1a433863) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b635469853)) (.fork (leaf 0x16a2644a893) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x13e6754e8)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1d239c718a7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x126e46274)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xe21bc36831) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17626c4581b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x14d8ea)) (leaf 0x19231c43847)) (.fork (leaf 0x12e23c43883) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1d62bc568ab) (leaf 0xf95eb3d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 24 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 36 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 30 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(inc h 45 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 40 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 33 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10a60d418)) (leaf 0x1622b454891)) (.fork (leaf 0x1c619431823) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x2b3)) (leaf 0x1c2344678cd)) (.fork (leaf 0x12223c46889) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13f84e)) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21dc2c839) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1ca38c51863)) (.fork (leaf 0x1822844e899) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x11fe3846e)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe1c43784f) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1be36c6989b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x157ea854e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x1ba1842e85b) (leaf 0x1e23b45686d)) (.fork (leaf 0x1622a452829) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x114e2226a)) (leaf 0x1ea2d459835)) (.fork (leaf 0xe21a432849) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c69897)) (.fork (leaf 0x13e2644b893) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1448d8)) (leaf 0x1121bf)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a2a452825) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x12be50278)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1422744681d) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x151872)) (leaf 0x1b63346588b)) (.fork (leaf 0x19226448889) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2c4568ab) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 25 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(start h 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 31 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 47 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 110] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 28 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(inc h 35 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1035ff260)) (leaf 0x17a2b45288d)) (.fork (leaf 0x1c21842f851) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1548f8)) (leaf 0x1ba3346288d)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x12f65727a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1d432835) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd9dac356))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x13783e)) (leaf 0x16e2cc53897)) (.fork (leaf 0xf61bc35863) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4b817) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1468dc)) (leaf 0x1822f450841)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x820f41c835))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12b826)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x10de14266)) (leaf 0x16e2d459893)) (.fork (leaf 0xea19431825) (leaf 0x2023e46c879))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1a62cc49883) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x13b66f280)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3403805089e13826048020) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x124e42482)) (leaf 0x1722d454899)) (.fork (leaf 0x10a16f) (leaf 0x2023fc5f87f))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1762744d81b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14c8e8)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xf85e93d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 36 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 39 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 33 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10960b414)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x18c711620)) (leaf 0x1de33c6588f)) (.fork (leaf 0x11318d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x13466127c)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21dc3a859) (leaf 0x7c078))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x20238450861)) (.fork (leaf 0x1822844f899) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x11ee3646a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe1c437867) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b22844c819) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x156ea654a)) (leaf 0x19a32462885)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1d22a453889) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x113e2026a)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xe21a433829) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1ea35469895)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x145683286)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1ec3685d) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a29451885) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12a64d276)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1e21c436831) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1ba2744d88d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1508f0)) (leaf 0x1b633c668cb)) (.fork (leaf 0x13222442809) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1d62ec5582b) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 25 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(prev h 62 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 37 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 31 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 47 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 28 4 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 42 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 34 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x106605262)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1c21842c851) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x15687c)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19a2b44888d) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13165b4b4)) (leaf 0x1fa3045e8bb)) (.fork (leaf 0xf21dc33857) (leaf 0x5d03a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1be2844f88f) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x138840)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1da1f43886d) (leaf 0x2023f47a87d))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f236464899)) (.fork (leaf 0x1422644b889) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x15369f28e)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1111a7) (leaf 0xf15db3b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x110e1a268)) (leaf 0x3643c85d0b416628849032)) (.fork (leaf 0xde19c31847) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b634c49853)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1428d4)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c62cc558a3) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x128649276)) (leaf 0x1722a44c839)) (.fork (leaf 0xe21bc28831) (leaf 0x1fe3bc5f87f))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3746685d)) (.fork (leaf 0x1422744d895) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14e8ec)) (leaf 0x1b232462889)) (.fork (leaf 0x18e25c47887) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15a2ac5182b) (leaf 0xfadee25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(inc h 24 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 36 7 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 46 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 27 5 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 34 3 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1338b6)) (leaf 0x1e2304588ad)) (.fork (leaf 0x2c41c8350660c818c21022) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2bb)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1a626c4a893) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x13766727e)) (leaf 0x1822f45683d)) (.fork (leaf 0x1f21e43a869) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1c23045089d) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x121e3c272)) (leaf 0x1722dc54899)) (.fork (leaf 0x1de1c43782f) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x17627c4e89b) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x14a8e4)) (leaf 0x1ca35462885)) (.fork (leaf 0x10ea1b) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a444829) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x13683c)) (leaf 0x17a2d44a835)) (.fork (leaf 0xf21c434829) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee35c69897)) (.fork (leaf 0x16e27c4c897) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x149e8c288)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16a2b452885) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x12ce52278)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2744a88d) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1528f4)) (leaf 0x19a32c4584b)) (.fork (leaf 0x19226444809) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(start h 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 38 5 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 32 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨(conC h 6 (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 35 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1308b0)) (leaf 0x1da2b45588d)) (.fork (leaf 0x1c21842f85d) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x153876)) (leaf 0x1a23346588d)) (.fork (leaf 0x19623c4688b) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x12d6534a4)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfa1e43a835) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x17a2744a81d) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x116e2626c)) (leaf 0x1ea2d452835)) (.fork (leaf 0x1d21c434849) (leaf 0x110a1f))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae2644b887) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14be9028a)) (leaf 0x1822fc50841)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x720d414825))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1f23a464869)) (.fork (leaf 0x15a29442825) (leaf 0xed5d3254)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x10c611420)) (leaf 0x1822c454891)) (.fork (leaf 0xea1a432863) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x63e)) (leaf 0x1c234466891)) (.fork (leaf 0x1a626c4b893) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x140850)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1f21e43a839) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844c891) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12363f272)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1de1fc37867) (leaf 0x2023fc7d87f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746d89d)) (.fork (leaf 0x1762744d893) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x14b866)) (leaf 0x10e1c5)) (.fork (leaf 0x3105209411822042804) (leaf 0x15229444885))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xf75e725a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 35 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 29 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 44 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 26 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(finish h)⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 32 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(pinD h 50 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1328b4)) (leaf 0x1622bc5388f)) (.fork (leaf 0x380400610b816028020) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x188f0a2ac)) (leaf 0x1a233c6388f)) (.fork (leaf 0x19a2b446885) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x132e5e27c)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe1dc33857) (leaf 0xc3))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1c237450861)) (.fork (leaf 0x1be27c4b88f) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11de34270)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1da1f43684d) (leaf 0x2023f46e87d))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1f23644c859)) (.fork (leaf 0x1422644a889) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x153ea053e)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xc216428849))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22a4538a5) (leaf 0xf25dd3b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x13583a)) (leaf 0x10f1b3)) (.fork (leaf 0xee19c31827) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba354698c5)) (.fork (leaf 0x1aa2644a885) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14267d284)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x104a07) (leaf 0x720d40c815))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x128e4a492)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe21b434851) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1422744d81d) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x14f86e)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x15226444887) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762b45582b) (leaf 0xfb5ef3dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 61 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 37 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 31 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 46 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 28 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 41 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 34 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1318b2)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21742c821) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x181efc5f6)) (leaf 0x19a3144684d)) (.fork (leaf 0x19a2744688b) (leaf 0x1fa3b46e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13065927a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xea1942a835) (leaf 0x42004))) (.fork (.fork (leaf 0x10914b) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xdadae24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x11a62d26e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xfa1c43686b) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23646a899)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x15069928c)) (leaf 0x202304588a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16e29c51827) (leaf 0xf05d9256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x10e615428)) (leaf 0x1762d459833)) (.fork (leaf 0xde1a433863) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ae35469853)) (.fork (leaf 0x13225449885) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x13de744e6)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1c62ac528a3) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x126645274)) (leaf 0x1822e454899)) (.fork (leaf 0xe21bc36851) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1fa3846e89d)) (.fork (leaf 0x17626c4981b) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x14d86a)) (leaf 0x1ce32463847)) (.fork (leaf 0x14e23c44887) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1762bc568ab) (leaf 0xf95eb25a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 59 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 36 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 30 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 45 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 40 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 33 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x10a60d264)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x18ff182b0)) (leaf 0x1a233c668c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x134e624c2)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21dc34839) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d639471863)) (.fork (leaf 0x1422744c891) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x11fe38270)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1de1c437867) (leaf 0x1fa3b45e87d))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x157ea8290)) (leaf 0x19231442845)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22c4548a5) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x114621440)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xf21c434865) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x117195) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x144858)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x14226410819))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x13c8c8)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1e21c428831) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1ba2844e88d) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x173ee05be)) (leaf 0x1d636c668cb)) (.fork (leaf 0x15226448889) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1622b4558a5) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 25 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 63 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 37 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 47 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 28 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 55 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x102dfe260)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc217c28821) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x154878)) (leaf 0x1a23344684d)) (.fork (leaf 0x1962ac4788b) (leaf 0x2023fc608bf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x13d8ca)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1d432855) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x116a2b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x118e2a26c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xda1ac3182b) (leaf 0x2023f47d87d))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1f23846c8d5)) (.fork (leaf 0x16e25c49817) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14685c)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16e2a453887) (leaf 0xeedd63aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x10d613424)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea19431845) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e234464891)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x13ae6e280)) (leaf 0x1171bd)) (.fork (leaf 0xfe1f43d86b) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1ea394718a5)) (.fork (leaf 0x1c230450821) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x124e42274)) (leaf 0x1822e45a839)) (.fork (leaf 0x108a0f) (leaf 0x2023fc6f87f))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x14c868)) (leaf 0x19e32463847)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xf85e925a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 23 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 29 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(prev h 26 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(conC h 3 (by decide)),(up h 127 [128, 111, 63] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 5 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x10960b264)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1161f7))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x18c7112ae)) (leaf 0x1be33c6588f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x133e604be)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf3))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1c234450861)) (.fork (leaf 0x1822844f89d) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11ee36270)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1de1c43786b) (leaf 0x1fa3d46e8bd))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1b22844c889) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x156ea6290)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22e4548a7) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11361f43c)) (leaf 0x1171b3)) (.fork (leaf 0xe21a433849) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3283505a09c12a24842014) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x144e82286)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1fa1f43d875) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a29451885) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x129e4c496)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1e21c436851) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13a26c4a81d) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1706d95b0)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x19226444885) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1762ac5182b) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 25 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 62 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 37 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 31 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 47 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 28 3 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 42 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 34 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 54 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x105e04262)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xc216428821) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1857032aa)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x19a2744888d) (leaf 0x2023f47c8f5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13165b27a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x5b036))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1c237c50861)) (.fork (leaf 0x14227c4b88f) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11c63126e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfa1c43684d) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1f23846c859)) (.fork (leaf 0x1b22644b895) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x152e9e28e)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0xf15db256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x110619268)) (leaf 0x16e2cc51893)) (.fork (leaf 0xee1bc33863) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x16a2744c895) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x142854)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c629c51883) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x127e48276)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21bc34831) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fa3746689d)) (.fork (leaf 0x11519b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x14e86c)) (leaf 0x1ae31c43847)) (.fork (leaf 0x14e25c47887) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x15a2ac5188b) (leaf 0xfa5ed25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(inc h 24 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 60 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 36 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 30 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 46 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 34 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x133836)) (leaf 0x1822c456891)) (.fork (leaf 0x1c61ac31823) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x2b9)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1a625c4a893) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x136e6627e)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0xf21d434859) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1d638c51863)) (.fork (leaf 0x1822844e891) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x12163b272)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1de1c43784f) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f636c6989b)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x14a864)) (leaf 0x19a31442845)) (.fork (leaf 0x14621441803) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22c454889) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x115623444)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xf21c434849) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x13225c49817) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x14968b288)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xc21741081d))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1ca2a452885) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12c6514a0)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x152874)) (leaf 0x1d63346584b)) (.fork (leaf 0x15226444809) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1f23d45a875)) (.fork (leaf 0x17a2b4558a5) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(start h 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 38 4 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 32 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 28 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 43 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 35 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x101dfc260)) (leaf 0x17a2c45688d)) (.fork (leaf 0xc217c2c821) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17def42a6)) (leaf 0x1ba3346588d)) (.fork (leaf 0x19623c45883) (leaf 0x1fa3ec5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x12de544a6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xf21d42a835) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x17a2744681d) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x117e2826c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf61b435863) (leaf 0x1181fb))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1b235c64899)) (.fork (leaf 0x16e2644b817) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x14ce9228a)) (leaf 0x1822f45c8a1)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x820e418829))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15229c51827) (leaf 0xee5d5254)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x10ce12422)) (leaf 0x1822c454831)) (.fork (leaf 0xda19431845) (leaf 0x1f23d46c8b9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e2384688c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x139e6c280)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1f21e42c839) (leaf 0x11221404805))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1da394718a5)) (.fork (leaf 0x1822844c821) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13a8c4)) (leaf 0x1822e45a899)) (.fork (leaf 0x10416f) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1762744d88b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x161ebc296)) (leaf 0x1151c5)) (.fork (leaf 0x3105209411021441004) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0xf7de825a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 23 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 58 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 35 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 29 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(bitC h 60 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 44 6 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 26 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 39 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(inc h 50 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x108e0a264)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x380400610bc17028020) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x15787e)) (leaf 0x1de3446788f)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13365f4bc)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x6604c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1c236450861)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x11e635270)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21bc3584f) (leaf 0x1fa3d4768dd))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1181d9)) (.fork (leaf 0x1b22644a889) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1546a1540)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1d22c4548a7) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x112e1e26a)) (leaf 0x1141b3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba35469895)) (.fork (leaf 0x1aa2d44c895) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x143856)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15229451885) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12964b494)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1e21c436869) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0xb212423845) (leaf 0x10f1dd)) (.fork (leaf 0x17a2744d895) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x16fed829e)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1922a444887) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x2023c474871)) (.fork (leaf 0x15a2ac4582b) (leaf 0xfbdf03de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 25 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 37 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 31 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 46 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 28 2 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 34 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 54 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x105603262)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc217428821) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1558fa)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15a24446885) (leaf 0x2023fc708df)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x130e5a27a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe1e43b857) (leaf 0x4e01c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1c237c688a1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xdb5af35c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11b62f26e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1c436865) (leaf 0x1fa3ec6e87d))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c236464899)) (.fork (leaf 0x1422644b895) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x14785e)) (leaf 0x20230458841)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16e29c43827) (leaf 0xf0dda256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x10f617268)) (leaf 0x1762dc59893)) (.fork (leaf 0xd219c31847) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1aa34c49853)) (.fork (leaf 0x13a25449885) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13ee764ea)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c62ac538a3) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x13b846)) (leaf 0x1f23045c899)) (.fork (leaf 0x1e21c43786d) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x168eca29a)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x14e23c43883) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e2b45582b) (leaf 0x12e82c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 24 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 36 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 30 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 27 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 40 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 52 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10ae0e264)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x2b5)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1622844888f) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x13f8ce)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0x1f21e43b859) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1d639c71863)) (.fork (leaf 0x1c22844e899) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x139842)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe1c43782f) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f636c698cb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15aeae55a)) (leaf 0x1aa33462885)) (.fork (leaf 0x14624c42883) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d22a452889) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x114e22442)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xe21a432829) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c69897)) (.fork (leaf 0x13225c49887) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x148689288)) (leaf 0x1171bf)) (.fork (leaf 0xfa1d43685d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2a452885) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12be5049e)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ba2f45089d) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x176ee62a2)) (leaf 0x1b63346584b)) (.fork (leaf 0x1922a448889) (leaf 0x1fa3b45e8ad))) (.fork (.fork (leaf 0x10815f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622b45588d) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 25 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(start h 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 48 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 43 4 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 35 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 56 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x103e00260)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1c21842f821) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1816fb2a8)) (leaf 0x1ba3346284d)) (.fork (leaf 0x15a23445885) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x12fe5827a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1d42a835) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1378be)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xde1ac3184b) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16e25c43817) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x14f69728c)) (leaf 0x2023045e841)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf21d41c835))) (.fork (.fork (leaf 0xc216424819) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16e2a453827) (leaf 0x12b8a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x10de14426)) (leaf 0x16e2d459833)) (.fork (leaf 0xca18c22825) (leaf 0x1f23a46c8b9))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1101d1)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x13be70280)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1101a1) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x125643274)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10c16f) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1656c3298)) (leaf 0x1ae32463887)) (.fork (leaf 0x3105209411822042882) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0xf8dea25a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 23 7 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 59 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 36 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 45 4 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 39 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 33 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 51 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x109e0c264)) (leaf 0x1622bc568a9)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x158880)) (leaf 0x1de37c6788f)) (.fork (leaf 0x19e2444780f) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1346614c0)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xf21dc3a839) (leaf 0x7e07c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1c22844f899) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11f637270)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe21bc3384f) (leaf 0x1fa3d45e87d))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1576a7290)) (leaf 0x19a32462845)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1d22a453829) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x113e2043e)) (leaf 0x17a2d459835)) (.fork (leaf 0xf21a433849) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10e195) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x145e84286)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1ec3683d) (leaf 0x820e410819))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1d239c648a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12a64d498)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe21a428831) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1422744a81d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1736df2a0)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1922a444885) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 25 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 37 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 31 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 47 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 28 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 42 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 62 [61, 54, 30] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 34 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 55 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x106e06262)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1c21842c821) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x1568fc)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15a27446885) (leaf 0x2023fc7e8fb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x13e84c)) (leaf 0x1822f45d83d)) (.fork (leaf 0xf21dc2b837) (leaf 0x60040))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023846e8a1)) (.fork (leaf 0x17e27c4d88f) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1388c0)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1da1c43684d) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f236464859)) (.fork (leaf 0x1b22844c897) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x15369f53c)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfe1dc3785f) (leaf 0xa213424845))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1131a7) (leaf 0xf1ddc256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11161b268)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xde19c31827) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x13a2644a815) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x14167b284)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c62ac51883) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x128649490)) (leaf 0x1f22e454839)) (.fork (leaf 0x1e21c437851) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1422744d88d) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x16c6d129c)) (leaf 0x1d232462889)) (.fork (leaf 0x18e29c47887) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x114a27)) (.fork (leaf 0x1762b45588b) (leaf 0xfadee3da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(inc h 24 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 46 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 27 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 41 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 34 3 (by decide))⟩,(up h 92 [84, 124, 28] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 53 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x10be10266)) (leaf 0x1822c456831)) (.fork (leaf 0x10a163) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2bd)) (leaf 0x1a233464891)) (.fork (leaf 0x1a625449883) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x137e6827e)) (leaf 0x1fa3045e89d)) (.fork (leaf 0xf21d42c839) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1822844e821) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12263d272)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1de1fc3786b) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x15e6b5294)) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x110a1f) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22c454829) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1368bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1d21e438869) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ae27c4c897) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x14585a)) (leaf 0x1822fc588a1)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x12ce524a2)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x13a2544681d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a6ed2a4)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1922a444809) (leaf 0x1fa3d45e8b5))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 26 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(start h 6 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 38 6 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 32 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(inc h 49 6 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(conC h 7 (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(prev h 35 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 57 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42671981099a8e38d2008c01102130934084c2550213006c084c24f02130924084cf270213032c084cf0702133c94084cf1102133c3c084ce8d02133a7c084ceaf02133afc084ced502133bbc084cecf02133b44084cec502133b1c084cebd02133ab4084ce9d02133a2c084ce8302133a14084c10904b71b9468b40cb8036032e12380cb84ae032e12680cb84aa032e12480cb849e032e01180cb8196096e07c825b9da6096e731825b9dda096e73c825b9e12096e746825b9dd2096e74f825b9d9e096e7578ebe8037006c12dc24f1d81006e00d825b84923ac200dc2550037006c7504255849a095612a8e90849b093412dc2571cf50936123824d849a39a2123c245048f091c72742459c8e091610d8e4881f33bdc07cc0f91de900460088245849e091612482458036091612a824584ae091612682459e16091678682459dea091677b82458046091677682458196091676982459d82091675882459d42091674882459cf6091673380f99cb603e66a88e5c81973bdc065cef501973b14065cd651d8d008e77b80239dea008e76d80239ada3b72008c02300230954008c01b0023093c008c2490023095c008c24700233bc4008cef300233b6c008cedd002303e4008ce7b00233a44008cea100233ac4008cec100233b4c008ced500233b14008cec700233afc008ceaf00233a7c008ce8d002339e4008c0110197393c065ce630197396c065ce5d0197032c122c6991a29004672380118022392207cc24d01f3091c07cce6701f339a407cce5d01f3393c07cc0f91c91008e1228023849e008e12480238036008e12a802384ae008e1268023848e008e12180239dae008e76c80239d8a008e76080239d62008e75080239d1e008e74880239d06008e73d80239cce008e73480239cb6008e72880238046096e7198e3884ab095c12ac2551cf9095e7388257843a39ca122c24f048b0914761424f9d6a093e0018eb6848b0924122c2451d6509267528249843e3a9a122c01b048b0914751401b84b6006e12a801b9d26006e74a801b9d06006e73e801b9ce2006e00d8e72848b0914124c25b1d2d09161248245848a3a02124c24f04930924737424f84ae093e1278e5884af097412bc2571c890976920825da47e38c212dc24504b7095473f4245849209161228e6c8493093c124c2491cad093e12b824f849e390a12bd23f04af48f47174255848a09561268e6a848b0924122c2451ca90926127824984923902127d23d049f48ec716424d848a09361238e52848b0924122c2451c7d092691d8249a47238aa123c245048f090c71e4245a472091691b8e28848748dc121d2351c4d09068fc82419a5247d2005c00b218508fe00590c0847b002c85f423b801642f211cc00b217508de85c800b9a4242da004c009001736ec0054235801208d66dc800a800f0024003cdb70015001600280079b66001a115c005045736c40034229800a08a66d78006844f0024113cd810015000e00280039ac2001a000c001000735740014225800208966ad800284470004111cd590005087e000821f9aae000a10ec001043b354c001421b8002086e6a78002843334ac10ccd231a79083e694820f9a4234ea105cd23041734ac69c42099a4208266948d3683ff2e6400541fd972e002a0fdcb93001507be5c8800a83d32e3400541e79716002a0f1cb61001507865af800a83bf2d7400541cf96b6002a0e2cb570015070e5aa800a837f2d4c00541bd969a002a0ddcb47001506e65a1800a836b2d0400541b3967e002a0d8cb3d001506be00581af966e00220d6c00b035b2cd400441ab801606ae598800883532ae400341a1956a001a0cdcaaf000d06565558006830f2aa4003417f94fa001a0bcca7b000d05de53c800682eb29dc003416d94ea001a0b3ca6d000d058e534800682af299c003415594c6001a0a9ca5f000d05465148002829f209c001414d904a000a0a5c823000505263af800a828f1d6c00541458eae002a0a1c755001504fe3a9800a827b1d4400541398e42000a09bc71d000504ce3238006825b1914003412b8c86001a093c63d000d049631d80068247000c091c6330001048600181218c5e000208fc60b000504763048002821f177c001410b8bba000a083c5db000503fe2ea800281fb174c00140f98ba2000a07ac48d001103ce245800881cb121c00440e388ca002206fc4610011035622e800881a7116c00440ad88b20022050c4550011026e2298008813311240044097888a002204ac4410011024e00480938876002a048c009012310e4005408f8012023e219800a811b0eac002408b874e0012044c3a50009021e1d18004810b0e6c002408386ea0012040c373000901fe1b7800480fb0db4002407586d60012039c367000901be1b2800480db0d8c002406b86b20012034c3570009019e002806786a2001a032c00500cb0d3c0034063800a018e1a6800680c30014030c34b000d017e002805f868e001a02dc32d000101460d78000809f06b4000404d83560002025c1a9000101260a98008808f05440044045829a0022021c14b001101060a48008807f051c004403d8132001201dc097000900e60488004806b023c0024021811a001200fc001003f0224001401d80d6000200dc0650001004e03080008023010c000400f807e0002006c0390001) (q (ReplayFast.packedGroup 6 0x34bc1e8c3b107a315342c54377865a0dde607837786ee34c21e7cd2f079f08041e7c2530b0d0f1e36283c781f60f1e1ac83c7845608221dec00708a105060a083bd8e6a03721dccd1707731b3c1dccac70e210ede25683b7894a083a1dac90f1a390eb656f83ad9a5e0eb61eb8d26875708a41d5c50106c10ea668c83a990260ea640e83a983d20d521bbc22b06ed0d76698835d8b560d761ae83a9895a083a07dc6cd01f703ec68e43a79a3e0e9e39a899a86ef0f841bb43a589fa0e966c484f887472f141d1c39b1a5d0e865fd839f8b0634ba1ceccf9073b34bc1cecd310737153c2c2438b8676109a1c0cd1f07031cf41c0cd0f13350bf617e8d2486eb1b4c1bac6d704150bfe68c82ff90260bfe40e82ff83d20bfe5dd821885f7349417dc2fb05ff369417f437392320dce4a689a286e30e3c692436f8a2234ba180c30106df314c1b7c1bf06df2dc410c436d87120db61be820886d7153c69743699a3e0da667c807392b6268a036cd3100db01b4039c0730b5d0d9e2c38d2e831f1e3c0c7c18f1a350d968bf8365800a46021b1c5e906c71d9c3e6435f8e8a0d7e469899a86bb16ac1aec0f50b5d0d6e62c8d2c86b32b1c1accad704150d5e6738d3086ab1f6410c4353953201da1a8cc5706a338746294077953a01de55180779a4a01de19e842280e301dc038c0711a650d3e547834f950a082a1a6c055069b17c46894085884a0216211808580fe02160428208868f11ec1a3434b82ea082a1a4caeb04150d1e19e84f6861b0c341a0c78d04310cfe5b6833f96ee0862199c29705090cc63ed83318fca0862197c5cb1a250cb660c832d98220cb668d832d8a5634c2195c54f0b0d0ca623e832988fe0c9e2fc87c2864b108c190c3c906430f0c190cd17063f189c693431d8ee60c763b2821886331d1418cc73d0633345418ccd17063301e418cc0a702210c5e2a8831798ee34c218ac5b11a610c4e11a820e86230e1c188c37b04110c3e2d78d30861b346c186c785061b212c454430b976a3462184cd1f06130a1c4cd430782760c164cd8d1e8607343468f43019a5a0c0662c83019c32315a179c3011a490bbe919924284ab09548a042ed84aa44fa175c25522790ba612a913a8197032c7ff42e781963ff216bc0cb1ff50b4e0658ff8859f032c7fb42cd81963fd2008c0111f1503260648f74859703247b942bd81923dc215cc0c91edd0ade0648f6c8447088c7a742b584463d32159c2231e950ac61118f48855f088c7a3401b80363cf2156c01b1e7502d605a8f1e855702d478e4247848e3b9a154c2471dc902be0578eca854f02bc764424f849e3aea152c24f1d7109261248eaa85470924754410982123a6a080c1011d110a7e0808e8684af095c73b429d84ae39d2122c2451c990a4e1228e4a8487090c71d4291848638e2147d2351c490a366958c2085173364145c4ad0517149c2d842899a620a261f082898b5e0a262d6828980e60a26269842c850f1d1c143c1311a290a164d18d1e850717a4141c5fb006f00dc68942818bca0a063418281939e178213fc0ab04ff02c413fc6af04ff17ac689427b9a5a09ee4608279981e315213bc42304ef01b4213426f8f0e09be3c8821884db3494136c2bf04db0cdc17b426b895609ae259820e84ab44d412ac001226d032e7f880cb844a3fca00dc0b500373c8c00dc01b0195093605e824d817e093668d824d84120936348824d8452082a05ac247016b02d412a401b816a006e00d8eee848f02bc123c2471d9902d612380b5849a3b42057cec5015f3b1c055c0ab015f345c057c65f015f19a4057cd15015f02bc68940ab816a02ae055826b9a2609ae3328d1484ab3bac12acf0304ab3c1412ac0231dc9091e1238255849e3af2123c24704ab092475642478212091e1238e9c82130404084c1091d15040674181019d0a01ee03d81019a2e04063148d1880f701ec080cd130203189468c4011819200460088f7681933da4064c2271ed5004600880c98036032612680c99eca03267a980c99eaa032613480c98202032678380c99dda032677780c99db6032676e80c99d9e032676280c99d8e032606482558d2e3452080c22302030044080c1090203091c080c24902030934080c24f02033d94080c26902033d9c080cf4f02030974080cf3b02033c84080c25502033a2c080ce9d02030404135cead04d73af476842699eaa09a67a982699dea09a66b98ef684bb3d5412ecf5304bb3ca412ecd7d1e5504060848101848e04061248101849e04067aa81019ea6040679081019e46040678781019e22040678181019dd6040612a81019d16040674e81019d5a040675e81019d9a040676281019d8e0406080825d8dba345a12acf1104ab3c3c12acf5504ab3d4c12ace8304ab3a1412ac10304ab1b7c68b4011844600460088f5084473d0c111c2231e8900460088255849a095600d82559e7e09567a082559e520956795825584aa0976767825d9dde0976065825d9e42096e787825b9aee3c42065c0cb1e0d095679582559e52095676282559ad23b1a00dc24d0037006c76a424d849a09561278ebe849b093412ac2491d5d0936123824d84aa3a7a008c1090021091e0848247849a3a32084c109048f095c73c4109848e042612281098486042673181099cca042672d81099cba042672681099c72) (ReplayFast.packedGroup 6 0x139608b84e5807a08021f4c3e91a61138676d84e18d0e3b7226fc35309bf2e04629409b89f2026e04d84f4817302e41b044dd9f1a13763c78f8e89071e2c69a447f88fe120e24184dd9a5a13765c18d2489b7352408a43c19a4e0f0650c83c19c1a285a1d9c3b307830f0410444d98b86344a1f4cc0f07d1131e69884c7888a0fa2090cd1f0243048468c42f385f20bce6a282f28957095c08043e999d234c21bfc38d08450b6e86282db9376431a0c3d0d7030f43640c3c2db030f0b946994137943604de4d68d128243378c090c98702432624090cd1d0243130c090c4ab02430c64090c1e9024307fc090c80102431fec090c9330243345c090cd2f02430f24090c13b024304dc090c4cd02430d14090c33d02433494090c33b0243349c090c4910243286c090c18702430554090c9ad024326bc090cae30243344c090cae502432b9c090c0b1024316f4090c5bf0243045c090cb0902431d3c090c0e7024303b4090c3e902431194090c22b02430f94090cb0502432c1c090c429024304841bfc37f098f0dec263c74d098f34b4263c477098f0584263c3cf098f1444263c35b098f303c263c2111a350fa669783e98a1e0fa61f484c7879e131e1b684c78622131e0b084c6899b345c266cd2f099b0f24266c427099b108c266c277099b0f74266c4cb099b3494266c4c9099b02dc266c50f099b0e1c266c389099b045c266c3cf099b34b4266cd15099b360c23b44c99a2e132623284c88997345c265c38509971284264c2090993028c08b44c39a32130e49e8d1e895712ac68f40359a2e00d61e48035884600d613b8035898600d66928035806a13261c384c98712131e69684c788ee345201acd17006b347401ac4650069130e68b84c38792130e68e84c3870a130e2508035822e00d6130803584ce00d62aa8035806a0822260c4b909830ec4260c3bf098311ec260c209097f0de421244b9884e12e621184b9870a11ea255cd1d09570c64255c1fb095707f4255cde30957261c255c97b0957345c255c48f095704ec255c4b909573464255c7e9095734bc255c54f09570994255c1cd095712ac68d44a7894e124225ecd1d097b075c25ec0e704cd12e60fe84b983f612e624784b99a3a12e614a84b99b3a12e668d84ab9a2e12ae2558d18896b0cf425ac4a1084512ae0fe84ab83f612ae24784ab8fd212ae69784ab879212ae2c384ab8b0a12ae28884ab8a1e12ae28184ab896a12ae69684ab884e12ae21484ab895612e626984b9867a12e62d984b99a4a12e619684b9953e3162259cd1d09671194259c4b3041112d668e84b587c212d623d84b588ca12ce0eb825e8963028c258c0b708f512be33c84af8d0a082a255cc0f19d90c6618c8d2e895302c421944a186f212861c28464893333ac698431983d20c660fd831983fe0c660fe831989420c6668c831989320c663f083199a3a0c6668f83199a2e0c6613a83199a320c66591831996560c66248831987860c666bf831996360c665968319863212a668984a9906612a624d84a9895212ae3b88812895325ec254c5850953153c24744a189423462253cd27094f372450f44a180f612866bf84a18fc2128619084a19a3a128624c84a19a2e128613a84a18866128668f84a18e8a12860548d14893f34c424fcc0f19d5126639e8d1e89232864693448f99ca34c2246c433091b02c468943759a2e0dd6114837580d60dd61ba81168917345c245c0a3091703a408b44898d62345222ac9a308ab378c4ce4297852e1152243c771090f17bc3e1448592a612164ad84859a3a12160e68d1a88fb126c23ec49d08fb0c7c409447b87b611ee1f0820888ef17e423bcb810f850ca623d832986523492143c28708ef0f2408b446581ce1196076820888c734b4231ca9908c70cb462c4461947a11865b38bea88bf346c22fc94d08bf22bc454445d9a3a1176130845d807a099222dc5851a5d11664f7845993f234d214bc29708b3255468e44578e6a115e1e4843285370a6c22bcd1f08ab257468d43af875e11561ed842c830303dc0c0c0fb041105f60be8181830234ca222c44508ab307c68d44539a2e114e03c811288a3064c107444f8e2e345a226cd15089b17e4226ca9d0d5d112e225844d8aba34c2225cc77089734bc225c5571a3911262fc87c48887110c224cd45006d111e62d8d2c888b0cb4222c5211a59110e68984438042110e01d802e8237046c68b44418d72345202acd1300ab008402ac03b00ab00dc02ac28300ab015468a443f98a634b221ec76f102510ee1318d1c887301ec21cc0790873105469344378bd21f0a18dcd31063733e418dcc0f0637256c67442bf857e0c6a21acd2d086b2dec62944338222345a17bc2f71a4910c668b84318e2610c66e9871688572f2c215cbc7043110765ea841d97b208621a0c7850681106641e899a882f26b42e144159a3210565d98415907a204a186cd1b061b0c3445443998732349213ccd2d04f333dc13c44138f12104e41787ca881f162c697440d8062344a1fec3fd22d90fe61fc91c688130ff48b7440387fa45c21ffc3f923910ff68b383fd845645a21fcd1c307f308d48e243558fc20d521fbc3db07ef0ec4214436586ca46121f9c365230d0fc61b2918887db465c1f6c3ed23310fbe8f183ef897247921f4c3bf06c10f5e2a6858487a3))) (q (q (ReplayFast.packedGroup 6 0x38668e80e19a3e038669780e1842e038620280e18a9e038669880e184a603862aa80e19b36038668d80e192fe038669680e1867a038669280e1953e038620d80e18822038619d80e19a4e03861a180e1866a03861a280e183fe03860fe80e19a2e038607084a981ce12a607584a981de12a61b684a99a2a12a65c084a98bf212a662984a998aa12a64f084a98a2212a619684a9981a12a666b84a9935212a62a284a98a6e12a63b784a980f612a650684a988ee12a608884a9957a12a60be84a9815612a610584a9841a12a633d86b2880b02cc202c067080b34b4202c33d080b3494202ca9f080b1014254cb8118a5101603384059a5e101620884058a2210162a08586842f02cc10bcd2d042f0cf410bcd25042f019c10bca9f042f101410bc1fb042f07f410bc31b042f256c10bc54f042f16b410bc49f042f134c10bcc59042f150410b449f865a127e607830e881f235c207c16b081f05841e5c83308ed0dbe862836f935e431a18cd0d70633436418cc9d50633272c69a42178a22085e03382178822160a033cd1900cf07fc033c1e900cf0d14033c33b00cf0cf4033cd2500cf019c10bc40f042f349c10bcd2f042f144410bc513042f02cc10bcd2d042f0c6410bc627042f124410bc3cb042f2b1c10bc429042f143c10bc8df042f34b410bcb81042f314c10bc447042f2a7410bc34f042f345410bc003042f11ec10bcd31042f303c10bc2131a3504ee3b787c280cf345c033c13b00cf103c033c0b300cf34b4033c33d00cf3494033c33b00cf0d14033c31900cf07a4033c1fb00cf07fc033c1fd00cf0dbc033c4a900cf1464033cd2f00cf019c10bc3cd042f04dc10bc50f042f10a410bc08b042f11ec10bc209042f0f9410bc49f042f346c10bc21709bf084c26fc4df1a29103e059840f9a5a103e19e840f9a4a103e19d840f9a4e103e1a2840f8632103e0f4840f83f6103e0ff840f83fa103e29d840f881e14fe254853f8a7e151e68b85478276151e1e685478a32151e2148547826e151e04585478a86151e68985478162151e08885479a32151e03d85478fc2151e50d85479a3a151e4d785478a8a151e4d485478172151e68d854788f6151e104854787ca127a2a2c0b10a8b07342a2c2010a8b084c2a2c2110a8b085c2a2c16b0a8b34542a2c4770a8b20cc68f45439a4a150e0f4854383fe150e16a8d188a7f14fc254c33b0953349c254c345095307a4254c1ff09531244254c4a7095334bc254c07b0953344c254c54109533464254c62709530c84254cd17095304ec254451984e2146229fc0b30a7f34b429fc1fb0a7f07f429fcd2f0a7f0eb429fc5410a7f161c29fcd190a7f1f8429fcd1d0a7f153c29fc5050a7f346c29fcd1f0a7f1cd429fc2131a29103e059840f9a5a103e19d840f9a4e103e18c840f8006103e29f840f80ce103e289840f9a5e103e1d6840f86b2103e214840f881e15061398518881f07ec207c1fd081f161c207cd19081f1f84207cd1d081f103c2a0c54f0a8312642a0caff1a61019e68b80678276019e1e6806780c2019e68e80678fc23462030cd1700c3019c030c06500c301842a0c271099114fe19d853f9a4e14fe1a2853f83d214fe0ff853f892214fe253853f9a5e14fe03d853f9a2614fe052853f9a3214fe3f0853f8c4e14fe190853f9a3a14fe68b853f84e614fe09d81108a7714ec29fcd2f0a7f14fc2a0c33b0a83349c2a0cd190a83189c29b453f867a14fe692853f867614fe1a2853f83d214fe0ff853f9a2e14fe09d853f879214fe298853f886614fe68c853f85aa14fe0588d128a7701ec29b440f865a103e60b840f981a103e68d840f9a62103e2a7840f852a103e207853b89a60c5229ccd1b0a7301fc29cc07d041914de090853783d214de2908d1e8a6b1dbc194452d9b2a1522295c8a71a3502ce0598d2e8a4314b468c42d59a4e0b564d682d58c46286a059c33d01673494059c33b0167349c059c345016707a4059c1ff016702cc16acd1305ab26b416aca1b05ab188c68c40b383fe02ce0f480b3868a02ce19d80b3867a02ce69280b38a5602ce68b80b3879202ce09d80b38a6202ce09b80b38a4202ce18c80b3885202ce05982d585aa14d668e85358fc2346216acd1705ab14d423240b39a2e02ce69380b3845202ce28080b381660b561b082d588660b5616a853780f6286a29ac1fb0a6b07f429ac3e50a6b0f8429ac4990a6b123c29acd310a6b380c29ac2151a3514ce3b78533902614ce4198d1e814f345c053c07b014f188c053c433014f029c689453184ea1462297cd190a5f189c296c833087914ae295852d84623452295c7351a3d14a6002820a8a43106c290c3870a431044290c37b0a430cf4290cd250a430cec290c3450a4307a4290c1ff0a431484294cd170a533464294c7e10a533474294c4650a5309c409b4527a406149e28d92048a430e4c290cd150a431cd468f41379a2e04de6938137822a04de08b813780f604de6a481368a3f48a491545199a3a14663f08d188a271cfc68f4509a406142619692048a0f47ec283c51123f9141618d8d1e88bf212422f426584ca347227fc6b31a2913ce1168d1485c308bc696418985c234ca090c12103131f8468c417b82f606260c4820e89e30dfc278c391087d13be69784ef9a2e13be2c384ef811213be10484e58146) (ReplayFast.packedGroup 6 0x92612482a682130424127424985260a92084c10904910a4e15182939d320a4e14f82939cbe0a72147c293051f0a3c71b43918722181e1ca8d248c0b144469742338466181646e8d148a6714cc68c44cb86f2132a22bc74708ad0a1e1438d1686030c04696427f815209fa053c627014d02e611480b8891b189c246437386e6347a1afc35f1a3d0a2e14d828a806300c4689452d8a5a34b222ac4551a3d0276001809c84c3098468e4159844e0562106c20d1a3516ae2d58d308c07268468f4601903634622fec8191a3117d640a8d188be3205c68c45ef934a347a2f3c99d1a3d178e4858d1c8bc3243468e42f985f234922efc7131a2d00be0178d128bbb228c68d45db98aa34b22eccc5d1a59175e4888d1c8bab22ac68d45d39152346a2e8c70f1a2d00060008a308503285c693421b84360a02126c0bb049917364f28d248b5b16b4698425f84be34722d9c5b31a61172e50d8d268b9327ac6924007800e2d3a146c267051915262a48d2c86a30d4469645c798ae34b22c4c5891a5d171640e8d188b871c4468b45c18e1a345a2dfc5cd1a2516f62e48d1281bb037468a45b98d5e345208bc1171a2d046608c8d1686c308a41b043238646349a089c1131a2d00b60168d12843f087c31c45b793d234922dac9e31a4907ee4f08d24839f07ec0e741d383a616d642c8d1a88cf0cec27a444b942a349a18bc44b062f0c5c68e432d96f20cb65b78218839f073c2894267865a099a112c23508cd06de11281b68b630f0c2d7c33b084516a627e85a9874a16a623f84368447088c73044df89be40122d3c4df200d169626f90088987130c82c45a18986416a2cfc4c320ad12a625490828b3b12a4842459b89524202236c46d2125165e23690948b2b11b48484445888a45821e6c3cd2321106e20d91be882310448e74405880a475a2c6c4df2015162e26f900c8b0f130c82e45858986417a2c1c4c320c1160625490868aff12a4844457d8952422a2bdc46d212d15e623690988aeb11148b14573888a45922b8c3cd232515ae1e691948acb106c8e04561882247422afc40523b1157626f900e8ab711b484d43438686486a00dc01b1f0d0cd619a9200842f085c904401180223e8a193c8cd064d146e3f4851b8fba0862196c51b065b0cb469645599a5e15661e985598a9e161a2abcd2d0aaf2a642abc8c118b1098e23282628aa314442a8c50318a5151e68b85478776151e07681168a871f142a1c13d0f850e565508395872a34522a0cb7d0a7f21143e1448d9a2e123603d848d8c46123229dc5e91a2514de2f985378bc634d2293c15f022114663e185198f9a14665b68513828a0862284c2ff1a4d141e69885058a9e3472245cd1909171dc4245c61f04b90ab6051820885231b0c148c6cb041509a668b826981ce09a6051811284bb204c68c42579a32095e3ec881a848b1abc122c489048b197425742439a2e090e2458243822e03c60788208820317a4080c2131a2903e61a088a8819b11ec69840c981f23bfa008c0110037032400dc2430037091c00dc0af0037093c00dc2490037042400dc1010037095c00dc2230037398400dce5d0037396c00dc01b019b17ec68a401b8486006e123801b815e006e127801b8492006e084801b8202006e12b801b8446006e730801b9cb6006e00d80cd9ec203367a980cd855203360668eda8487090c122c0b5048b006c122cf61048b09a477f42438036090e7b18243856a090e7b0824384ba3cda07cc0f90487008c121c2a91e0103e607c82438446090e730824384ae090e08082438212090e1248243849e090e057824380463b82111c2450447090c111c28f0447388c111ce2104470a44111ce330447350c71a401b8446006e00d82ad85560ab678882ad9e1e0ab615685059e5214166bb8f2a89bf346426fd00309bf20e480044c38986137e68a84df91ba4152261c23320a912a683e84a9898641fa236cd1f08db423c236c297211911168ad8445845245721e6c445079b345c1e6d18d079b0f348c54445a31a11161d6918a883746ec20dc007237910468e6841188fe472a202d1d3080b00248ea43438686101668e84059a5e101690b8405862e48521a1d2170687112c90a43358a0e34ba10bd203042f481410bc21704cf111469842178a12085e2938d2c83fb360c10041379702121a08ac20f022b0edc08ac46d09ed04460ea820081c3194c10540b3876e0c52033cd1700cf0454033c11100cf357c033c42300cf109c033c27700cf01ac033c08b041100ce1a28033867600ce19e80338066019e2a18d1280673464019c0b3006734b4019c1210067347c019c8d90067019c019c297006720cc4d1400f801e34ca018c0330063352401840678166019e03380e19a3203863f080e19a3a038668f80e19a5e03863f480e18836038620880e19a5a038619e80e19a4a038619d80e1868a03860f480e183f603860ff80e183fa03860708137842e04de6cd81378aaa04de2a78137826e099e13383358a0a0cd639a83359a360cd668a833583ba0db210bc0e1042f346410bc7e1042f347410bcd2f042f1fa410bc54104c1038607082178242085e68c82179a3e085e41989a281c33464070c7e101c33474070cd1f01c334bc070c21701c3346c070c0e1066b1cd419ac2131a29038605980e180ce038668c80e18fc2)) (q (ReplayFast.packedGroup 6 0xf8e19e83e38996108a0becd1b02fb0f8c0bec17d0a71193e23b8d24882f17ac20b463995fe18e2326c2090c9b0c44326c3e50851192e3b78d188c9310a4324c5910a91191e214864780fa1522322c385041107160e28d2c877b0f241dec54f077b34c41dec42b077b19141dec4a107790b0e161836089b710a426dcda3084d0ef619e8422858f0b1c1de42478e6a091e68b82478792091e3a3824789b6091a230c95308c333e414241c596f6071654e81c5838a1182322cd250c8b2dec322ca3d17d518866928621953a18866928621935a18865bd86218bd61882321c03d0c8700e41064641981619065b585da8c7f30542e3463d8fc2086231dc2c5041118e657c820a8c6f345c31bc3c90c6f0cf4033463181120822306d10b0c1b27dc8844491a1d6124687384918c1a18c20d4cd2703531a040d4c4af035334d40d4c1a90923066c248ca37092118d660584468c670cf4319c48109e918c68808631a1fa18c688b8631a22618c62c586138b0e184e8a68613a296184e30986318b3e18c68d785968c5f2534317c95b0a0d07160e285da8aa7152c2a9c5530c5b34c4316c9531a3918ae27c862b8b26109a314c95f0c53253c283437f867a0dfa312c44b0c4b172c312c1530c4b06541054621947a07ea2c1c47b0b070c442144397872e160e54d8d2c8807100c8884581a1ea4442261d0f522190abe86590dc82130424871429da196438a11dc2af047508de14e823689570abc11b42a7a04e0a9a149c293202d0ac61588fc289533ea47e1441185623f22204cfa91f9110167bf8f92849f3dfc7cc42238446093a124c249049d100e2c182b78b020426084823984720a7615b829d89860a76255829d89520a7614e82b988220ac62048287880a0a1e201828784460ae2123c735050d01de54c80768447091c15840af844602ba154c223055102d611180b48c2f088c30b45838446160a2c0c2230b01042611181088473088c11c42b784460ada261c223098512ae11184aa8953088c254429d84460a72208c223082110261118408880b088c20244038446100a15cc22305710ac611182b0866b088c19a43f984460fe2123c223048d158e5858694899f2f7c3cf43fb984e1e72150c2a107f505c615084ce8193158c0b840b5819202d230bc0c91e310aa61548616866b0cd478a43f987f23c52057c0af1e29185e0578f1a848f02bc12343438686488a10bd1e9042d166e8f5859a8b4347a42cd43f387e647822cbc59723c10f361e685a08b2b16542d04613879a4692307c5952349095688e82548b1b44742c6460da2361632305d0ef220915fe87791068017002c86a45658afe435216bc56505ad15d62b285748ac315842ba4609a04240da1ffd0212071032e7ea80ca802300447dd42b580223ee2155c2ab056902d605a83fe866b0cd477d40af815e3bea1fcc0af07f1169e913922a851f38cc14745a59c6a0a3a120ce330481167671a824087e30fc48ef436586ca16722d0c365234d167e1b291a085cf0b9c8ce459d85ce468a057c0af1dc1032605780c8866b02bc19a4343a4220d0a10bd1f3042d166e8f8821687e746d41f94597a3660fca1e6d151079916568a783cc84ab44cc12a458da2620952176d12f05d9162e89682ec85d744ac1754587a2520baa174d12705d1161689282e88b07160c87b45818b02437a2c1c58121b5042608490cc8b030424864400ba16a002a2bfd0b3001508fe858823e8afb42bc11f423da15a08f22bdd0ab047908ee854823a8af3429c11d42398af208e211bd0a30471042608482368af3042485242d7a0f60b5a2bad07905ad0b4e83b82d28ae741d416942cfa0e60b3a2b8d071059d0b3683782cc8ad741b416642b78ad60ada157d069056d042608482ae8ad704248354565a0a6160a2b0d0510b05157e82785848abb41342c2455ba092161a26fd0450b41130e26f84c2854f4104261410982120a9a26fd0430213042481244aba052042608490148953042480c40cb9fda032a152cfeb054911b67f482a485473f9c15144459fca0a8a14fcfe3053d106e7f0829e853b106c14e42939fba0a72084c1090525106e7ef810982123f02208cfc5021304247d344099f5604260848f90880b3e54084c1091ef9100e0848f8085973d7c16542bd9eba0af215cc4030571093e7ac82b882130424127440382123d6a15acf3905690ffe79b82b485673cd415943fd9e660aca158c3fd0561092679782b08213092408443fd9e6209261248f12848f092478b40c9848e0322154c2a9019109261248ef887f33bf4124c2491dbd0cd61248ee28447088c25542efa45e0bba147ce21051d0906711828e842f085c120c24106690fce1f9855e87e30fc420243f387e615821f8c3f108210fce1f983fe87e30fc41fc43f3a37215921f8d1b708350f361f8856a86cb0d942b842e785ce0f321f8c40307e10d961fe83f285cf0b9c1b24403880645f21fec3fd22f50b9e1739178880711b420143fd888a1022173c2e707f911b68ac8572888b455c2ba42e7a2aa111211bd0a1046d0b5e2be855a85a715fc2bc42cf8b0215ea166c59d0b2d0ade254846c855f1654157d0670b350a9e81f859e8197032c2ae42a585ce162a151c2d70b190a7e16985a4853b0b3c2d3429389be0a4e7ed82cc849f3d5c15b41099e5a0aba057c109015d) (ReplayFast.packedGroup 6 0x1274090cd190243349c090c48d024320cc090c7c302431f34090c25d024317f4090cb7902432dbc090c98b0243048428944cd935a09ea230c73508c3345c230c3c908c300d4230cd2d08c3140c1cf408d9a4a02362f5808d935a07ea01ac745006b1d1c01ac735006b345c01ac3c9006b00d4046cddd011b08bc046411f8846047e213811f81120c42046c37f011b3494046c477011b20cc68c40358e8e00d639a80359a2e00d61e48035806a023608f808d9a260236058808d9a320236219808d80f602360468461893a1186419825c811b1cd4046cd17011b047c046cd13011b1d1c046c745011b0f24046c0b1011b10cc046c079011b349c046c07b011b3464046c247011b00d4046c353011b3774046c461011b20cc04643e396d60f8a046cd17011b0f24046c0b1011b10cc046c079011b349c046c07b011b3464046c08d099b0974266cbbb099b0e7c266c511099b0524266cd25099b13342dbc39d0b6f34742dbc3a90b6f2dac2dbc5c70b6f30542d4c2111a3513361cf84cd970215420a4c4db02930cf40a4c42302930e940a4c1490cbd118668c84618e8e11863a284618e6a118668b8461879211861a984619bba1186419846188ee118612e84619a4a11865dd8461896a11861cf84619a3a11862888461875211865b684618f9611860f085c6823f00d408fc11f08c3126c230c49d08c33464230cd2708c3188c230c83304b90f8e5ba821884b3136c12cc33d04b3022412cc42304b309dc322421b9a2e086e051821b822e086e01e81fc823f1d1c08fc745023f1cd408fcd17023f0f2408fc353023f047c10dc21b04b3264c12cc1c104b309641f1c34507c70cec1f1c33d07c7349c1f1cd2507c726b41f1c5eb07c72e040fd427b815609ee05884d884b30d4c12cc4f504b318ac12cc47f04b334c412cc27b04b3084468d421b806a086e3a3821b8e6a086e68b821b8792086e1a9821b843609661a282598676096619e82599a4e09666928259935a096633882598bd609660fd8259886609665b5825996ea096603d825984b20f8e1ce83e38752347212cc74704b31cd412ccd1704b30f2412ccddd04b311cc12cc21b04b30cf412ccd2504b30cec12ccd2704b319c412cc43304b301ec12cc35304b317ac12cc34504b326b412cc1fb04b32dd412ccb6b04b3045c12cc11f04b300d412cc25907c714441f1c35b07c70ea41f1cd1d07c7153c1f1cd3107c7303c32b425983fa0966129825987523472125cd8b0cd9086e01a821b8e8e086e3a2821b8e6a086e68b821b8792086e1a9821b9bba086e2d4821b8846086e213821b84ee086e033821b8b26086e044821b80f6086e698821b99f2086e0a4821b9a4a086e320821b873e086e287821b8aa2086e264821b96ea05de1d48d1c8293132c0a4cd1d08c1047e01a811f823e05264198d18823f17a408fc745023f1cd408fcd17023f0f2408fcddd023f1d1c08fc477023f1f0c08fcd25023f2db408fcb77023f136c08fc637023f022408fc07b023f0f8c08fc3a91a3900d63a380358e8a00d639a80359a2e00d61e4803586a600d623980359bba00d64c58035931200d608f80359a2600d61238035816200d668c8035923200d668e80358a9e00d612c803584a600d612580359a6200d601a814983fa05262888149842205261ad8149981e346a08fc66f023f25ec08fc989023f262c08fc747023f1d1408fc735023f345c08fc3c9023f0d4c08fc473023f1d0408fcddd023f1cb408fc317023f05dc08fc49b023f346408fcd27023f246408fc623023f347408fc5fd023f153c08fc555023f0f8c08fc121023f34c408fcd25023f190408fc5eb023f26b408fc477023f077c08fc345023f0b5408fc1fb023f16dc08fc44b023f054408fc11f02932dd40a4c195029308640a4c7d10293052410dc145043734d410dc5cf0437086c07041df9a62077e26681df86ae077e60781df8422346a0bbc66f02ef26240bbc98b02ef1d1c0bbc73502ef345c0bbc3c902ef0d4c0bbcddd02ef199c0bbc34502ef0cec0bbc33d02ef349c0bbcd2502ef17ac0bbc9ad02ef077c0bbc1fb02ef16dc0bbcb7502ef0e7c0bbc51102ef0d6c0bbc1770ce719c4339c4330ce701ec339c5cb0ce7112c339c1950ce70384339c5cf0ce717f4339c1210ce7052410c40e18cc60382338c9ad0ce317ac338c0ab0ce302c4338c4d90ce3188c68c46678e8e199e3a286678e6a01a668b8069879201a621180698cce01a6034839e8cdf3774337c7470cdf1d14337c7350cdf345c337c3c90cdf0d4c337c98b0cdf1274337c39f0cdf1544337c50f0cdf199c337c33d0cdf2e0469246679a2e199e1e48667884e199e13b86678112199e26486679a32199e48c8d1c8c8f18bc142437b86f6191a239c4730ccf20cc68c41df9a4a077e69681df96d6077e2ed81df83be16d2325cbf70c972dd4325c9ab000d19063208d2c88e73464239c4730c97199c325c64b0cdf1cd4337cd170cdf0f24337c7470cdf126c337c49d0cdf349c337c48d04b911ce4998d1888d311a4239c473041d19b6142866d8c5e346a335d1970cd718e48cc4669a3ca19a620e91e2882f105c68946678e6a199e68b86678792199e0fc839e837f10fc0dfc1bf06b51996230865f8b2634c221acd2d086b2a7421a46578422346a01ac477006b00d432ac33d1a49)))) (q (q (ReplayFast.packedGroup 6 0xd668e80358a9e00d62aa803592f600d60188035907a00d669680359a1a00d623980358e8a00d639a80359a2e00d61e480359bba00d63a38035862e00d61cf803589d600d6211803583be00d6265864e806300c401acd2d006b08bc01ac745006b1d1c01ac735006b345c01ac3c9006b00c401acd2d006b0dfc01acd25006b11cc01ac503006b00d4035cddd00d717e4035cd1900d71dc4035c77300d71d94035c83300d71dd4035cd1300d700f4035c24700d702c4035c11f00d710cc035c20100d70cec035c07b00d7094c035cd8b00d7349c035cd1d00d7346c035c91900d71184035c32d00d70d043e2403d89ca345a018c031007b08bc01ec735007b345c01ec3c9007b00c401ec503007b00f41cf40318e8e00c63a280318e6a00c668b8031879200c61a98031806a00c623980318e8200c66ee80318e5a00c618b8031806201ae2b3806b893601ae24e806b9a3201ae693806b891a01ae01e806b82ca01ae10d806b84b201ae692806b824201ae035808d92fe02363f9808d9062023609b808d81560236058808d816e0236054808d9a2602362f5808d935a02363b5808d89fe0236197808d81fe02360a1808d868a0236046815185aa054622c83e28287109c0a1c27709dd04de0fe813780d204de68e813783a6175a035c73500d71d14035c74700d73774035c47300d700d4035cd1700d70f24035c35300d700c4035c56700d7126c035c49d00d73464035c03d00d70484035c21b00d70964035cd2500d70594035cd2700d71234035c74100d71cb4035c5f100d701ac09bc345026f04dc0a1cd1d028711840a1c2e1028705440a1c08d0287344c0a1c0b1028705240a1c1fd028726040a1cd8b0287074c0a1cd1b028730540a1c52b0287174c0a1c69d0287078c2da4137827e04de68b8137879204de2a7813780d204de6988137816204de67c81378c8204de6898137806604de3c0821880d71cd4035c74700d71d14035cd1700d70f24035c47300d7086c035cddd00d70c5c035c42300d7109c035c27700d70224035c20900d708a4035c06b026f045c09bc149026f07f409bc069026f260409bcd8b026f347409bcd1b026f074c09bc3b5026f1b5c09bc375026f12bc09bcc170a55048668b81218792048610d812184b20486692812182ca048618b81219316048648c81219a3a04862a781218aaa048669881218c82048603481218162048605b81219a26048626481218ed6048610881218f02048613b81218432048668d8121868a048618d812183de0b52034c3cf022d00f63a2803d8e6a00f668b803d879200f63a3803d88e600f624d803d9a4e00f668c803d891a00f62b3803d806a00f66ee803d8ee200f63b9803d8eca00f6419803d8eea00f6689803d848e00f6058803d840200f61e7803d807a01a66c580699a3a01a612c80699a3601a648c806988c201a66928069868201a61f18448806301a4018c03500631ed401840698e6a01a63a280698e8e01a66ee8069806201a609b8069806a01a668b8069879201a61a980698e8201a63968069862e01a60348121868a048619d81219a4e048609081439a32050e2468143837a050e28881438496050e2a881438b8e050e4c08143873a050e0a181bb982a16a20a1cd27028734740a1c461028734640a1c151028717c40a1c5d7028706ec0a1c1430431054669381519a4a054609f81518ffe05463ef81518fa6054610c8151935605460fd81518b9205462e581518bca05460a88d3488c33464230cba508c31f842f842e1827e0b863f083e284971d1c125c73504971d14125cddd049700c4125c13704972e046924243842207061b98d1a837b1cd40decd17037b0f241cf4149849607f2090c73502431d14090c74702433774090c031024304dc090cd250243345c090c3c902430d4c090cb81024101a601880698e8a01a639a80699a2e01a61e480699bba01a63a38069884e01a61d280698b2601a6698806980d205261b481498422346a09bcd17026f0f2409bc4db026f0cf409bc481026f022409bc069026f13d409bc1c1029100c6018813790663462018c74700631cd4018cd1700630f24018c353006300d4018cddd006300c409bcd25026f17e409bcb81026f1f1409bc543026f048409bc137037b0d140dec33b037b07ec0dec5b5037b349c0dec1bd0487078c121c21904873464121c48d04872e94121c39f048717c4121c55104871f84121c39d1a3904de6ee81378e8a04de39a81379a2e04de1e481378e8e04de1a98137806204de6928137970204de09081378bf204de3e28137806a04de18b8137884e04de13b8137811204de68c8137826e090e68982438162090e1cf82438a22090e28782438aa2090e2e382438992090e12182e193020b860f082e19a3a0b862f082e18fc20c72090c98b024315441cf4031806a00c63a280318e6a00c668b8031879200c66ee80318e8e00c626d8031867a00c612c8031884600c6051803180c200c608b80319a3a00c601d8031824200c668c80318ee200c63ba803185c200c617a803185e200c2170c4fd0cc904863a281218e8e048639a81219a2e04861e4812184b2048603081219a3a048648c8d18806b1d1401ac735006b345c01ac3c9006b377401ac747006b00d4090cd2d02430dfc090cd2502430b84090c461024317e4090c49b0243) (q (ReplayFast.packedGroup 6 0x83c1a4c46f1a490cde76d83378d163b72197c6cf065d09be13783378012063a198c29d066343fc198d1190663162c198c2af066343ec198d1150c250cbe0c0832f8d8a0cbe115820a86373054223430ba32e0c2e57a91988603073413242fd863a1f2a05fc0bf04110bce0c0843a85c70d04171cc150ba50b663cc82d883433e3c0d0c17b1f1901ae0d0806a85c3465c170d19905c30f74170c3e504110b663c9821885ab1f2c16acdc30f890b0e20d901a82671774099c1330ba50afe86282bf8582431a15dcb810ca9094e3c4848282eb346c0bacc1702eb05d42ee424b907e3462123cd17048f119408b41b99a5a06e612e81b9875206e65bb81b9837210fa121c2bb06c1086e1798d2481ff02a407f41ef9a2e07be30f81ef8cb21702037c2fd00df01bc17b41df9a4a077e30f81df8c4e077e68981df9a4e077e02b826c838b0a6c69841c19f7e070628d8fbc837b345c0dec91b037b0a44227409b867a026a0ddd1e5037709ac8f141b7a21606de88481b7811a06de4f88d34835325440d4c9610a0d06167c78185830a3e3206ac18901ab03540db41938a160b0a0c4c2d90311031e57783488187031c061c0c30411063e0c78450815b064c056c0ad0353038c0d4c7c5035317ec17c4177844e1072069c0d3041d016e06a805b80b613120b2c60102cb095c31e41519a5a05465fb815196ee10fa0a4cd2d02932db40a4c5db029307843e5413f8c3a04fe521821e82431854090c3310bf903fe05580ff816203fe29d85b881df3c44077c0ef1e1d0236885808d93fa442201fd0d9007f0b8c86b403d857e349a01ac03f08a100c601a8031845e00c6018803d9a3200f641e803d88e600f601a803d8a0600f63a2803d8e6a00f668b803d879200f63a0803d9bba00f63a3803d8e5a00f618b803d811a00f64c5803d930200f667d803d9a6200f61cf803d8a9a00f62a7803d861600f668e803d81fe00f6219803d80f600f612e803d8be200f63ba803d826e00f63b8803d8ee600f63f0803d8fa600f63ef803d807a04860a1812183a6048668981218b06048668d8121876a048603c8121845204861a081218352175207fc0a301ff02dc2c1408d9a320236239808d806a0236281808d806202363a2808d8e6a023668b808d879202366ee808d8e8e023609f808d82920236090808d81fe02362f4808d9a260236123808d8162023604681518402054648c815184a634720a4c031029334640a4c83d029311cc0a4c0350293140c0a4c7350293345c0a4cddd029304dc0a4c7710293344c0a4c247029302c40a4c2530293050c0a4cd1d038104fe018813f9a3204fe01a813f8a0604fe3a2813f8e6a04fe68b813f879204fe6ee813f8e8e04fe3ba813f824204fe07f813f8bf204fe1bf8d24824300c4090cd19024320f4090c03502431d14090c7350243345c090c3c902433774090c747024311dc090c37f1a4903fe42280ff862e03fe3e180ff8f9a03fe23f80ff96e603fe5bf80ff9a4a03fe1c680ff8a5a03fe2a480ff8c9203fe68d80ff9a6203fe31780ff8f0a03fe21584c6806b00c401ac735006b345c01ac3c9006b377401ac747006b34b401acd0d006b00d407fc12101ff346407fc83d01ff05dc07fc14901ff144407fc15101ff34c407fc16501ff2f1c07fc0ff027f344c09fc0b1027f10cc09fc07b027f01e409fcd27027f2ecc09fc5f1027f04fc0ddc3530601059618b8165863605961088d1a82a3153c0a8c2431a3905262398149806a05260bb814982ca052601881499a32052641e81498242052669681499a1a05263a281498e6a052668b8149879205266ee81498e8e052618b8149807a05260a481518162054605b81519a2605463b581518f0205460a881bb9a6206ee21581bb863606ee1088d1a82a334b40a8c47b02a3136c0a8c62102a105de01881779a3205de41e8177824205de01a81779a5a05de686817788e605de3a281778e6a05de68b8177879205de6ee81778e8e05de5be81778ee205de3b981778eca05de3ba81779a2605de1238177816205de219817780f605de03c81779a4e05de5d98177877a05de68e817788c205de18e8177838a05de692817782ee06ee28881bb8aa206ee22381bb8d5606ee0f087c482ef00f412c41518716349a0a1cd8b040104de3b881378eea04de689813781620802090c035024300c4090cd2d024311cc090cd1902432464090cd1d02433434090c7350243345c090c3c902433774090c74702432df4090c77102431dd4090cd1302430d4c090c247024302c4090c551079d03fe3b580ff8f0210aa035c12b069500d601880359a5a00d668680358e8a00d639a80359a2e00d61e480359bba00d63a380359a3200d641e8035806a01ae03580ff9a4e03fe07f81218a22048621a81219a4a048626d8121866e048604481218846048603381218722048627881218996048603d8121837e04865b8817681ff00c407fc74701ff1d1407fc73501ff345c07fc3c901ff01ac07fcd2701ff20f407fc0ff02430974090c07b02430cec03340ff89460e7a046c735011b345c046c439011b02c422b406b891a105201acd19006b00c401acd2d006b343401ac745006b1cd401acd17006b0f2401acddd006b1d1c01ac919006b347401ac061006b00d4035c51100d710d4035c2591a4900d668c80359232) (ReplayFast.packedGroup 6 0x16d687c85b5a1f616d62da90f28d33347c34cc8450d33343422a436f82ae0dbe1b78d268d2f1cd434bc65b0b8109c61388d168497092c68f46959a3e1a563a286959a3e1a564a686028d170b9c8d846879a5a1a1e5c0868791aa10fa14dcd3105370a6c18746859a3e1a1645c868592b6180a341c51b0bf9155e2ab8d2c8cfb092c18245eba02217ae0e990128b9b19f468b40f1816203c22dad0f10b6b120c157426ba22a09ae176826b8cfe09aa138c271048d13362e684cd9c1a16d2078cd1301e317ac078426b8c8209ae13584cda2961952078c0b101e3344c078c623099903a607480f08d030bb4340c6550d03452c33fc5870cff0bac33fc451221d04f609e867f828a180233ec1190cfb35d421943e583460c4a1eec3e507bb0f7433ec6390cfb000c104467b84e204da33bcd0d083119d668b86758e6a07ba01cc039041119ce19e8673871e108a338cd150ce3236c2dc45d98bb219c66fe85da8cdf0d1421140098012083a336cd310cdb344c336c0170cdb1694336c59d0cdb11ec336c01906b9199e8a58667a292199e1e6836489f33c4427ccf0f09f311cc27cc1811a390c4e0e083138c9e0c4a166c56b059b0b3427cd06509f30a9c27cc66509f103ee78880fb81f63c3a2f0d1ab0bc30fc48f340179a26005e2d28017802e167205dcedb017702ec76e42bd857a17820c5c18b041d19967df86658fc63ef232ad14d0cab0f3432ac59f0ca9197e0f0831c85a31f14168cde70f8d055e168815782ae344a32bc3cd0caf0ae432ad1af0b2d0b667c782d985b23e32092c5b9024b0494244464f9f7e193e7de81a78fc6069e0d38d1c8c933454324c4890c93375c27f4645802a344a22cc78908b31e2c22cc459068119068f6864187de168231ed0d90c7b274486b414d831e3e320a5c14b029b053430045298cf614a2315c47b0849188667d8d308c2f0c8424646138a3612ca307c59308b517fe1a087c68a531a24294c529018517ee22785fb8b8617ee69385fb8ca20d622fac6271a3114f61ac85c288cf126c233449d9702127615d82f6892324cc68c44499266346221cc05301b9104623f84118a7a10fa1c5cd1f07172354182436588720d961c5849c80bb0174224433187160cc621c8330857f0e2c15fc43909210ae621c8364856f0afc15bc05d056d08e615f823980ba08e2143c05d050f0afc15c40cb857e032e02e82868023004406540af80ba02ba154c05d05510cd602e833487f301741fc42cb80ba0b2e15f8410849f0afc127422380ba088a05ac0b50595179602e861688070afc201c05d0805165621c859482130afc084c05d02110f3621c83cc87e70e2c1f94405857e10122cbc38b0b2d0fc61c583f08bc710e4307459f8872167a173c43905cd0ac602e82b1857e0ac211bc05d046f0afc11b45e1857e3e0a2eac2bf1f09006e00d8fa08a8301642a0c0530a831f0c2a0c8db1a29066e46a8540825704ac0cdc19b0415174e4198d188b5f34bc2d7c4930b5f154c2c440d381ea034a262c5af1a5d038603d80e18c4603862628432818f344c063caeb018f2bbc063c0e1018f16fc063c4d9018f1aec063c9b7018f04b406345cf9a2a173e46d85bd9a2a16f632c85bc8b9334742e4c5e10b9337ec2f145bd8bd216e22ddc6271a31130e88584c393f64422163c54b041d0ad628682b588ea0b1a155c2670b8d096e2c2825b85d2076622884c283a707640e9c1d31a39004600d8011856a00467d280118022096e7c6825b9b0a3e3a05ac05d016b02d412dcf2b04b73ca412dc25b0555114688f845188a2448221cd17308730e448ba438ba3ba0e2e1b191da8037006c15fcf79057f0e2c7bd405d9cba017602e82bf9a4a0afe2ff8e5a80bb397402ec2bf00bb345402ec05d1cb50afe72e82bf8bf6396a008cf9f00210aae30b82aa82af0afc0abc4391a4905560ab815582aa13622dbc5e90b6f1dc43e145af8a060e7a2d4c953134d155e6078556893b0d9424ec3f3093b46bc24ed1b1093b46a424ec30b05cd0ce676d833981863b7201ec33900790d8e24e8d2e807b00f46934263a18a098e16490c6828f098c68e40c59a2603162f480c586c603160a385bc81830304062c0c5041100f603c803c8b070d8c689453b9a5e14ee1ea839e8a231dc43e6450b83463472059c0b31a6113e62548292878b0e441e244f5879201da006c00d1a650f161e285ae89e30cf427a44ef89f213be6d284fa89cb3c44272c6d31e1d132611383b6898f111c263ce1106b513161ea8d2688f30d0423cc8550ba510d668c84358bea10d66f385f087c711e421a43bd877a1f2a093c5c1024f049c2e140079372001a186c3e30619128e8f284a382ee478a135d14504d70d148a1417782ee09aa241d0d90907368486b42d1a18a0b4616890c68893185c224cf1108933c3c224c6cf089111ce78884738d9a3c3a161c56b05873f1c161c2c309bd11c67c7847184de3e32161c2c3205502f676d80bd817a3b72224cef708930aa4224c4491db5114688584519b4e4422224cef708933454224c2a90893185c224cedd08933c3c224c0fb049910e686284399366431a21ac471041d10ae5b4842b96e6086216fd0d905bf0b7c86b43e39162346a1decdcf0f990936345824c848309041dec5bb051d0e2e3ba8d1886eb1f241bacdeb0f850d2e189851a8693))) (q (q (ReplayFast.packedGroup 6 0x6c131c4dd1f35055e1b781579a4a055e0ab826384c6349a35ac47b09b518ee1cd8d2e816b02d416dcf5505b7027c7a9405580b2015602a82db8c7600b2131c2db04c7098c6894667a1fa199e8708667a232199e87c866784aa09aa320c0ab0401169632083428b3b349c2ced11f0b3b130c33340198b4a006600c859c8d671b5c68e45ff865a17fa358cfd70889120e8758483a202120e8818483a1e2120e24190e48bc3167c2f0c2e70bc346bc2f046af81da1abe23d86af84121ab628b830e8b37166c697432796fe0c9e41b83278ede0c9a156c0b705591aae11482088d4f124c353c497041d199e32f8667853a199e8a68667a1fe199e2da8667a226199e88786678b0e199e2c286668cbf451432fc3452285183e45c85ee8bb3183c27e41758f8605d632f82d0826705d4099c1330415132669684c9917613220b5c16b1a3110c668b84318b8210c62ec8430873343841ccc587073343fc889439588620e562e0839581ee0f1a191c39507310b0e68e82c3a0c60b0e33282c285830b0419143b5862e0ed62a783b48d433474350cc0f0d4334c4350c54f0d4310ec350c039093d1a7e54c843e8d3b00c468a464b86fa13ba324c54b0c93124c22d463186c6116a26ac4d50b59185e1c88617885a185e2148617867a185e09786179a4a185e54e8d148beb15342fac3b108b5024e6988093812617d62a580b28bb32b5c14845d59776192a01bc363006f126c01bc521006f17d4693402f806e00be6a2802e83d309740f4c1e90b89131e2638d2c863734b418dcb6d0635174668b85d1867a17461e485d1885e174601c81168b770cf42ddc38f0b770f242114039811600e603f80388adb111c2b6c8950f9514ee04f853b84960c12284c6731a4913be1f08428899334b4264cc0f099333e41ad41ad88fe06b619f81ad899213f20d5c1ab035b06b4277cd1909df0c84277c3c30a11134e2d984d388b6134e2698426838b34bc0e2c54d038b0ec41b341918496064618281918bde064670581c4831706440c5448f899a349223ac2711a390dce45d8372883b0e241b043e390660f8e46a828480fb0edc03ec0b300fb01f42d643ad871a0eb61c983ad9a4a0eb62fc8d1483070eb40c1c1831a2d0e8603e863082b7056c1f143719a320dc63138414861b3474186c27306cd0bfe1d682ff86420bfe1e485c0845743cc115c48321e105166978145893614ea098cd2f02630f0c1cf409b87221922035c06b013734b404dc605013503d62e280f5828a0bfa071cd1901c7185c12e409f8262027e0718d14813708c404dcd1f013716ac68a406b8c0a01ae68f806b8b5601ae68a806b826201ae697806b90fe01ae035809b8e7a026e68b809b84fa026e054809b8792026e1d0809b8866026e1b1809b80f61482035c60500d721fc035c06b013734bc04dcd190137026c04fc321013f07b404fc69d0b11026e0f6836680d71814035cd1f00d716ac035cd1500d734bc035c5d500d70f24035c3c300d70efc035c3b100d7345c035c3ad00d701ac04dc09b013f18bc04fc2131a35026e68f809b8e76026e395809b9a4e026e697809b862e026e302809b8b56026e68a809b97f2026e5fb809b9106026e43a809b90ee026e43f809b88aa026e61d809b99f2026e616809b9a62026e2a7809b9a3a026e1da809b8bae026e148809b8d96026e36f809b8456026e104809b813e026e04d80f58f8603d63e580f5869a03d610980f59a3603d629580f5861a03d622c80f5849a03d60f480f5828203d61e08370813708b468a406b8baa01ae697806b879201ae68b806b878601ae693806b9a3e01ae441806b90fe01ae2dd806b882a01ae125806b9a3e01ae4c9806b92fe01ae2ea806b9a5e01ae1e4806b9a2e01ae1d6806b8ada01ae1df806b878601ae18b806b8c0a01ae2d5806b9a2a01ae098806b97f201ae5fb806b80d6026e692809b89de026e278809b813603d61c780f5867a03d607a841d88ea1076212841d841e10762c9841d844e1076698841d883a123e1ee848e80d72e04035c88500d721fc035cd1700d7349c035c5bb00d71744035cd1f00d7264c035c97f00d7345c035cd2f00d70c5c035c60500d716ac035cd1500d72fe4035c87500d721dc035c5d900d73474035c54f00d734c4035c69f00d70d5c035c06b0d43084c295469f9a2a1a7e607869f8426346a2eccd150bb30a442ecca850bb3176434fcc170d3f084c68d45d99a2a176611885d88bab07b42eac6050bab347c2eac5ab0bab34bc2eac87f0bab0e842eac5d50d3f1a7c350c49b0d43349c350c6271a3118b62a6862d8aaa18b234fc87f0d3f0e8434ec3630d3b148468f45d586c6175668a85d58262175668f85d59a2e175605485d58866175603d85208b5734bc2d5c7350b57345c2d5c3c90b5709f42d5c03106cd038630f80e08b370f241b342c78b560b1e2d682c78a4a0b1a1f8c3f10b35006e00d8fb687b3006c7da40b5816a175205ecedb017b3b7405ec0bd07b3093468d416b8f0605ae0b58d1283070f6469741318262060e68b81838e7e347a071c7471a3d02b60c180ac81ab038c06a417d87be05f2070c0e11a2d05960b28d1886f70dec69641218242346234bc6971a2d127623f849c8cef19dc68f42b5892e0ad209bc76f026d0f2e46b83ca8823181420845d98bb234b2120c2411a25) (ReplayFast.packedGroup 6 0xb6687802d9bb200b632d802d815600b61b1802d892e00b6357802d886600b6097802d829e00b60fc802d815600b6330802d844200b6697802d879200b6324802d9a3e00b6248802d8d5e00b632d802d823600b668c802d8ede00b6419802d82f600b60ae802d867a00b6300802d9a5a00b6689802d86ce00b61b5802d9a3a00b612b802d8fc200b619f802d8a8200b60f9802c82bb0cf40aecd1302bb015c0aec15d005905ee0fc81c4805b344c016c03b005b00b40bdc2c502cb08240b2c47b02cb0de4216414f9a3e053e68c814f9066053e2f7814f852e053e3b7814f8c02053e0a781659a4a05962fc8165879605965c08165953a05962ea8165827205962448165899a05963e78165821605964498165827a05960bd816583c605960b283fb8f360fee4b983fb87f625d236dc12f0b7517563bf85d48d87125c361cd310d871a9c361c5250165065e13e8d2e82bb065c0aec15d02290f6614e83d9a1fe0f6616d83d9a2320f6200cc0191a2519566928655890619568f6865587de19562d08655a1ce195615f86558c7a1b0a13ac87d04e90f6612a83d884eb09d468c45019c1617ba13acd2f04eb0f2413acd1f04eb376413ac2750a0320cc280c6310a0317bc280c5010cab347432acd1f0cab253432ac2151a3518c6055863188ae18c601886318c621aba280cd2f0a030f24280cd1f0a03196c280c0ab0a030a5c280ce0b0a0334c4280c3a30a03153c280c6af0a030d9c280c11b0a03140432a44d583221352196c147065b0124130427584fa34ba087c76f021f3494087c275021f3474087c521021f1804087c257021f1854087c531021f1f4c087c32d021f1f3c087c4cd021f078c087c10f0db7059436dcd350db726ac0fdca3303f51b666ea85c488df11bc10543038606346a361c60d04151ade10a8d1a8d67161436645a58b4a147a09ccd1f02731cb409cc5ef027304e424446678af61afa060cd25018343c4060c319018118f6692863da1e218f631e86668a6b3c4429ac0e91e1d030687e86b6813b030404e40978af6025e2bc80978d7e025e369809686630cc429ac29d0a6b08ac29ad0ff0d6506967df81a59f7a06960d285348d13106c36b465f815e0922304c4b907cb3efc1f2c3e51f7917ae76d85eb8d123b722dac5790da516766ce85b28a6b067c6994533906614d208dc11b0a6735ec08944af89520a4a21fd10b057d00be0178d12887b15c421ed101087b15ec21ec6bf21d50886110843d84fa34ba181c20b060712bc181cc1d0a55088611083039a5a0c0e181843d9a5e10f61e4843d9bb210f632d843d815610f621e843f9a3210fe5d9843f8d8610fe219843f80f614ca21ecd2f087b0f2421ec221087b34b421ecdd9087b21ec21ecd19087b1b0c21ecb7d087b0d4c21f4221844210f603d843d9a3210f65d9843d90fa10f641b843c82af055c2ce42c38bd60b0a16dc1570b690af616d82bc859b17ac166433182ae0cc632f8330856f17ac15bc2db056f055c15b42398bd608e616d8238850f0b6c14340cb85b6032a165c2db0595088e16d822284930b6c124400b82ae002a201c157080717ac201c2db08050abe0ab82ae8b2b197c2ca41098bd6042616d8108853b055c14e45e38cbe178a158c2db056108de2f5823785b608da2b2c1570ac90a4e2f5829280230044304c5eb0c110ffe2f583ff80220ffa36bc5eb20351b4e0ab90ce8d9b197c8a4401b80363f3a05ac0b51f391b2e00d8fd08d9317ac80e46c78bd6407a35fc15721a1139e0ab90d28893197c8a544198cbe4532193c0b51f35088620c82218d7e08866ec82218cb6088605582219a5e08861e482218866088604f82218606088668f822199f608866fc82219a6208862a782219a3a088648b82218bde088631782219a36088611083279a320c9e19384499a4a11261c684498a0611261cf844989ce14b220cc6bf083334bc20cc419089300c468f44199a3e106668c84199bb2106622484188d87347c361c9330d8720f418346c1a1fa1b0687086b3a2321a02237cf1108df03bc35944438a2a110e23785488077344c01dc03b08851afe69786bf87921afe0fc83668d5f01ec29046559a62195607386ae8c8f3b6c0574097a1d6025e2bf82be80870d9c021c09708b501060208043808609921ccc6471a3d0afe32f82bfa1d60afe87382bfa2060afe88b82bf8b160afe12a82bf8caa0afe15f8399a2960e6611583988d771a1c35dca951a590e6e1cd8d2e8d730a5c2f3414d829a3e3a35bd0e10d0343e41ecc65f07b1096e2c0825a897f070468c44b9816a12e616d84b98bd612e60ab84b98cbe12e67cd84b99f6212e67e584b9888a12e680e84b9a05e12e62ad84b9855212e61fe84b9857a12e67cb84b99f5a12e67e384b9883612e680d84b9a05612e626f84b9859e12e62bd84b9a1a212e668e84b9a0ca12e607784b98ad612e605784b98af212e612484b9a19e12e620284b9a1ce12e625484b9a1fa12e614984b9a23212e615384b984aa12e625584b9853a12e687c83d9a22a1a021d9cd1d0767075c1d9cd1d0767039c21d436f86de0ece1d984b886df0f8425f426389c2098e19c8d1a830b34640c2c3a9030b375430040f981f2346a008c01b00233f5c008401b816a006e00d81859f36061613181859a3606161ec8185830a3e92131c0b504c7)) (q (ReplayFast.packedGroup 6 0x2d47d8424f864e3ec2124c249049d088e1118404847708ec36942ed85da1062175c2eb089108fe11f84e6847b08f435f42a5854a1b1a236c46d0d8d0a8e15186c8888b111436440e99a2e03a6074811680ab01546894395872a345a163c2c71a6104e609c8d1480fb01f4698437386e6347a299c8c70a65069648c81a48887110c69643e38bea34ba0e3c3e31a3d015e02b854082df05ac0b7411b8496071a01dc11b1a2d0086010803a856b05a415a458b9a4a162e879858b85be1b022c3d1970b0f0f748cc4585a202161624190f288b3349c22cc45905a915f64ad85cc86cb19a41b2c21906cb0d942d0457b83a60802272c58b083112462be84e6834b234c0d2446f9372112a1fccfd707f334641fcc2c307f30b341fcc0ef09210cd6787833589ca11ba011c3350047008c1fc44518426345212ac58d04ab0954228c451222d09fe54e827e866f0cdc2bdc20b0af73b6c2bdc6911db915e61098d1a80e701cc68f443d858a0bda14ec29d087b0b6c21ed0ff087b445421ed10f087b19fc21ec585087b112421ec6cd0bc101ce45b807283cf079c21ecba5087b442c21ed121057d106e68c841b8be2106e6e3860088072afc201cacb04150ff603d8682879b12e41e6c55b08790af62f282bd87fa0af615e83cd9f2e0f3612783cd9f1a0f3612483cd8406191a1b2c4c3057d0d7e44c8d1a84b71d1412dc58706bd090600d824188da09063638241a066090600882418aba090616b82418aca090619382418bca09061fe8241857a09067cb82419f6609067e58241888a09063648241a05e09062ad82418ae209062bd82418d7e090687582418afe09067d682419f8e090620d82418dae0906815824189be09062b582418af209063698241a1ce090615f8241a20609061ec8241895609061538241852609062548241880a09061248241815e090676d82419dba090634682418d1e06da049c0af012508ae1b0824682af02bc0abc24902af10140abc4a902af0a4c0abd11f02af347c0abc8d502af42740abc2a702af12ac0abc29d02af43fc0abc2db02af44640abc5a902af44540abc67f02af10640abc15704571124115c5d504570f34115c36504570904115c6cd0457096c115c585045708ac20145d58432175619f86348b9b084c68d44a79a4e129e88f845688b31164253437984920de22d4c58b0b530bb42d4c4512225096e20c825b856e096e084825ba1f6096e88a825b8cfe096e12d85a9889216a636686568613347c184c09f06130c242c3ce050bcd14a61fe82bc87e334b41f8c8bb07e1133669284cda0c6133619384cd9f62133636584cd9a3a133633284cd9f96133615284cd8d8e133681984cd8aba13362b984cd8afa133627384cd855213361fe84cd857a13367cb84cd9f5a13367e384cd8546133636484cda05e13362ad84cd8ae213362bd84cd8d7e133624184cd802213362b084cd8aca133687884cd8c16133616184cd8af2133636984cda1ce13361ec84cda1fa133625584cda232133615384cd84aa133614984cd8952133620284cd8492133605784cd9e22133678784cd8daa133636880c0895f1f9c69a44918cbe101222bc60d057d0fee79584b88347068c10743f1981e131a1d5c8330bdd024e12483aa811f023c049417b9a3a05ee14a817a875712ac1bcc40506f312bc15342b3857a0ace1fe82b385660de6795837988e602ba0c2c1851a310dae2c38448865b0924202402d805a0cb6693832d865a0dae0fc8144865b09f469742e58ede0f2a165d0e922010a7e698829f8a9e1ab20d2c745034b20cc0d242759a3e09d63a2827599fa1a1201ec03d1a4d088676d82218a523b720bdcd1d02f705ec0a341dd982e171a0c2c3550309069667e85a8832f0d8c22d417b83ba0822024c2610093012421d415d864e05767d8815d8d960576154815d87fa057615e815d9f2e05767d6815d9f9a0576152815d8d8e0576819815d8aba0576358815d8d920576817815d8ab60576169815d8afa0576273815d85960576143815d853e057636b815da056057626f815d859e05762bd815d8d7e0576875815da20205762b5815d8af20576369815da1ce057687e815da23205762c5815d88320576008815d85ae05762b2815d8c1605762c6815d85260576153815d89560576198815d853a057616d815da22a05762c3815d889205762cf815da35e05761f8815da3560576173815d8d9a057612d815d855e057615b815da1b2057686b815d85ca06920a7c3ab08c9046636c8600821f3474087c4650659022e038802e805b347c016cd2f005b3764016c3c9005b00b4045c08b021f043c08cc45b023300c408cc119029f0c140a7c9331a31046668f811990663462087c27d1a5d022e016808b8442022e697808b8792022e68f808b9bb2022e32d808b8cc2022e055808b86c6022e24b808b8926022e68c808b9266022e357808b8a42022e3b7808b9066022e30e808b8c02022e1af808b860a022e183808b850a022e352808b8d46022e22b808b8e5a022e2e6808b8232022e087808b8a62022e68e808b86fe022e26d808b92a6022e696808b82a2022e045814f9a62053e0ae8518805b34bc016c3c9005b065c016c02d029f07e41cf402d9a5e00b668f802d879200b613a802d9a5a00b667c802d9a6200b6248802d832e00b6318802d8c92) (ReplayFast.packedGroup 6 0x2fe05f81339066346205fcd2f017f01fc05fca99017f02fc099c3d70267346c099c44902673464099c1a502673474099c1cd0267236c099c74502671ae4099c50302671814099c55102672ddc099c50d02670204099c0ff02670bac099cd250267118c099c4110267143c099c27d026709e4099c2470267151c099c33d0267132c099c5d1026710bc099c20d026701d4099c26f0267086c099c2f90267344c099c5ed0a2102fe05f81339066346205fc0bf01bb34bc06ecd3101bb347406ec54f01bb01fc06ec74501bb236c06ec60501bb140c06ec46301bb143c06ec27d01bb16a42f340bf80fe02fe46d825a81030f24697407f9a2a01fe097807f9a3e01fe03f80819066346203fc39700ff346403fcd2f00ff09f403fc07f01033454040c0bf010315f4040c08101bb2ddc06ecdef01bb02a406ec5e701bb0a1406ec45501bb0e0c06ec0dd02672464099c117026710cc099c14502670d9c099c36302673474099c3cf026701ec099c3170267084c099c16b026717f4099cd1b026708c4099cc0f02670fa4099c3570267073c099cb1502672c5c099cb0f02672bac099c13302c7058c1ad4397879234ba1c1cd2f070709f41cf42fb9a360bee23c8218817f34bc05fc081017f37bc05fcb6d017f02fc17dc07f05f72ddc17dcd1905f70f2417dcd3105f7345417dc0a905f709f417dc27905f710cc17dc07b05f70bec1c1cd1d0707153c1b342fb9a320bee1b982fb9c0a0bee68d82fb87520b560b58142817f34c405fc07f017f020405fcdef017f34bc05fc27d017f346405fc0bf01bb0a1406ec91901bb14141b340bf879234ba03fcd1500ff01fc05fc0bf01bb256c06ec2131a3502fe69780bf810202fe03f80bf9bde02fe2f380bf88a202fe68d80bf964e0f5a03fc0bf00ff0a5c03fcd3100ff346403fcd2f00ff143c03fc50d00ff020403fcb8100ff349403fcb7700ff2db403fcdef00ff345403fc0a900ff09f403fc27900ff0f2403fc43300ff01ec03fc2d500ff347403fc54f00ff091c03fc38300ff01fc06ec07d01bb037417dc1d505f7014c17dc26505f7344c17dc51b05f71dc417dc5fd05f70d8c1cd42d59a320b5668a82d586e60b561098d1a84f324e41c040bf9a6202fe04080bf9a3202fe69780bf8a1e02fe5c080bf9a4a02fe6f780bf9a2a02fe05480bf84fa02fe14280bf88aa02fe48c80bf9a3a02fe1e480bf848e02fe03080bf870602fe23d80bf867a10ba041cedb01073b74041c0bb017d020668a8081825e020668f80818102020e4198d1881030f54040cd1f010308cc040cd15010302a4040c449010334bc040c27d01033464040c5970103020c040cd1b01030dcc040cd1d010309e4040ca9501030bec040c08105ab18bc1b34081872e020668f80818bce020622a80818e6202063a48081963a02065928081822e02062198081873e020616a8081879e02061b180819a2602060408439804e02e217dca9505f70dcc17dcd1d05f7349c17dcd1f05f7181417dc50305f7143c17dc44705f7303c17dcd3105f70e8c17dc08105f70a5c17dc56d05f71dc421c40819a4a02061cb80819a2a02066938081814e020668f80818bce020622a80818e6202063a48081963a0206592808184e2020616a808188960206689808185920206029808185f6020604080dc84f30dcc13ccd1d04f334bc13cc27d04f3154413cc36704f3153c13ccd3104f308c413c40838426345203fc07f0107020c14d42d59a4e0b5616a845988b211be3c6846f977611be5d282b888b3349c22cc0e108b311bc22c44398872344a2cbc3c91a5d058e0b1844a87ab347c1eac3d50b2f20cc68c43d59a5e0f5624d83d587aa165e119859784fa165e68c85978b2e167668d859d86e6167668e859d828a1676302859d8a061676223859d981e1676698839a8b2f084c68a44c98992346221ccd150873084c21ccd1b087308c421cc8d50873181421cc50f0873154421cc1e508731aec21cc44708730e5c21cc6a1087310e469244498b3a112668e84498892165e2cb85a59182169669785a59a32169613a85a59a6216962a785a59a5e169613e85a58b4a17362ea836684eb347c13ac74504eb09d42e6c95b0b9917561e48d2e8b4b34bc2d2c27d0b4b11242d2c5970b4b23042d2c59d0b4b18142d2c5030b4b118c2d2c5570b4b34742d2cd310b4b16942eacd190bab153c2eac50f0bab347c2eac5a90bab180c2e6cdf30bcd16a669885a9852e16a614d85a9876611ea2d2c7451a3d1676224859d8b2e1676460859d9a32167668f859d92321a522cbc2111a350bae5c082ea89930974264cdf10bf911b61b5846c889308b468a43d78c0a0f5e28184c8836b06d468c438b87760f5a1aec833071506d612e81b58be206d60da835485fb1694698429d89560a72157cd25055f43cc157c2df055f0abc2c042eb9a5a0bae46d869e85d334c4174c3b705d316741ae42b986820bf20ecc2eb03b311240ecd1af03b30ae40ecc6b303b3076417445838946160e334858382d2160e3c285828b2b07542344397872e181a2c6c0a90b1b03fc68a44e7876e139e273820e8a830a5c2f344e788d613da236c59f08db1acc236c68b08d90fce2ca83f288db178c1f944498b2a165a20cc5e30b2d0ba617486cc854b1b2c152401b803611b2202c6cb08d902d605a8fb2864f))))) (q (q (q (ReplayFast.packedGroup 6 0x854012cd1b004b08c4012cd15004b347c012c233004b0094027cd2f009f140c027c27d009f1504027c5e7009f096c027c95b009f18bc027cd31009f0ecc027c0dd009f0d9c027c3bb009f0f4c027c209009f01b4027c517009f1524027c4d1062900f6693803d893600f2012c025009f0004027cd2d009f08c468a40018002013e68c804f9066347a012c7451a3d00066978001820a000624d8001a23e000669380019fae000668c8001892e00061b18001809e0006224800180fe000646d8001953200067d2800184fa00061778001a046000600880019a3e000684e8001817e000613c80018e8a000668e8001a0ca000690f80019e56000607f80018bce00060778001852e00062f280018a5200061938001880a000681980018aea00062b2800180820006185800184ea00062be800192be0006242800192c2000668d8001a07a000677a8001826e000610a80018aba000615e800188ee00060a48001a41600062b980019f5a00066928001a1e6000624880019f9a00063058001888a000681780018ab600062b880018cce00068758001a202000612a8001804a00065be800196ee00068f68001838200062518001824200067e380018d120006815800189be00062b580018b6a00068738001a1fa000688c800189ca0006000806f8a4e01be353806f807e01be1e4806fa1c201be1b3806fa1f201be2a7806fa22a01be2d3806f86d601be1a1806f8b3e01be2d0806f87e601be8d8806f85ce01be359806fa21e01be885806fa21201be4f8806f8a6e01be244806f8f9a01be09f806f820e06da000cd190003236c000ca990003344c000c5e90003188c0004025804a01be03f806f889201be46d806f9a5e01be082806f9a3201be027806f84fa01be68f806f8e8a01be2f3806f892e01be05f806f953201be07f806f852e01be020806f890a01be09b806f88ee01be692806f840201be68e806f84f201be2db806f8f8601be689806f80b201be293806f8d4e01be1e4806f884201be20f806f88d601be1b3806f843601be17b806f8aaa01be16e806f858a01be013806f84d20822012c07f004b1124012c8db004b34bc012c105004b3464012c04f004b09f4012cd1f004b1d14012c5e7004b125c012c0bf004b2a64012c0ff004b0a5c012c041004b1214012c137004b11dc012c279004b3474012c275004b15f4012cd1b004b3494012c215004b0524012c201004b2584012c95f004b126c012cd27004b0d8c012c547004b0444012c47f004b2ddc012c121004b031c012c3c9004b132c012c433004b009c012c02500df08ac037c33d00dd031e68c80c791b6031e54c80c79a26031e2f480c781c200060928001891200063e68001827e000606380018bfa000608380018a3200060ff8001839e000669a8001946a00060008133965e04ce0bc8402822309f4088c0ff0223151c088cd250223346c088c21502233464088c13702230804088c4930223125c088c5b70223176c088c7c302231f2c088cd130223099c088c059022300d4088c52702230834088c6a702230f24088c33d0223132c088c5d1022311ac21e40419a3a010613e80419a6201062a780418ab201061b38041876601061dd80418412010603e804180820442082cd2f020b09f4082c04f020b0f241cf40ed8ee203b631184c881bb02fc06ec5050b1102fe12d8d1e809f013c05fcd19017f20cc68f404f80fe013e697804f8a06013e224804f8c0a013e175804fa1e6013e811804f9532013e46d804f837e013e2a8804f96ee013e02780bf9a3202fe0e080bf9fae02fe00d80bfa06602fe00880bf81ba02fe2ab80bfa07a02fe2ae80bf85ae02fe7d280bf8a1a02fe68d80bf88e202fe12780bf9f9602fe22280bfa05e02fe2ad80bf85a602fe00580bf820a02fe83280bf8ae202fe11f80bf8c1602fe68e80bf81de02fe2f280bf839a02fe90f80bf893602fe88f80bf8ace02fe25180bf861602fe05f80ed813e03b65be80eda3da03b669280eda41603b61ad80ed8a1e03b613e80ed85de03b668f80eda13a03b62f380ed84f203b635c80ed8cce03b62bc80ed99b203b679580ed887603b60a380eda1d603b677a80ed8b4e03b629480ed81da04ce16f8133a20204ce1a181339f2e04ce1318133a1ca04ce12a81338b4204ce7d68133815e04ce87e81339f8e04ce1968133a23204ce3448133895204ce2728133a05604ce149813389be04ce15381338ad604ce11d8133895604ce870813385b604ce1578133a22a11b2082c07f020b236c082c0bf061102060998d1880b7041402dc5690875013e03f804f9532013e697804f8a06013e224804f91b6013e302804f8aa2013e5bb804f9a32013e13e804f8a1a013e208804f86b6013e231804f96fa013e05f804f813e013e06e804f8aae013e0b1804f85d6013e692804f8a1e013e68f804f8bce013e184804f8102013e14b804f99aa013e2bc804f890a013e68e804f88b6013e2aa804f8aa6013e210804f883e013e09a804f89e2013e27e804f809e016e08d805b8396016e0b8805b80b6069610d81a585f2069668981a58bda06963b881a59a36069624481a58f9a069606181a584de08320b1c09f02c733642f340dd81ba058e68c81639066347a06ec0bf01bb01fc06ec8db01bb347c06ec30901b902fe05f8d1e8267249c099c6270369) (q (ReplayFast.packedGroup 6 0x4fc096cd31025b1214096c12d037337cc0dcc6850b5504fe68c813f906604fe697813f84fa04fe1e4813f9a3204fe043813f845a04fe68a813f828604fe68d813f91ae04fe1158366825b179c2d540879a3e021e11980879a5e021e28780879a32021e13e80879066021e043812d813e04b6097812d9a2a04b6096813f99f204fe686813f9a6204fe09f81b9881606e623d81b9842206e668d81b9845606e60d081b98bde06e648c81b9876606e62d181b9833a06e60cc84f683430a5c0f0413f9a5e04fe286813f84fa04fe000813f879204fe096813f9a1a04fe67c813f9a6204fe324813f834204fe1f6813f8a0604fe905813fa43e04fe0e5813f810e04fe84e813f825e04fe77a813f9a2a04fe119813f813e04fe2c6813f9a3204fe419813f8c0a04fe8d4813fa04604fe108813f9a3604fe81d813f82f204fe115813f89c204fe22d813f86c604fe24d813f9fae04fe693813fa23e04fe0bf813f8bde04fe49c813f923204fe795813f9a3a04fe832813f81de04fe0f2813f800e04fe15d813f970204fe5bb813f8f7204fe216813f9a4a04fe250813f822604fe1fe825e800f0aa4003c529000f04fc003c405000f40cc003c55d000f15cc003c491000f0044003c561000f1594003cf97000f02bc003c32d000f3ebc003cfcd000f1114003d02f000f156c003c571000f199c003d0eb000f15fc003cd31000f171c003c267000f16cc003c2e9000f12b4003c227000f0094003cfc7000f1a24003d02b000f137c003c56b000f16d4003d0e7000f0afc003d103000f130c003c3d9000f0864003c4ab000f001c0dcc2a7037300640dcc2b1052505fe698817f8a1e05fe286817f800205fe1e4817f84fa05fe14b817f929a05fe144817f8b5a05fe08783b6825b08cc096c087025b027c096c12f025b3464096c833025b34bc096c503025b1814096c551025b0d6c096c5e7025b1f04096c489025b08441af40878466021e69780878a06021e30280878002021e1e4808784fa021e0dc80878152021e2c680879a2a021e0188087800a021e67c80879a62021e258823a800b02ac002c0a9000b3454002c0b1000b344c002c5e9000b13fc002cd19000b1dc4002c58d000b1cd4002cd2f000b140c002c605000b0004002c3c9000b09f4002c551000b0d6c002c687000b0aec002c17f000b3494002c427000b09dc002c067000b0ab4002c07b000b0014043c087025b09ec096c5bf025b04b4137c20b04df26dc137cd2704df126c160425b9a4e096e2468246837308cc0dcc1b904b7343412dccf904b734c412dcd1904b720cc12dcd2f04b7140c12dc50f04b7181412dc00104b70f2412dc27d04b708b412dc21104b7067412dc19904b7345412dcd1b04b7119c12dc17904b7349c12dc48d04b708ac12dc19704b708ec12dc3e104b70f6c12dc24704b724e412dc91908e9091e21a824784ba091e3b9824786aa184a11dc4270477134c11dc2bb055508ae2a7822b8c5e08ae018822b9a3a08ae48c85ee837334640dcc833037334bc0dcc5030373143c0dcc605037300040dcc3c9037309f40dcc551037306fc0dcc68703730aec0dccb7d03731ee40dccd25037309dc0dcc4f3037306e4115c93904571cd4115c47d045719f431941b9906606e621981b984e206e603d81b99a3a06e648c81b883c325341d941238002048e84e81239a3e048e09781239dea048e8d48123a046048e49c812392320fea003c781000d041e49c83a681d31b8c07440c38912030e09280c38a86030e3e280c382fe030e08380c383c2030e44d80c39a36030e14680c38186048e0c781239852048e6158123899e048e2b181238f36048e0918692841b2354106cd0d041b2df42a841d9845a34520e7cd1f039f084c0e7cd1b039f20cc1b941cb85fa0bba0dac51f05dd06962d382ee83473cac0ae4097a046025e127809782c6025e81980978aba025e7e580979fae025e2228097a05e025e2ad809785a6025e24880978022025e16b80978aca025e15480978002025e8d480978a52025e7cb80979f5a025e7e380978d12025e815809789be025e167809787f2025a0bccb6d0c7d05c68118171803605c68198171802205c612781719f9605c62228171a05e05c62af817185ae05c62b28171a0ca05c62b98171892205c63058171800205c68d48171844205c62c384b88267027c099c3090267179c099cd1d02671214099c1d7019904163438d2480030004082c105026734c4099ccfd1a3d04467958111821a00ba082c111020b3474082cd2f020b09f4082c1050267153c099c3c906cd04460998111822234520b1cfcb054904fe7cb80b482673464099c0010267347c099cd0f02673794099c919026720cc099c8d3026734b4099c5ef02672534099c2151a3504460638000820b34bc082c001020b140c082cd2d020b343c68f40ff8eca03fe69680ff917e03fe18e80ff867e18fa070cd1b01c322fc070cc3501c32db4070cb7705f503762da80dd9f5e0b0a063c231018f34b4063cd0f1a3d016e13e805b9a62016e1c5805b8a1e016e286805b9a3a016e2a7805b8736016e1d9805b80b602fe10480bf83aa01f203fc58103b101be68d806f835e0b8a036cba500db2eec1a0404f96f21822012cfbf004b3ef4012c64f0345000668f8001800200964198d1880030004012cd2d004b) (ReplayFast.packedGroup 6 0x482c08ec1cb023b027c08ec5ef023b0a5c08ed09d023b04bc08ecef5023b345408ec50f023b143408ec605023b3e9408ed1a9023b408c08ec011023b0e7408ec05b023b116c08ec3e3023b418c08ec665023b253408ec263023b006c08ecd1b023b40f408ec2a9023b0acc08ed033023b053408ec561023b0c9c08ec55d023b3e5c08ec565023b3f2c08ec573023b3eb408ec445023b124408ec2c3023b40bc08ec5b5023b156c08ec571023b199c08ed0eb023b439c08ec57f023b440c08ec3d9023b095408ec4ab023b0a9c08ec293023b12a408ec11d027f11fc09fcb6d027f2e0409fcb77027f0aec09fc4fd027f0d5409fc58b027f06b409fc58f027f14d409fc1e7027f088c09fc41b0cd9047668a811d84c60476000811d9a6204761f6811d9dea04768d4811d8b8e04762db811d84ce0476061811d8cda04762fc811d844604762c5853481d317a4074c6450505001646a800581d2001608e8005800a04fe4c5858c823b346408ec0e9023b24e408ec001023b34bc08ec3c9023b246408ecd1d023b018408ec503023b143c08ec605023b235408ec27d023b045c08ec271023b12d408ec277023b349408ec2bb023b1a1c08ec351023b0e7408ecd31023b159c08ec47b047503a669780e98a0603a630280e991aa03a600080e9879203a613e80e9823a03a667c80e99a6203a6074813f815204fe2c6813f896204fe68a813f806208ea074cd2f01d309f4074c00101d30f24074c11d01d3021c074ccf901d334c4074c64901d3140c074c50f01d31434074c60501d33464074c83301d32354074c0e9027f078409fc363027f159c09fc49b027f09ec09fc23b027f349c09fc16b027f1dc409fc3e1027f11ec09fc3e7027f0fac09fc3db027f123409fcd13027f04fc0acc27902b317c40acc1af02b308d40accb6d02b305e40acc20f02b3171c0accd1b02b300540acc17502b305ec0acc28302b31f8c0acc15904b7062c12dc18d00e1078607481e19a5e078613e81e1800207861e481e1823a078604381e1841a078667c81e19a62078632481e18a1a078668c81e19066078646a81e188b607861f181e184b607862db81e19a2607860f0827f9a4a09fe26d827f867a09fe1b7827f8bb209fe211827f88d609fe17a827f85e209fe107827f802a09fe0af840c83c320cc0f0c8d503c3140c0f0c60503c3171c0f0c03103c334c40f0c50f03c314340f0c5f903c3030c0f0c21303c109d605482758d3a163212dc47f04b70aec12dc5d9084d0476697811d8a060476302811d9a320476419811d91aa04761e4811d84fa0476002811d8aa204760df811d81d204765bb811d823a096e1eb825b9a36096e12d827580620d7212dc45b04b70d8c12dc49b04b709ec12dcd2704b70c7412dc48d04b7118412dc5f104b7347412dc51b04b70ccc180411d80020476697811d84fa04761e4811d841a047646a811d8aa20476208811d8a060476302811d8576047613b811d884e04760df811d9a62047609f811d8ace1762074cd2f01d3143c074cd1501d309d4074c50301d3021c074c8d501d31814074c00101d30f24074cd0d01d319cc074cd2501d32e04074c5c701d333e4074cd3101d3192c074d20b01d3487c074c1cb01d33bdc074cd1901d320cc074c27d01d346a4074d02301d3084c074d09d01d3346c074d03b01d305e4074c11d01d31dcc074c13f01d30c5c074c54f01d318bc074cd1d01d317bc074c35501d303a42e4413f9a6204fe697813f8a0604fe287813f8c0a04fe68c813f906604fe46a813f800204fe1e4813f84fa04fe22d813f847604fe1b1813f893604fe1ed825a823b137408ecfd7023b349408ecb81023b33e408ecd31023b0fb408ec833023b235408ecfa5023b1f2c08ec7c3023b104c08ec895023b223c08ec89b023b17dc08ecedd023b09ec08ec39d023b116c08ec317023b0ed408ec5d7023b047409f427b86c609ee24d827b81c6349a13ccd2f04f309f413cc00104f30f2413ccd3104f3192413cc50304f3143c13cc50d04f3181413ccd1904f320cc13cc8d504f3116c13cc23b04f30d8c13cc49b04f311ec13cc3db04f3349c13cc1db04f3123413cc20f04f308d412342759a5e09d628182758c0a09d600082758d0e09d62dd8d24810f360c04341b9815206e60dc8d14822b0edc08ac3a5022b124c08a426f9a6209be291826f87c216ca12fcd3104bf347412fc54f04bf000412fc3c904bf09f412fc289028d04b6698812d8a9e04b614a86c2810f347c043c12d010f3464043c833010f34bc043c27d010f021c12fc22d04bf345412fc8d704bf0f2412fccf904bf16ac12fc36704bf34c412fc58d04bf050c0f0c22b1a3504b6043812d845a04b668a812d91ae04b609681e18b1a16aa0dcc0a3037302dc0dcc8d7037300040dccd2f03730f240dcc6b5037334940dcc27f0b5504fe831813f849e04fe202813fa06604fe2ae813f8ae604fe248813f802204fe2b0813f8aca04fe68e813f8cca04fe7e5813f888a04fe817813f8ab604fe2b8813f8cce04fe875813f8afe04fe154813f856604fe7cb813f9f5a04fe161813f8b6a04fe873813fa20604fe12a813fa1e204fe266813fa1fa04fe795813fa23204fe35e80c0825b021c096cd2f025b09f4096c143025b346c096c201025b08b4096cd15025b235c096cd19025b))) (q (q (ReplayFast.packedGroup 6 0x167d280059a32001600080059a5e00161e4800584fa00168d48005a046001600880058a1a001628780058a0600169058005841a00160028007825e001e0948007826a001e68a80079dea001e84e800780e2001e49c80079232001e90f80079e56001e68e8007a0ca001e07780078bca001e2948007864e001e040800799f2001e1ce80079a62001e0e580079fae001e2b3800787da001e2028007a066001e2ba80078aca001e00380139702004e5bb80138576004e6928013a1e6004e1f280139f96004e2228013a05e004e2af80138ae6004e24880138c16004e009806380c6027604e810f9a36043e81d810f89c2043e26e83cc813b34c404ecd1d013b04b404ec295021d004e8328013a046004e00880139f4a004e79580139a3a004e07780138bca004e2948013864e004e2028013a066004e2ba80138aca004e7e58013888a004e81780138abe004e2b980138922004e30580138002004e1f680138792004e13e8013a352004e131801382ca004e03280138766004e134801382f6004e25980138532004e68d8013a076004e009809d89ba027625c809d830e0b2a003cd2f000f0834003c27d000f3464003c071000f2464003cd1d000f0004003c3c9000f0204003c39d000f126c003d11f000f349c003ccf9000f34c4003c3ed000f159c003c363000f3f5c003d21f000f140c003d20b000f072c003c0ef000f4194003c939000f3cac003c005000f4274003c12f000f3bd4003cd15000f1434003c605000f2354003d1a9000f408c003c5c7000f099c003c09d000f0f6c003c30f000f0a54003cd1b000f40ec003c4e1000f1374003c179000d0276043809d9a320276419809d91aa0276000809d800a0276097809d9a2a02762db809d9a5e0276281809d8c0a02762e3809d841a027613e809d80e2027648c809d9a3a02761e4809d810202761ce809d8936027688f809d9a4e0276905809da43e027667c809d836a02761a1809d9a6202761f6809d892602762b3809d86c602767eb809d83960276077809da0ca027649c809d9e56027684e809d9dea027609a809d8252027604f809da3da0276287809d8a1a02767d2809da3520276811809d84c60276061809d8bf20276692809da1e6027619e809d82ca0276032809d802e02760bd809d9a36027681d809d89ba02760bc809d82ba02761f380068103021c040cfa501033464040c071010324e4040cf2b01032464040cd1d010303bc040c5e5010314a4040c32701034194040d21f01030014040d09d010304bc040cd150103027c040cd2f01030834040d1ed0103140c040d20b0103143c040c50d01031814040c83301032354040c27d0103408c040c01101031544040c1bf01030d6c040c6870103179c040cb7701030704040c267010343cc040c2970103058c040cfcb010340cc040c57501031594040c081013b0f5c04ec4a3013b336404ec485013b335c04ecd1b013b40f404ec1a5013b466404ec471013b157404ec343013b3e5c04ec573013b168404ecfad013b124404ecfc7013b182c04ec2a3013b40bc04ec55b013b15c404ec667013b43ac04ed101013b027408ec567023b051c08ecfd7023b018c08ec26302450276697809d8a060276302809d810e0276343809da1e60276000809d800a027684e809d9a320276038809d92320276832809da04602767d2809d92720276795809d9a3a0276077809d8bca0276294809d864e027646a809d8aa202765bb809d837e02760e0809d82c60276819809d841a027604f809d906602762f3809d86b60276133809d810202761eb809da07a02762ae809d8ae60276248809d9f960276286809d9a360276238809d9f2e02767d6809d9f8e0276151809da05e02762ad809d8ae20276333809da1d60276880809d802202762ba809d8aca0276305809d894602768f6809da416027690f809d99b202760d2809d868602762d0809d99ae02768cc809d825e027677a809d9a2a0276287809d8792027613e809da352027622d809d8aaa0276131809d9fae12e2040cd1d0103143c040c27d010334c4040c54f0b5101c60008071800a01c684e8071825e01c677a8071810e01c646a8071813e01c62c680719a5e01c610680718a0601c690580718a1e01c628680718c0a01c668c8071906601c67d28071879201c613e8071860e01c62f7807199f201c614b8071a43e01c66988071839601c61f680718c9201c608e807186c601c62b38071893601c614480719a4e01c688f807180e202065b68081970202065bb8081857602060e080819a4a020604e808187b6020614d808189aa02060bf808189ce020668d8081a07a02061138081821e02060a68081867e0206040813f898604fe795813f812e04fe1038eda813b082404ec247013b0ecc04ec07b013b188c04ec627013b061404ec113013b05ac01040719a6201c614b8071825e01c668a8071813e01c62c68071825201c641980718b8e01c62db807184ce01c66898071861e01c618a8071816601c60af807188f601c61f3807187b601c625b807183b601c60d08071802a01c606180719a3601c61418071820601c604e8070823b3f5c08ecd2f023b09f408ec001023b0f2408ec005023b021c08ecd19023b20cc08ec8d5023b0c1c08ec20d023b33e408ecd31023b192408ec3ed023b487c08ec503023b) (ReplayFast.packedGroup 6 0x4e84e80138002004e00280138722004e69780138792004e21480138846004e13e8013a352004e8118013802600fe68d803fa07600fe1b4803f89ba00fe698803f836a00fe127803f9a3200fe01f80618c5e01861158061873201862cc80618b2201862a780619a2a018677b8061986e01866868061989a018668e8061a0c6018690f8061a41601863328061868601861e28061867a01860b180619f9601866938061a23e01866928061a06601862468061950a01865478061890e01862ae8061866a01862b98061892201867eb806188c201862228061a05e01862ad80618ae20186333806180c2018e1cf806384f6018e3b98063826e018e0e980f880c343c4030c01100c3418c030c56100c31594030c60b00c31794030cd1d00c334c4030c3db00c30fb4030c50d00c3143c030c47b00c3020c030c66d00c3000c030c2b300c3088c030c65500c33e5c06e403f9a3200fe000803f9a5e00fe002803f872200fe1e4803f9a3e00fe003803f91aa00fe009803f9a3600fe1b4803f9a6200fe211803f84fa00fe0cb803f878a00fe19e803f9a4a00fe01f80618a1e0d9a01fc005007f2a1401fc001007f34bc01fc3c9007f09f401fcd27007f123401fc391007f13bc01fc429007f0f6c01fc423007f0d1401fc47b007f091c01fc003007f1e3401fc625007f27741684013800a004e69780138792004e109801380ee3452003c005000f34bc003c4f503b1001668f8005810e00167d280059a32001600080059a5e00161e4800584fa00168d48005a0460016008800591aa00164198005800a001e00380139272004e48c8013a43e004e1cf801386ce004e0a280139e56004e68e8013a0ca004e1b180138926004e24b80139a4e004e88f801381de004e2a780138aaa004e7eb80138bca004e6988013834a004e294801399f2004e1938013880a004e81980138aea004e009803f813e00fe097803f825200fe09a803f8b1a00fe68a803f9dea00fe84e803f8bce00fe2b2803f852e00fe0d4803f8c5200fe317803f890a00fe68d803fa07a00fe09b803f829a00fe2ae803f879600fe10a803f857a00fe2b9803f9a4a00fe879803fa41600fe0a4803f9f5a00fe248803f868600fe7e6803f8c1600fe222803fa05e00fe2ad803f8ae200fe333803fa1d600fe880803f84aa00fe01f806196ee01865be806187ca01862518061a3da01867e380618b4201863448061a056018626f80618ad601862da806180c601860308071897a01c61fe826880c73454031d1a900c708a4031c38500c70d84031c2c500c7344c031c5e900c7188c031c9bb00c70494031c0c500c719ac1b24061a0ca018681180618022018668e806181de01862f280618a5201861938061880a018681980618aea01862b280618aba01862b98061892201863058061800201868d4806185c2018619c84b8807f125c01fc493007f0d8c01fc5b7007f1f2c01fc7c3007f176c01fcd13007f063c01fc0fd007f17cc01fc267007f335401fccd7007f149c01fc1b7007f479401fd199007f1a9c01fd117007f00fc030c46b00c31394030d0e500c343f4030d11300c30dac030c59f00c346bc030c41900c31684030d1ed00c313b4030c4d700c32fac030c22500c328dc030cd3500c30874030c61500c30354030c18900c3067c2fe40139a5e004e00280138002004e1e4801384fa004e68c8013800e004e1b380139232004e68e80138a9e004e698801399f2004e2aa8013862e004e49c8013810e004e419801391aa004e030801384b2004e69280139702004e24380139a26004e05880138a8a004e2198013822e004e68d8013879e004e4ad8013981e004e2078013804e004e1ab80138bb6004e68a8013883a1932003c005000f3464003c833000f2354003c001000f34bc003c3c9000f09f4003c007002733e4009c39f00270d9c009c145002734c4009c3630027125c009c54d0027153c009cd2700273474009c0ed0027344c009c0b10027004c031c09f00c704bc031cd1500c708ac031c5ef00c7346c031c29700c7050c031c16b00c7057c031c40f00c711f4031c25d00c71804031c25700c70edc031c6a700c70b1c031cd2500c701ec031c7e100c71494031c40700c7102c031c46b00c7044c031c33f00c702b4031c05700c7190c031c2f700c70b140b240139a5e004e1e4801384fa004e0028013800e004e1cf80139a32004e419801399f2004e698801386ce004e2a780139a3a004e1b18013828a004e693801381da004e68980138162004e46a801384f6004e246801382d6004e3b98013826e004e2f880138286004e0e9801386aa004e68d80138c5e01ba003c8d5000f34bc003c27d000f004c003c00700c7346c031c27500c5001e00380719a6201c668c8071906601ca031c00500c734bc031c27d00c7050c031c16b00c73464031c83300c72354031c30700c70014031cd2f00c70f24031c27d00c709ec1cf4013800a004e69780138792004e13e8366800f3464003c833000f2354003c307000f018c003c013000d018e00281b8802734bc009cd19002720cc009c8d50027004c031cd1b0731004e6978013800a004e13e80138286004e0b580139a32004e419801391aa004e1838013800a004e69780138792004e13e801384f60e7a003c005000f34bc003c3c9000f09f41b34005810e)) (q (ReplayFast.packedGroup 6 0x4bc00acd15002b001400acde1002b2a7400acd25002b0cf400ac013002b346400ac617002b003c00ac089002b347c00ac391002b179c00ac309002b041c00ac133002b0a5c00ac5af002b18bc00acd1d002b07f400ac201002b0e7c00acd1b002b16dc00ac16b002b125c00acd13002b1f2c00ac057002b149c00ac035002b1a9c00ac539002b11ac00ac209002b0bdc00ac02704d1004e00280138002004e69780138792004e30b8013801e004e0448013800e004e09780139a2a004e54e80139a4a004e19e80139512004e54980139bc2004e84e80139a3e004e77a801384fa004e28680138a1e004e28180138ace004e1318013a416004e90f80139a32004e009801599f200566868015873a005669880158396005668e801587da00562c980158a96005623d80158bb2005611580158cca00561d280158006005623580159a36005681e80159f4a00562db8015841600561078015829a0056689801582be005600a802f807a00be01780398c1a00e6086803980f200e67958039a23e025a009cd1900270004009c007002704bc009cef500270014009cd2f00270f24009c6170027003c009c08900273454009c50f0027098c009c2a90027487c009c5030027482c009c56700271434009c60500272a74009cd2500270cf4009d0f300272a24009ca9300273784009d09d0027347c009c1290027027c009c391002709f4009d02300270044009c5e700270c24009c1070027111c009c13300270a5c009c62f0027154c009cd1d00274194009cf2b0027016c009cd1b002740f4009c0ef00270e6c009c5290027161c009ccd500271584009c0af00270694009d1e500271594009c24900270d0c009c0b500273f5c009c405002740cc009c55d002715cc009c4910027182c009c01300733e9401cc5b70073053401ccfad0073344c01cc32d00733f3401cc03d0073102401cc44500731a2401cd02f007340ac01cc55b0073137c01cc571007315ac01cc667007316d401cd0eb0073439c01cd101007343f401cd119007307c401cc039007f0f7c01fc539007f02b401fc18b007f083c01fc047007f06340454039a04600e615480399e5600e6294803981de00e60578039849200e605a80399f5a00e67e68039888a00e681780398ab600e62b880398cce00e61968039881200e63448039a05600e626f80398ad600e62da8039a1ce00e66898039880a00e681980398aba00e62b98039892200e60008039879200e613e8039a35200e6104803988ca00e60018039802e00e62298039841600e61438039a23e00e63068039852600e62728039857e00e61538039853a085a009c2111a35003e697800f8792003e13e800f86ce003e002800f8002003e697800f8792003e30b800f800e003e097800f9a2a003e54e800fa1e6003e692800f9512003e549800f9bc2003e84e800f9a3e003e77a800f826a003e094800f813e003e13e800f8a1a003e287800f8a06003e905800f9a32003e7eb800f8026003e7d2800f8b6e003e689800f807a003e007803999f200e66868039a43e00e622d80399a6200e60da8039839600e68f68039892600e624d803987da00e61ed803987ce00e61f0803988f600e61a18039a23e00e613180398a6a00e60018039802e00e610580398c1a00e601c803f82f600fe0a6803f923200fe332803f83e200fe2f7803f852e00fe4a6803f8d8600fe81e803f802a00fe08880968073427401ccd1f0073000401cd1a90073408c01ccd1b007340ec01cc1a10073137401cc5ef0073246401cc9390073347401cd0650345003e287800f9a3e003e09a800f8252003e04f800f8792003e13e800f8bce003e184800f8266003e14b800f9a3a003e22d800f84be003e0a3800f8876003e132800f92b6003e1ef800f8206003e075800f8a72003e0f8800f805e003e028800e80273464009cd2f0027143c009c00500270004009c007002704bc009cd1500272a74009cd2500270cf4009c3c90027185c009cde10027347c009c09f002709f4009c4810027004c01cccf90073343401ccd31007311ec01cc2110073346c01cc1a1007317bc01cc91900730ecc01cc5a30073066427b40139a5e004e28180138a1e004e3028013800a004e0038013825e004e68a80139bc2004e68f8013826a004e04f80138722004e13e80138bce004e1848013888e004e0998013852e004e68e80138876004e0a380138072004e075801380ea004e1bb817c800f0014003cd2f000f0f24003c007002702a4009c0771a29001e00380139a3e004e0008013800a004e1c880139a5e004e1e480138852004e211801384fa004e009803f91aa00fe01f8061862e018627a8061867a01866928061951e018603080639a36018e31780639a32018e49c80639232018e24380638866018e08b80639a3a018e68980638a9e018e698806399f2018e607806386ae018e1ee80638a1e018e1b08063804e0f3a030c2131a2900fe003803f9a3e00fe000803f800a00fe1c8803f9a5e00fe1e4803f884600fe214803f84fa00fe27a803f867a00fe68a803f9a4a00fe68c803f927200fe48c803f86ce00fe08b803f9a3a00fe302803f8a1e00fe281803f81ce00fe23d803f9a6200fe109803f99f200fe1f88d1a80270014009cd2f002713d4009c22d1a29001e68f8007800e004e46a80139f4a) (ReplayFast.packedGroup 6 0x9e41e802791a6009e10a80279a36009e31780278456009e31085e68027001c009c003002734b4009c00f002735ec009c4c500270394009cd2f0027140c009d21f00274274009c12f00273bd4009cd150027027c009d20d00270804009c143002708cc009c22f0027074c009cd1b002740ec009cfa500271384009c4dd002718bc009cd19002720cc009c22b002717bc009c5e7002734c4009c1a500272464009c939002733ec009c34300273474009cf2b002747b4009c1d50027075c009c25100271554009c1450027125c009c1bb0027083c009c31100273ef4009cd270027447c009c5a100271524009c26700271474009c52b00270824009c679002708a4009c303002719ac009c60d012d003e003800f8006003e696800f8002003e013800f9a32003e697800f8792003e1cf800f81ca003e0078013802600be271802f88d200be09b802f83b6047a007c027001f0004007cd2f001f0f24007c39f001f0d8c007c003001f34b4007c37f001f3494007cd19001f0514007cd27001f1234007c007001f003c017c37b005f3454017c5ab005f00bc01ac16b006b08cc01ac215006b08bc01acd1b006b20cc01ac5f9006b038c01ac4c9006b0ef401ac5fd006b1f0c01ac939006b347401ac785006b2de401ac271006b17fc01ac387006b0d8401ac1ff006b19bc01ac9af0b9500be697802f828600be119802f9a3600be317802f906600be2f7802f923200be49c802f80d23472009c003002734b4009c833002708cc00940278006009e6c78d2c803b2dfc29f40158c3a087a009c329002708c468a400f846234b2006cd25001b120c006c255001b43c4006d0e7001b0afc006d0fd001b0234006d1190181001e00180079a5a001e69780078a06166a002cd15000b19e4002c6530881000e68f80039a32000e41980039fae000e68c8003801a000e6978003800e000e000800380060016002800f989e003e624800f9c22003e692800f8722003e1e4800f867a003e211800f813e003e00780138c5e004e81e80139a36004e36d80139a2a004e54980139dea004e84e801398a2004e9058013a1e6004e620801384fa004e8d48013a046004e00880138612004e08380139a3a004e83280139e56004e90f8013828a004e1cf801381de004e2a78013839a004e2b080139a4e004e24b80138bca004e6988013834a004e33d80138aca004e29480138686004e0098015a3da005600a801d9f4a00765b6801d96ee0076238801d864e007625f801d894600767cb801d880a00767e5801d8b4200767d6801da0660076222801d9f8e00762ae801da05e0076344801d8ae600762ad801da0560076248801d8ae2007626f801d8c160076333801d8ad60076875801d8b6a0076880801da1ce007612a801d82e2007605b801d86c20076162801d9a2600760ab801d8c4600764dd801d8202007676e801d8d36136200ac2111a35004e5be8002801b34bc006c007001b0004006c003001b0014006cc49001b3844006cd25001b0f24006c33d001b0c5c006c6db001b3454006ca93001b185c006cc39001b09f4006c50d001b143c006c567001b11fc006cb77001b2df4006c4fd001b1764006cd31001b05dc006c3dd0931001e69780078792001e13e800786ce001e00080079a5e001e0018007800a001e62780079892001e70880079a4a001e1c880078792001e19e80078846001e04f8007801e001e30b800784fa001e2878007801a001a007c5e7001f180c007cdf31a3100360d0800d92b60332003cd19000f20cc003cd1b000f34bc003c50f000f1434003c001000f0014003c391000f0f24003c003000f3844003cd25000f0cf4003c423000f04d4003c129000f027c003c617000f3124003cc4f000f11fc003c27d000f179c003c309000f04cc003c297000f051c003c43b000f0994003c539000f116c003c075000f0f7c003c01d000f03cc003c18b000f003417c40039a3e000e001800790663462001c00500070004001cd2f00070f24001c0070007027c001c12f00073454001cd1f00073784001c003001f02c4007cd13001f185c007c4b1001f34c4007ccf9001f179c007c95b001f346c007c211001f16dc68c4003800a000e0008003800e000e09780039a2a000e54e80039a4a000e6f080039a3e000e1c880039a5e000e1e4800384fa000e30b8003801e000e00980039a32000e001801586c200560c980158486005616280159a4e005668980158b6e0056311801583fa005600a802799f2009e1cf80279a62009e1b180278b32009e11580278082009e68d802785aa132200acd1f002b027c00ac5e7002b0c2400ac297002b121402040039a5e000e13e80038002000e1e48003800e000e09780039a2a000e00280039bc2000e00980039a32000e30b8003801e000e04480039512000e5498003a13a000e68f80039dea000e1318003802a000e67c80039a1a000e6268003a43e000e1cf8003828a000e6988003836a000e8f68003a416000e24b800381ca000e6938003a23e000e1f6800387de000e2cc800388f6000e11580038686000e2d080038082000e00180279a36009e81e80279232009e33280278416009e0e880278286009e306802783fa009e0b580279f4a009e23e8027829a009e7958096802b34bc00ac27d002b000400ac3c9002b001c00ac09f002b)))) (q (q (q (ReplayFast.packedGroup 6 0x199c011d0eb004715fc011c24900473eb4011cfc700471a24011d02b0047137c011c56b004716d4011d0e700470afc011d10300470f64011c4c3004712ac011c2d906f1007e008801f8ac2007e2b2801f8bca007e15e801f8a52007e05a801f9f5a007e202801f9f9a007e819801f888a007e2ae801fa05e007e2b9801f8ab6007e248801f8ae2007e333801fa1d6007e2bf801f8046007e7e3801f8d12007e815801f89be007e2b5801f8b6a007e873801fa206007e1ec801f8956007e153801f8526007e254801f865a007e065801f9f1a007e1018eda802b0e4400ac3ad09fd004e1c88013875a16e2007c07b04b9001e1c68007875a001e00e8d24800b117c68d40018002347a001c94d0c1d0006000800384fa34ba000c001000720cc68c4001800a000605480019a2a0006000800388fe000e05880039a26000e0018007800e003e3b88d188007000c007c22f1a59001e469843680030014000c0b10003344c000c0a900033454000c0a3000302dc000c0070003000c000cd2d00030004007cd2f001f0f24007c503001f00c4007c8d3001f1634007c391001f1524007c3a1001f10b4007c145001f0cf4007cd27001f3464007cd25001f1dc40784005800e001600180059a5a00160078005825e00166bd80059a2a0016262800581ca0016002801388fe004e04a8013802600560b580159a3200564198015846600560ad80158b6e00563e180159a2600562fc801582be0d22009c0050027001c009c003002734b4009c00f002735ec009c4c500270394009cd2f0027140c009c09f00270804009c143002708cc009cd1b002718bc009cd19002720cc009c5ef00272464009c5951a39001600380058006001669680058002001600780059af6001626280059a5e00162818005a43e001684e8005825e001677a80059a2a001609a80058252001604f8005a41a00168d48005a04600160088005802600160b580058132001668c80059fae00160138005a3da00160a280059a4e001688f8005805e00167d2800591a600164198005806a001601c80059a36001681d800589c2001626e80058c5e001611580058552001612780058bde00166988005834a001620280059232001649c80058686001681980059a3a001683280059e5600162ae80058aea001607780058a5200162b980058aca001605780059f2e00162488005865a00167d68005881200167e68005854600163448005a05e001681580058ab6001626f80058ae200162b580058cce00162da8005a1d6001687380058afe00168818005802a0016048800582be00160228005804a00166898005851e00162f480058c4600162db8005800a007e15b801f8472007e084801fa1f6007e87f801fa22a007e88c801f85da007e00f80298b4200a68f28029a3c600a62c18029998a00a625d802996f200a68cc80299a4a00a6879815c803f344c00fc255003f0f6400fc07f003f19ac00fd0f3003f198c20b40158002005684e8015a0ca005600180158132005601c8015a076005681180159fae00567d280159a36005626e8015849e00562028015a06600562ae80158ae600562488015825e005677a80159a2a005627080158552005679580158a5200567cb80159f5a00567e680159a3a00560778015815e00561968015881200561518015a05e00562ad80158ae200563338015a1d600563448015a056005626f80158ad600562da8015a1ce00568818015802200562ba80158aca00562bf8015a3da005668c801582d600566968015a35200560dd80158b42005600a801f871a007e203801f875a007e692801fa1e2007e8cb801f809e0dd200ad1ed002b026400ac1bb002b168400ac0e5002b083c00ac235002b000400ad09d002b419400ac003002b00e400ad03b002b408c00acfd7002b3e9400acd1b002b137400ac24f002b101400ad033002b157400ac573002b124400ac011002b15d400ac565002b04bc00acef5002b345400ac4e1002b0aa400acf2b002b14a400acf97002b3eb400acfcd002b347400ac0ef002b02bc00ac32d002b102400ac2a3002b40bc00ac55b002b15c400ac667002b43ac00ac57f002b1a2400ad02b002b137c00ac56b002b16d400ad0e7002b440c00ac255002b155400acd2d002b140c00ac135002b04a400acd7b002b027c00ad1a9002b152400ac0d3002b147400ac0df002b435c00ad0e1002b43fc00ad119002b005400fc4f7003f0d1c00fc40b003f43c400fd1970d01005684e8015a0ca00568118015802200567eb80159f4a005626e8015849e00562028015a06600562ba80158aca005687580158afe005669880159a32005604c801582d600561b180159a2a00560008015a35200562748015885a005600f80159a26005610d80158bf200561de801586ea00563c2801596f20056090801586ca00568cc801596020056581801584a6005651f8014803f347400fcd15003f000c00fcd2d003f17a400fc005003f007c014c16f005300a4015c02b007b053c01d401f9a62007e0b9801f8192007e150801f8392007e08d801f803e00f6025803d809a00f61fa803d897a00f635586388073085469640359a3200d64198035801e00d609780359a2a00d64698035800600d60038035813e00d669780359a5a00d62f380358c5e1ada017c003005f08bc69640279a5a) (ReplayFast.packedGroup 6 0x13e032804f814a013e0eb804f8402013e022804f8cb6177a020c3bf00830ec4020cd31008311ec020c29f0411008600780219a2e008623e8588803b345400ec00f003b345c00ec735003b09cc00ecd19003b347400ec8330005002668a8009801e002668b80098e6a00262e080098d2e1902003cd19000f05ac003cd15000f08cc003c833000f0ca4003c233000f013c003c04d000f344c003c00f000f345c003c16b000f0144003c371000f349c003c007001305a4004c15f001320cc004cd1500131cd4004cd8f00130084004c7c300130074004c19b00133494004c02700130c14004cd3100132f8c004c4430013002402040519a2a0146419805182d6014611980518652014602680519a2601460b4805182be014600780519a2e014639a805180a201562fc80559a4a015619e80559a5e015623e805589fa01561db80559a62009a028cd1500a3013c028c83300a305ac028c23300a30ca4028c04d00a3344c028c16900a3057c028c00f00a3345c028c73500a3363c028c7c300a31f34028c05100ab189c02acd2700ab0cec02ac02700ab0c1402ac5ef00ab34c402acc4b00ab0edc02ac4fd00ab125402ac20f00ab085402ac51500ab346c02ac54900ab224c04d40518386014612e80518b8a01460f480518362144a026cd15009b003c026cd17009b1cd4026c675009b187c026c659009b17a4026c5bd009b113c026c441009b054c026404f82d6013e68a804f801e013e68b804f8e6a013e119804f82c2013e68c804f9a26013e0f7804f8c3e013e32c804f889e013e2f4804f8882013e2dc804f82aa01360b6812a800324e4000c9330003000468b404b8786349a023cd15008f1cd4023c8b9048901161798d1c80833464020cb69008310ac020c31d008304f43e6403f834e0d2a01ec843007b17dc01eca3f007b186c10f403b8fc6142a01cd0eb0b0900d668e803584ca00d622e80be806300b468f40059a3600161aa8005982a0012016c02d00630004018cd2f00630f24018c00f006304bc018cd19006324cc018c031006b0d8c01ac49b006b349c01ac0a70a4100c66978031800200c60168031879200c60fc839e805f0e44017c393005f0e3c082402d84fa34ba015c8331a31003e007802b805600b6687802d800200b668a802d8e8a00b668c802d92660d72015c001005707e4015c02d005700ac017cd2f005f0f241b3402d9a5e00b6016802f8c5e00be68a802f801e00be3a2802f800200be463802f9a3200be49983aa805b346c016c2151a5900ae13e8d2e804f14041824013852e17ba007c001001f003c009c013004f07e40a240218bd200862fc80219a260086692802180b209b2009c27d1a5d003e697800f8792003e000800f9a2a003e463800f805a003e693800f8042003e125800f9a32003e499800f8ede003e0fc800f802a003e015800f86ce003e1cf800f8062003e1b1800f801e004e29080138c46004e31380139a26004e274801380ce004e29d80138bde004e70580138c5e004e31680139a62004e68d80138a9e004e68e801391d6004e44380138162004e00980278076009e6968027889a009e5fb8027987a009e692802786aa009e3388027846a009e353802782be009e0748026805709f469740139a32004e3b780139266004e68a8013918e004e61f8013802600ae299852c805302bc005401582323462009cd19002720cc009cd1500270e44009c013002b0e3400ac3ad002b0054014c13900531d04014cd25005300a4015cb6f005706cc0c240299a4a00a668c8029891e00a63e78029821600a60f1802981ea00a60c280299baa00a630a8029935600a60a5802983f634d2012c2970bdd00860008021804200964998d1880430084012cd1b004b34bc012c3c9004b0004012cd15004b231c012cd19004b20cc012c025005307e4014c367005300c4014c62f0bdd009613e8d2e804334bc010c3c900430004010cd150043231c010c025004311fc010c19d00433464010c93300431dbc010c833004316dc010c533004307e4010c02900430e7c010c3630043003c010c47d00430084300402984fa34ba012c215004b349c012c211004b0004012cd15004b34b4012cd19004b24cc012c1f9004b20cc012c76f004b34bc012c2e5004b0094014cd25005313c4014c363005311f4014c00f00531484014c6010053188c010cd19004320cc010c00100431dbc010c933004334bc010cd2d00430f24010cd150043231c010c02d00430084014c887005309f4014c5ab00530d9c014c35d005317bc014ccf9005323ac28340219a2a008669680218002008668c802185ca00866928021867a0086419802192660086697802187920086463802180d6008613e802183ee00860f9802186ba00862f7802186ce008601d802199f2008661d80218c5a008601080299a6200a609d802782ca009e02f8054804b34b4012c001004b3464012c2e5004b3494012c833004b1dbc012c933004b34bc012c3c9004b231c012cd0d004b2df4012c371004b2ecc012c415004b0c1c012c7cb004b1804012c07b004b0d4c012c13d004b18dc012c149004b0544012c5310431008e1e080238502008e1648d248017006c005d03300171574005c57300170c9c005cfcb00171114005d02f0017156c005c571001708fc005c01100171584005c00b0047)) (q (ReplayFast.packedGroup 6 0xfe2f8803f83aa00fa023c233008f3454023c00f008f345c023c735008f20cc023c0010609010668c8041800201067eb804183f20106811804183d601060f280419a2a010600780419a2e010639a80419e52010677a80418466010690580419a5a010684e804180b2010602f804199f2010668780419a5e010690f80419a6201068d480418a1a01062878041839601061f680418082011e12580478322011e2f78047808e01262398049929a012633280499a36012681e8049842201267d2804980c201262e7804980aa01268318049803e012600b80498032012623d8049876e0b1a023cd19008f0004023cd15008f003c023cd17008f1cd4023c233008f0104023c191008f34b4023c05f008f34bc023c50f008f1434023c1eb008f079402b40419a5a010611980419a2a010600780419a2e010639a80419a32010602c804180be010667c8041a416010690f80418396010669780418a1e010628680419a1e01066988041800201060fc8041a04601060f5804183ca01060238041872201065448041953a010654980419a4a010619e804180c2010624080418c66010608a804188ce01060ef804189ee01062bb80418ace01066938041885a010602080498b46012668e804980b60122030cd1500c32a4c030ca9d00c333e4030cd3100c3343c030c3ed00c346a4030c23300c3003c030cd1700c31cd4030cd1900c34274030c00100c33f5c030cf2900c33bd4030cfa500c320cc030c04d00c317bc030c29700c3015c030c47300c32534030c66500c3346c030d03d00c30884030c05500c3418c030c01f00c3013c030c66d00c308147c640559a5e015668c80559a2e0156479805580aa01861b180618936018618f843480ab34bc02ac63b00ab0c8402a405799f2015e698805780c634ba023cd2d008f017c023ccf9008f06d4023d20b008f487c023c343008f08cc023cd15008f003c023cd17008f1cd4023cd19008f0164023c1cb008f34bc023c50f008f1434023cd0f008f46a4023cd31008f4274023c001008f3f5c023c1f9008f408c023c1f1008f07ac023c1f5008f0794023c605008f011c02bcfa500af20cc02bc5cf00af17bc02bc29700af015c030c47f00c3171c030c26700c319b4030c06100c73474031c06300cb349c032c49b00cb0f0c31d40619a5e018614b806184ce0186047806188fe018641980619f4a0186698806187da018600080619a2a018600780619a2e018639a80619e52018677a8061846601862398061929a018633280619a36018681e8061803e018683180618a9e018614d80618166018618a806187b6018623d806189a20186061806181d2018603d805480af0a5c02bccf900af34c402bcd0f00af0fb402bd1a900af34bc02bcd1900af000402bcfd700af345402bc00f00af345c02bc73500af3ca402bcef500af08cc02bc46700af018402bcd2700af189c02bc06300af11cc02bc94d00af199402bcd1b00af40f402bc14d00af0af402bcfad00af3f1c02bc68900af40ac02bc4df00af019402bc44d00af10c402bc44f00af17ac02bc8f700ad019600d8065a06601962ae80658bca01962948065864e01967e58065888a019681780658ab60196169806589220196008806585ae01962b28065859e01963338065a1d601962bf80658072019612a806588ce019688f80659a4e0196698806587da019632880658cba01961108065815e01961968065859a01962da8065a1ce019632a8065866201962788065846e01962b3806580321b0a031c00f00c7345c031cd1900c7189c031c83300c733e4031cd3100c734bc031c00100c73454031c73500c73474031c54f00c70994031c43b00c70e54031c65d00c70cbc031c5c300c7060c031c39d00c70e8c031c47d00c710d4031c77300c700ec01f40479a5a011e02f80479a5e011e287804799f2011e69880478466011e68a8047801e011e68b80478e6a011e68c804780b2011e000804783d6011e0f280478c0a011e10880479a36011e0ce80479066011e23380478bde011e00180478456011e6938047852e011e68e80478c4e011e21d8047872a011e1dc80478ca2011e32e8047808e018e10580638f820772030c4a500c3124c27d405f8466017e0288d1880b7345c02dc39100b72a2402dca9d00b72a4c02dcd2500b70cbc02dc48100b7077c02dc4670bf50166000867680af418c027405591ee01561cd80558306170a020c00f0083345c020c91b00833454020c735008306f4020c6510083010468b4051801e014668b80519a2a01464198106800f001c028c0011a31013e154804f8a52013e193804f9f96013e222804fa05e013e2ad804f8ae2013e333804f9f2e013e7d6804f9f8e013e344804fa056013e26f804f8ad6013e2da804fa1ce013e00d804fa066013e2ae804f8ae6013e248804f8022013e2ba804f8aca013e875804f8afe013e01c804f84aa013e2c5804f87b2013e27c809280830a4429e40079a5e001e11980079a32001e02680079a26001e4198007800e010668a8041801e010668b80418e6a01066c78041804e01062f780419a62010614b8041809e010668e804184e601062a7804180820d9a027cd15009f003c027cd17009f1cd4027cd19009f20cc027c233009f17bc027c94d009f085468d40419a3a010668b8041830601061df80418082) (ReplayFast.packedGroup 6 0x662d880199a4e006688f80198c4e00660718019886a00660b580198ee6006600c801b803600761df801d81060076005801d838200761f2801d80de0076286857a80173464005c7730017349c005c6270017447c005cfd700171374005cd2d0017002c00ec04f003b02bc00ec3c1003b3c4400ecf0f003b07fc00ec6c5003b1b3c00ec34f01fd006e697801b87ee006e68e801b84e6006e2a7801ba0ca006e7eb801b9a32006e1f6801ba352006e277801b86ce006e021801b8a1e006e1f2801b8106006e27c802880333f5c00ccd190033060c00cc6e100332b1c00ccad70033010c00ccf1100330cdc00cc3e50051005668c80159a5a005601680159a2e00566f18015801200561168015838e005614b8015839e005668e80158e7a005601780158426005668d80158466005618d80159066005604f8015802a006600c801b9a5e006e317801b84e6006e00d801d863a007631d801d974a012a00dc31b0037346400dcd2d003715b400dcb8100372ddc00dc2bb0037349400dc3250037130400dc5c50037146c22e40199a5e006668c80199a5a006601680199a2e00666f18019801200660e38019852e00660e780199a3a006639e8019805e006610980199a3600661198019863600664198019813e0066317801984e600662d880199a4e0066313801981c6006621a80198ee6006618e80198a360066019801988ba00662118019884a00661df847a802b00b400acd17002b378c00ac009002b346400ac833002b0d8c00ac48b002b344c00acd2d002b071c00ac297002b073c00acd1d002b1cf400ac02f002b084c00acd1b002b08cc00ac31b002b0da400ac09f002b005400cc773003334bc00cc62f003316c400ccd270033189c00cc4350033006400dc51b0037075400dc27304c9006624b80199a5a006635380198166006614580198142006606f8019888e006626380198576086a00acd19002b11f46974005805a001668b80059bc6001604f80058012001610980059a5a00160fc800583da001600a80059a3200163b780059066001668d80059a5e001613d8005807e00162c48005873e001609880058a4200162e280058a9e00160d580059a4e00160368005800a347200acd1b002b34b400acd31002b33e400ac95b002b071c68c40038006005639a80158062345a001c02d00070024001c0d90007036c001c0d7000708b4001c2130007346c001cd63000708cc001cd2d0007345c001cd1900070004001c833000734bc001c02700070e04001c5ef0007000c00acd31002b0a5c00ac62f002b347400ac5b1002b0fdc00ac273002b349c00ac627002b005400cc019003711fc00dcb8100370aec00dc2f90037349400dc4250037108c00dc0750037130400dc18300370efc00dc1d7003701142e140199a3a006613980199a32006611980198f8a00663e180198276006603680198f1a00660b580198ee6006621a80198a360066132801984c200660f28019879e00662c48019877e006624b8034802b1aa400ac5f9002b0bfc28440099a5a002600480159a62005668c801599f2005611980508013002468c401384de0822008cd2f002309cc195400f9a5e003e317800f929a0c32004c00100130104004cd150013003c004cd1700131cd4004c2330013482c004cd2d001320cc004c04d0013344c004c047001333e4004cd0f00133434004cd2f0013487c004c1b500130d0c004c1cb00130074004cd1b001340f4004cd8b0013004c004c5ef00130044004c03f0013002400ac367002b0e7c00ac54f002b0d8c00ac47d002b347400ac521002b10d400ac16b002b23bc00ac143002b02ac22740099a5e002668a8009801e002668b80098e6a00260c18009878600261df8009801200562e180159a4e00560b5801582d2005600a801991de015a008c00100233454008c00f0023345c008c735002320cc008c233002317bc008d09d00230844008cfa50023004c008c3ed002346a4008cd2f00230134008cd1300233ca4008cef5002307b4008c2730023408c008cfd700233474008d0630023004400cc4730033199400cc9510033253c00cc5610033007c00cc5e500330af400cc01b0033159400cc01700330064010c529004302d4010cfad004340cc010cfcb00430b0c010c55d00431114010c5b5004315cc010d02f00431244010c55b004315c4010c667004343ac010c0390043439c010c57f00430084024c3d10093012402ac05900ab0cf402ac2b500ab015402dc4c100b70edc02dc401058d016612a80599a2e016668a80599a4a016687880598c7a01662268059a1fa016632e8059a232016613580598522016687c80598b86016687080598c22016630c831880930fb4024d1a90093060c024c04900ab0cf402ac16500ab0b1402ac3850171012687380498072012668a80499a4a012631e8049889a012632880498cba01261ac8049841601268908049832a10fa010c56f0d850076697801d8002007600e80219066008600080219a2a008600780219a2e008639a8021846600860e28021804217ba01fcd2f007f189c01fc321007f349c01fc49b073d0086697802199f2008641980218002008614b80218c5e00864a68021804200fe1b3803f8b1200fe68e803f82d600fe3b9803f830600fe190803f877e00fe1b1803f892e00fe004803f806a))) (q (q (ReplayFast.packedGroup 6 0x8b4009cb6d00272e04009cb7700270064009c23300273464009c833002717bc009c94d00274194009c1c100273f5c009c3ed002734bc009c4dd00273e94009d03b00274274009c0170027060c009cac700272b5c009c3370027003c009c1f90027143c00940198002346200bcb81002f349400bc38f002f2ddc00bcb6d002f34c400bcd2f002f084c00bcd1b002f08cc00bcd19002f3f5c00bc833002f189c00bc1c1002f17bc00bc94d002f18bc00bcd1d002f419400bc011002f09cc00bc015002f0d8c00bc49b002f11f400bc48b002f10d400bc31d002f344c00bc1ff002f014c00bc023093900561f68015845a005610980159a36005626e80159f4a005681d8015a13a00561f180158b120056041801583f2004e811804e801b0014006cd2d001b3464006c00106b90016002800d90663462002c009000b084c002cd1b000b00b4002cd17000b378c002c233000b34b4002c369000b34c4002c00d000b1814002c233000b34b4002c02d000b345c002cde3000b0024002c213000b346c002c22d000b3464002c833000b0da4002c00500273e94009c4dd00273ca4009c00300270174009c52900273e5c009cfad00271cf4009c09f00273bdc009cd630027482c009cd2f0027004c00acd0d002b1a6400ac1cf002b0e6400ac00f002b347400ac3bf002b0c8400ac3c3002b0ec400ac273002b349c00ac589002b105400ac4eb002b05ac00ac201002b075c00ac36d0c55004e90f80139a5e004e8118013845a004e10980139a36004e26e80139f4a004e81d8013a13a004e6b180138396004e00c80138a9e004e13980138022004e0e280138b12004e1b1801384f6004e24b80138916004e0b580139a26004e10080138a4e004e0eb80138d4e004e1db8012801b0024006d09d001b084c006d03b001b08b4006cfa5001b346c006c4dd001b093c006c02d001b3ca4006c003001b345c006c05d001b14a4006cf97001b3eb4006cfcd001b0a94006c005001b408c006d033001b1574006cfd7001b1114006d02f001b156c006c2d3001b1244006c233001b34b4006cde3001b3464006c833001b0da4006c73d001b0fb4006c3ff001b0b5c006c565001b46a4006c73b001b1cac006c09f001b3bdc006cd63001b482c006c015001b3434006c981001b34bc006d21f001b072c006c00d002f0d8c00bc0170037006400dc54f003709cc00dc0110037162400dc45b0037020c00dc50d00370f0c00dcd270037447c00dcbbb003701b400dcba500370f9400dcfc700371a2400dd02b0037137c00dc2cf0037199c00dd0eb003715fc00dc01d0037419400dc04f0037006c00fc3bd003f3c4400fcf0f003f03fc00fca8f065d00764c0801d9066007639e801da352007668d801d89ba00767d2801da0760076696801d88e60076070801d815e007615c801d85a20076196801d982a00760bc801d869a0076166801d8bba0076191801d828200762da801d88ae093200cc24f00333f3400cc2a5003340cc00cc55d00333f5c00cc445003340bc00cc55b00330b4c00cc4910033346400cc3ff00330b5c00cc5650033347400cd06300330b0c00cc4730033199400cc571003308f400ccfc7003343ac00cc689003315fc00cd02b0033137c00d401787a2005e0f583e2801b08cc006cd2d001b084c006cd1b001b0da4006d20b001b487c006c1cb001b34bc006d09d001b40ec006c22d001b3e94006c4dd001b093c006cf97001b3eb4006cfcd001b0a94006d023001b40cc006c55d001b3f5c006c445001b40bc006c55b001b0b4c006c491001b3464006c3ff001b0b5c006c565001b027c006c48b001b0064006c473001b1994006cfc7001b1a24006d02b001b137c006c2cf001b199c006d0eb001b15fc006c01b001b418c006c54f001b09cc006c011001b003400bc3db002f0fdc00bc3b1002f0e4411d400d8072003668c800d8cca00367eb800d87da00368d4800d81060036057800d865a0036166800d8b6a0036873800d87b2003611b800d802e00361b6800d88f600362d8800d884a0036214800d9a4e003688f800d867a0036190800d801a00763e98434802334bc008c50f00230efc008401b8072006e1f6801ba352006e2b5801b8b6a006e873801b87b2006e255801b854e006e149801b8952006e196801b815e006e76d801b81a2006e1fb801b8b62006e25380bc803308cc00ccd2d0033084c00ccd1b00330da400cd20b0033487c00cc1cb003306d400cc3430033427400cd03b003308b400ccfa50033137400cc24f00333e5c00ccfad00333f3400cc2a50033408c00cd0330033157400ccfd70033111400cd02f0033156c00cc2d30033124400ccd1900330fb400cc3ff00330b5c00cc565003346a400ccd630033419400cc5710033199c00cd0eb003300e400cc57f0033095400cc0190037034400dc38f00370df400dc38900373b6c00dcd25003743c400dc4f9003702bc00dc32d0037102400dc689003740ac00dc4df003715ac00dc5b50037439c00dc3d9003743f400dc4ab0037446400dc26b00370a9c00dd0f900370a4c00dd0e1003712a400dd0d90037435c00dcfbf00373ef400dc9d50037272c00dc7d7095d006669780199a3a006613980198a9e006683280199a3200661f68019a04600668d48019813e006681d80199a360066696801987ee) (ReplayFast.packedGroup 5 0x346c001c4dd0007093c001c03100073ca4001c0030017345c005c05d001714a4005cf9700173eb4005cfcd00170a94005c00500173434005cfd700171114005d03500171574005c015001715cc005c49100173bdc005d20b0017487c005c1cb0017003c005d1a90017004c005c3ed001734bc005c23300173464005c833001717bc005c0250017255c005c94d00170064005c3630017126c005c4970017005c005c47d0017349c005d11f0017408c005c773001700f4005c62700170f94005c43500170904005cf1100173c3c005c0fb001703dc005c39500170cbc005c08300170f1c005c1670015006669780198a9e006613980198022006668b80198466006669680198b12006622d80198c0a00660f28019830600661e180198642006621d80199a4e00662e18019824e00661dc8019830200661a7801987c2006624f85c6802b08cc00ad065002b246c00ac94d002b17bc00ac8331a31003e018800f9a2e003e109800f9a36003e119800f801e00568328015923600564a680158bde00564198d18801f00c4007cd17001f33e4007cd31001f34bc007c213001f346c007c233001f0054007c011001f143c007c3bf001f3474007c00f0033246c00cc5d30bdd005610980159a36005667c8015818e00567eb80159a6200560188015802a006668b80199a5e00667df80199f7a006600d80198032007668c801d8056007624b801d88fa007601d801d8ee60c4a00dc0011a3100667de80199f7e006668b80199a5e006667c80198466006668c8019906600663328019807600662f780199a3a006614b80198c5e00661398019873a00662c4801983060066190801983ca006628680198b86006621d801980fa060200bc935006d00566928015867a00561c780158032005601880159e52005668b801587da00568d48015845a005610980159a36005626e80159f4a005681d8015a13a005600b8015809e00566938015a04600560f68015926a005600a801b86c614ba00ccedb003302ec00cc0cf0109005669780158426005668d80158466005600a80198c5e00662f780199066346200bcd25002f0e3c00bc33d002f00c400bcf29002f345c00bc3ed002f34bc00bd1a9002f08b400bc213002f346c00bc4dd002f3e9400bd03b002f427400bc49b002f0ebc00bc3c3002f020c00bc04f002f408c00bc1f9002f07b41cf40139a62004e69780138426004e68d80138466004e5b680139702004e5bb80138032004e68c80139fae004e41980138382004e2f78013929a004e31780139a3a004e83280138026005e008801784e6005e693801789360052009c2130027346c009cd310027)) (q (ReplayFast.packedGroup 2 0x4001c007000708c4001cd1f000308cc000c0090003084c000cd1b00030014000c0310003345c000c00100073474001c91b00072534001c5ef000720cc68c4001800600060008d1880070034001cd2d000733e4001cd3100070024001c0c700070044001d09d0007084c001d03b000708b4001cfa50007) (ReplayFast.packedGroup 0 0xd1f0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000000002000000000100020002000000010220100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000002000000000100020002000000010220100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000000002000000000100020002000000010220100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 57, 64, 97, 113, 128, 169, 252] 0x1000000000000000000002000000000100020002000000010220100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
